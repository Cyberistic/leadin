import TinyQueryVerified.Stage30FilterBandCaptured

open LeadinTrusted
open TinyQueryVerified.Stage30FilterBandCaptured

namespace TinyQueryVerified.Stage30FilterBandSpec

/-! ## Mathematical Specifications for `tinybound/filter_band.odin`

Covers all 4 captured procs in `Stage30FilterBandCaptured`:
- `uop_sat_add`
- `filter_exact_freq`
- `filter_exact_min_support`
- `filter_exact_has`

Includes both positive soundness/exactness/termination specifications and
concrete bug witnesses for unmodified `tinybound/filter_band.odin`.
-/

/-- Saturating `i64` addition in `ℤ` (clamped to `[i64MinInt, i64MaxInt]`). -/
def satAddInt (a b : Int) : Int :=
  if a + b > i64MaxInt then i64MaxInt
  else if a + b < i64MinInt then i64MinInt
  else a + b

/-- Exact non-negative saturating `i64` addition for `a, b ≥ 0`. -/
def satAddNat (a b : Nat) : Int :=
  satAddInt (a : Int) (b : Int)

/-! ### 1. Open-addressing `pk_ht` exact linear-probe specification -/

/-- Well-formed power-of-2 open-addressing `pk_ht` (full or partially filled). -/
def ValidPkHt (ht : OdinSlice U64) : Prop :=
  0 < ht.size ∧ (ht.size : Int) ≤ i64MaxInt ∧
  (∃ k : Nat, ht.size = 2 ^ k)

/-- Linear-probe lookup starting at `slot` for up to `steps` probes:
returns `some true` if `h` is hit first, `some false` if `0` is hit first, `none` if budget runs out. -/
def pkHtProbe (ht : OdinSlice U64) (h : U64) (slot : Nat) : Nat → Option Bool
  | 0 => none
  | steps + 1 =>
    if hlt : slot < ht.size then
      let v := ht[slot]'hlt
      if v == (0 : U64) then some false
      else if v == h then some true
      else pkHtProbe ht h ((slot + 1) % ht.size) steps
    else none

/-- Total linear-probe membership starting at `h.toNat % ht.size` with `ht.size` probes. -/
def pkHtContains (ht : OdinSlice U64) (h : U64) : Bool :=
  (pkHtProbe ht h (h.toNat % ht.size) ht.size).getD false

/-- Open-addressing placement invariant: if `h ≠ 0` is stored at index `idx`, no empty (`0`)
slot appears on the cyclic probe path from `home = h.toNat % ht.size` to `idx`. -/
def PkHtWellPlaced (ht : OdinSlice U64) : Prop :=
  ∀ (idx : Nat) (hidx : idx < ht.size),
    let h := ht[idx]'hidx
    h ≠ (0 : U64) →
    ∀ (d : Nat), d < (idx + ht.size - h.toNat % ht.size) % ht.size →
      ∃ (hp : (h.toNat % ht.size + d) % ht.size < ht.size),
        ht[(h.toNat % ht.size + d) % ht.size]'hp ≠ (0 : U64)

/-! ### 2. 4-row 65,536-bit `tail_mask` quick-reject filter -/

/-- Exact 4-row `(bucket ∈ [0, 4096), bit ∈ [0, 16))` coordinates extracted from `h : U64`.
Each row consumes a disjoint 16-bit slice of `h` (bits 63..48, 47..32, 31..16, 15..0). -/
def tailBucket (h : U64) (row : Nat) : Nat :=
  match row with
  | 0 => ((h >>> (48 : U64)) &&& (4095 : U64)).toNat
  | 1 => ((h >>> (32 : U64)) &&& (4095 : U64)).toNat
  | 2 => ((h >>> (16 : U64)) &&& (4095 : U64)).toNat
  | _ => (h &&& (4095 : U64)).toNat

def tailBit (h : U64) (row : Nat) : Nat :=
  match row with
  | 0 => ((h >>> (60 : U64)) &&& (15 : U64)).toNat
  | 1 => ((h >>> (44 : U64)) &&& (15 : U64)).toNat
  | 2 => ((h >>> (28 : U64)) &&& (15 : U64)).toNat
  | _ => ((h >>> (12 : U64)) &&& (15 : U64)).toNat

/-- Full 4-coordinate signature of `h : U64`. Bijective on `U64` (covers all 64 bits). -/
def tailCoords (h : U64) : (Nat × Nat) × (Nat × Nat) × (Nat × Nat) × (Nat × Nat) :=
  ((tailBucket h 0, tailBit h 0),
   (tailBucket h 1, tailBit h 1),
   (tailBucket h 2, tailBit h 2),
   (tailBucket h 3, tailBit h 3))

/-- Exact acceptance predicate of the 4-row `tail_mask` check in `filter_exact_freq`. -/
def tailMaskRowHit (row : Vector U16 4096) (bkt bit : Nat) : Bool :=
  if hb : bkt < 4096 then
    ((row[bkt]'hb) &&& ((1 : U16) <<< UInt16.ofNat bit)) != (0 : U16)
  else false

def tailMaskAccepts (tm : Vector (Vector U16 4096) 4) (h : U64) : Bool :=
  tailMaskRowHit tm[0] (tailBucket h 0) (tailBit h 0) &&
  tailMaskRowHit tm[1] (tailBucket h 1) (tailBit h 1) &&
  tailMaskRowHit tm[2] (tailBucket h 2) (tailBit h 2) &&
  tailMaskRowHit tm[3] (tailBucket h 3) (tailBit h 3)

/-- Sound insertion of `h` into a `tail_mask` (mirrors `filter_band.odin` construction). -/
def tailMaskSetRow (row : Vector U16 4096) (bkt bit : Nat) : Vector U16 4096 :=
  if hb : bkt < 4096 then
    row.set bkt ((row[bkt]'hb) ||| ((1 : U16) <<< UInt16.ofNat bit)) hb
  else row

def tailMaskInsert (tm : Vector (Vector U16 4096) 4) (h : U64) : Vector (Vector U16 4096) 4 :=
  #v[tailMaskSetRow tm[0] (tailBucket h 0) (tailBit h 0),
     tailMaskSetRow tm[1] (tailBucket h 1) (tailBit h 1),
     tailMaskSetRow tm[2] (tailBucket h 2) (tailBit h 2),
     tailMaskSetRow tm[3] (tailBucket h 3) (tailBit h 3)]

/-- Pointwise bit-implication on `tail_mask` (inserting additional hashes only sets more bits). -/
def TailMaskSubset (a b : Vector (Vector U16 4096) 4) : Prop :=
  ∀ (r : Nat) (hr : r < 4) (j : Nat) (hj : j < 4096),
    ((a[r]'hr)[j]'hj &&& (b[r]'hr)[j]'hj) = (a[r]'hr)[j]'hj

/-! ### 3. Sorted exact-band lookup, frequency aggregation, and min-support -/

/-- Sortedness predicate for `band.exact_hashes`. -/
def SortedU64 (a : OdinSlice U64) : Prop :=
  ∀ (i j : Nat) (hi : i < a.size) (hj : j < a.size), i ≤ j → a[i]'hi ≤ a[j]'hj

/-- First index `i ∈ [0, a.size]` where `a[i] ≥ h` (exact lower bound). -/
def lowerBoundAux (a : OdinSlice U64) (h : U64) : Nat → Nat → Nat
  | idx, 0 => idx
  | idx, rem + 1 =>
    if hi : idx < a.size then
      if a[idx]'hi < h then lowerBoundAux a h (idx + 1) rem
      else idx
    else idx

def lowerBound (a : OdinSlice U64) (h : U64) : Nat :=
  lowerBoundAux a h 0 a.size

/-- Band lookup outcome for a single `Filter_Band_Cell` and hash `h`:
- `(false, 0, false)`: `h` not present in `band.exact_hashes`
- `(true, freq, false)`: `h` present at `lo = lowerBound`, `exact_freqs.size = exact_hashes.size`, and `freq < 65535`
- `(true, 0, true)`: `h` present, saturated (`freq ≥ 65535` or `exact_freqs.size ≠ exact_hashes.size`). -/
def bandLookupSpec (band : Filter_Band_Cell) (h : U64) : Bool × Nat × Bool :=
  let lo := lowerBound band.exact_hashes h
  if hlo : lo < band.exact_hashes.size then
    if band.exact_hashes[lo]'hlo == h then
      if hsz : band.exact_freqs.size = band.exact_hashes.size then
        let v := band.exact_freqs[lo]'(by omega)
        if v >= (65535 : U16) then (true, 0, true)
        else (true, v.toNat, false)
      else (true, 0, true)
    else (false, 0, false)
  else (false, 0, false)

/-- Per-column aggregation over matched bands `0 ..< col.nm`:
returns `(found, exactSum, colSat)`.
Note: because `col.nm ≤ 255` and each non-saturated `v ≤ 65534`, `exactSum ≤ 255 * 65534 = 16711170 < i64MaxInt`
so saturating addition never overflows! -/
def colLookupAux (sk : Filter_Band_Sketch) (matched : Vector U8 32) (h : U64) :
    Nat → Nat → Bool → Nat → Bool → Bool × Nat × Bool
  | _, 0, found, sum, sat => (found, sum, sat)
  | mi, rem + 1, found, sum, sat =>
    if hmi : mi < 32 then
      let bi := (matched[mi]'hmi).toNat
      if hbi : bi < sk.bands.size then
        let (bf, bv, bsat) := bandLookupSpec (sk.bands[bi]'hbi) h
        if bf then
          colLookupAux sk matched h (mi + 1) rem true (if bsat then sum else sum + bv) (sat || bsat)
        else
          colLookupAux sk matched h (mi + 1) rem found sum sat
      else (found, sum, sat)
    else (found, sum, sat)

def colLookupSpec (col : Filter_Band_Exact_Col) (h : U64) : Bool × Nat × Bool :=
  match col.sk with
  | none => (false, 0, false)
  | some sk => colLookupAux sk col.matched h 0 col.nm.toNat false 0 false

/-- Conjunction over columns `0 ..< n_cols`: returns `(cap : Int, bounded : Bool)`. -/
def exactColsSpecAux (cols : Vector Filter_Band_Exact_Col 8) (h : U64) :
    Nat → Nat → Int → Bool → Int × Bool
  | _, 0, cap, bounded => (cap, bounded)
  | ci, rem + 1, cap, bounded =>
    if hci : ci < 8 then
      let (found, colSum, colSat) := colLookupSpec (cols[ci]'hci) h
      if !found then (0, true)
      else if !colSat && (colSum : Int) < cap then
        exactColsSpecAux cols h (ci + 1) rem (colSum : Int) true
      else
        exactColsSpecAux cols h (ci + 1) rem cap bounded
    else (cap, bounded)

def exactColsSpec (es : Filter_Exact_Set) (h : U64) : Int × Bool :=
  exactColsSpecAux es.cols h 0 es.n_cols.toInt.toNat i64MaxInt false

/-- Well-formedness predicate for a single `Filter_Band_Exact_Col` (for both `filter_exact_freq`
and `filter_exact_min_support`). -/
def ValidExactCol (col : Filter_Band_Exact_Col) : Prop :=
  col.nm.toNat ≤ 32 ∧
  ∃ sk : Filter_Band_Sketch,
    col.sk = some sk ∧
    (sk.bands.size : Int) ≤ i64MaxInt ∧
    ∀ (mi : Nat) (_ : mi < col.nm.toNat) (hmi32 : mi < 32),
      let bi := (col.matched[mi]'hmi32).toNat
      ∃ hbi : bi < sk.bands.size,
        let b := sk.bands[bi]'hbi
        (b.exact_hashes.size : Int) ≤ i64MaxInt ∧
        (b.exact_freqs.size : Int) ≤ i64MaxInt ∧
        SortedU64 b.exact_hashes

/-- Well-formedness predicate for `Filter_Exact_Set` with `1 ≤ n_cols ≤ 8`. -/
def ValidExactSet (es : Filter_Exact_Set) : Prop :=
  1 ≤ es.n_cols.toInt ∧ es.n_cols.toInt ≤ 8 ∧
  (es.pk_ht.size = 0 ∨ ValidPkHt es.pk_ht) ∧
  ∀ (ci : Nat) (_ : ci < es.n_cols.toInt.toNat) (hci8 : ci < 8),
    ValidExactCol (es.cols[ci]'hci8)

/-- Exact support sum of a column (mathematical `Nat` sum of `exact_hashes.size` across matched bands). -/
def colSupportAux (sk : Filter_Band_Sketch) (matched : Vector U8 32) : Nat → Nat → Nat → Nat
  | _, 0, acc => acc
  | mi, rem + 1, acc =>
    if hmi : mi < 32 then
      let bi := (matched[mi]'hmi).toNat
      if hbi : bi < sk.bands.size then
        colSupportAux sk matched (mi + 1) rem (acc + (sk.bands[bi]'hbi).exact_hashes.size)
      else acc
    else acc

def colSupportSpec (col : Filter_Band_Exact_Col) : Nat :=
  match col.sk with
  | none => 0
  | some sk => colSupportAux sk col.matched 0 col.nm.toNat 0

/-- Exact saturating support of a column clamped to `i64MaxInt`. -/
def colSupportSat (col : Filter_Band_Exact_Col) : Int :=
  min (colSupportSpec col : Int) i64MaxInt

/-- Exact saturating min-support column selection specification: picks the first column unconditionally
when `bestIdx < 0`, otherwise updates strictly when `s < bestSum`. -/
def minSupportSpecAux (cols : Vector Filter_Band_Exact_Col 8) :
    Nat → Nat → Int → Int → Int × Int
  | _, 0, bestIdx, bestSum => (bestIdx, bestSum)
  | ci, rem + 1, bestIdx, bestSum =>
    if hci : ci < 8 then
      let s : Int := colSupportSat (cols[ci]'hci)
      if bestIdx < 0 ∨ s < bestSum then
        minSupportSpecAux cols (ci + 1) rem (ci : Int) s
      else
        minSupportSpecAux cols (ci + 1) rem bestIdx bestSum
    else (bestIdx, bestSum)

def minSupportSpec (es : Filter_Exact_Set) : Int × Int :=
  minSupportSpecAux es.cols 0 es.n_cols.toInt.toNat (-1) i64MaxInt

/-! ### 4. Concrete bug witness constructors for unmodified `tinybound/filter_band.odin` -/

/-- A valid 1-band sketch holding a single hash `h0` with frequency `f0`. -/
def singleBandSketch (eh : OdinSlice U64) (ef : OdinSlice U16) : Filter_Band_Sketch :=
  { bands := #[{ exact_hashes := eh, exact_freqs := ef }] }

/-- A valid column referencing band `0` of `sk`. -/
def singleBandCol (sk : Filter_Band_Sketch) : Filter_Band_Exact_Col :=
  { sk := some sk, matched := Vector.replicate 32 (0 : U8), nm := (1 : U8) }

/-- Bug F1b witness: `n_cols = 9 > 8` where cols `0..7` all contain `h = 7`, causing OOB UB on `cols[8]`. -/
def bugNColsOOBSet : Filter_Exact_Set :=
  { cols := Vector.replicate 8 (singleBandCol (singleBandSketch #[(7 : U64)] #[(1 : U16)])),
    n_cols := (9 : I64) }

/-- Bug F1a witness: `n_cols = -1` with `has_tail_mask = true` and zero `tail_mask`,
which bypasses `n_cols == 0` and erroneously returns `(0, true)` instead of `(i64Max, false)`. -/
def bugNegNColsSet : Filter_Exact_Set :=
  { n_cols := (-1 : I64), has_tail_mask := true }

/-- Bug F2a witness: full `pk_ht = #[1, 2]` (no `0` slot) → infinite loop on `h = 3`. -/
def bugFullPkHtSet : Filter_Exact_Set :=
  { n_cols := (1 : I64), pk_ht := #[(1 : U64), (2 : U64)] }

/-- Bug F2b witness: non-power-of-2 `pk_ht = #[99, 0, 0]` (`len = 3`, `mask = 2`) →
`(slot + 1) & 2` loops `0 → 0` forever on `h = 4`, even though two `0` slots exist! -/
def bugNonPow2LoopPkHtSet : Filter_Exact_Set :=
  { n_cols := (1 : I64), pk_ht := #[(99 : U64), (0 : U64), (0 : U64)] }

/-- Bug F2c witness: non-power-of-2 `pk_ht = #[0, 1, 0]` (`len = 3`, `mask = 2`) →
probing `h = 1` hashes to `1 & 2 = 0`, hits `0`, and returns `(0, true)` (false negative!). -/
def bugNonPow2MissPkHtSet : Filter_Exact_Set :=
  { n_cols := (1 : I64), pk_ht := #[(0 : U64), (1 : U64), (0 : U64)] }

/-- Bug F3a witness: `col.nm = 33 > 32` with 32 matching bands → OOB UB on `col.matched[32]`. -/
def bugNmOOBSet : Filter_Exact_Set :=
  let col : Filter_Band_Exact_Col :=
    { sk := some (singleBandSketch #[(7 : U64)] #[(1 : U16)]),
      matched := Vector.replicate 32 (0 : U8),
      nm := (33 : U8) }
  { cols := (Vector.replicate 8 ({} : Filter_Band_Exact_Col)).set 0 col, n_cols := (1 : I64) }

/-- Bug F3b witness: `col.sk = none` with `col.nm = 1` → nil pointer dereference UB. -/
def bugNilSkSet : Filter_Exact_Set :=
  let col : Filter_Band_Exact_Col := { sk := none, nm := (1 : U8) }
  { cols := (Vector.replicate 8 ({} : Filter_Band_Exact_Col)).set 0 col, n_cols := (1 : I64) }

/-- Bug F3c witness: `col.matched[0] = 5` with `sk.bands.size = 1` → slice OOB UB. -/
def bugBandIdxOOBSet : Filter_Exact_Set :=
  let col : Filter_Band_Exact_Col :=
    { sk := some (singleBandSketch #[(7 : U64)] #[(1 : U16)]),
      matched := (Vector.replicate 32 (0 : U8)).set 0 (5 : U8),
      nm := (1 : U8) }
  { cols := (Vector.replicate 8 ({} : Filter_Band_Exact_Col)).set 0 col, n_cols := (1 : I64) }

/-- Bug F5 witness: unsorted `exact_hashes = #[20, 10]` → `h = 10` is skipped (`10 < eh[0]`),
returning `(0, true)` (false negative even though `10 ∈ exact_hashes`). -/
def bugUnsortedBandSet : Filter_Exact_Set :=
  { cols := (Vector.replicate 8 ({} : Filter_Band_Exact_Col)).set 0
      (singleBandCol (singleBandSketch #[(20 : U64), (10 : U64)] #[(5 : U16), (5 : U16)])),
    n_cols := (1 : I64) }

/-- Bug F4a witness: col 0 has 1 band of `h1` (size 1); col 1 has 2 bands of `hBig` (size `2^62` each). -/
def bugWrapSet (h1 hBig : OdinSlice U64) : Filter_Exact_Set :=
  let colSmall : Filter_Band_Exact_Col :=
    { sk := some { bands := #[{ exact_hashes := h1 }] },
      matched := Vector.replicate 32 (0 : U8), nm := (1 : U8) }
  let colHuge : Filter_Band_Exact_Col :=
    { sk := some { bands := #[{ exact_hashes := hBig }] },
      matched := Vector.replicate 32 (0 : U8), nm := (2 : U8) }
  { cols := ((Vector.replicate 8 ({} : Filter_Band_Exact_Col)).set 0 colSmall).set 1 colHuge,
    n_cols := (2 : I64) }

/-- Bug F4b witness: col 0 has 1 band of `hMax` (size `i64MaxInt`). -/
def bugMaxSet (hMax : OdinSlice U64) : Filter_Exact_Set :=
  let colMax : Filter_Band_Exact_Col :=
    { sk := some { bands := #[{ exact_hashes := hMax }] },
      matched := Vector.replicate 32 (0 : U8), nm := (1 : U8) }
  { cols := (Vector.replicate 8 ({} : Filter_Band_Exact_Col)).set 0 colMax,
    n_cols := (1 : I64) }

end TinyQueryVerified.Stage30FilterBandSpec
