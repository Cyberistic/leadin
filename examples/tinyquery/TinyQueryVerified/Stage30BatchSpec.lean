import LeadinTrusted.Semantics
import LeadinTrusted.IEEE754
import TinyQueryVerified.Stage30BatchCaptured

open LeadinTrusted
open TinyQueryVerified.Stage30BatchCaptured

namespace TinyQueryVerified.Stage30BatchSpec

/-- Pure specification of `touches_locked`: true iff `tables` and `locked` share a table name. -/
def arrayAnyFrom {α : Type} (s : Array α) (p : α → Bool) : Nat → Bool
  | idx =>
    if h : idx < s.size then
      if p (s[idx]'h) then true else arrayAnyFrom s p (idx + 1)
    else false
termination_by idx => s.size - idx

def touchesLockedSpec (tables locked : OdinSlice OdinString) : Bool :=
  arrayAnyFrom tables (fun t => locked.contains t) 0

/-- Pure specification of `atoms_connected`: true iff two atoms share a table name
or a bound parameter slot. -/
def atomsConnectedSpec (a b : Atom_Info) : Bool :=
  arrayAnyFrom a.tables (fun ta => arrayAnyFrom b.tables (fun tb => ta == tb) 0) 0 ||
  arrayAnyFrom a.param_slots (fun pa => arrayAnyFrom b.param_slots (fun pb => pa == pb) 0) 0

/-- Pure specification of `append_unique` (monomorphized at `T = i64`). -/
def appendUniqueSpec (dst : OdinSlice I64) (val : I64) : OdinSlice I64 :=
  if dst.contains val then dst else dst.push val

/-- Pure specification of patched `interval_is_empty` (NaN bounds and open `±Inf` endpoints are empty). -/
def intervalEmptySpec (r : Semantic_Interval) : Bool :=
  (r.has_lo && odinFloatIsNaN r.lo) ||
  (r.has_hi && odinFloatIsNaN r.hi) ||
  (r.has_lo && odinFloatIsInf r.lo (1 : I64) && !r.lo_inc) ||
  (r.has_hi && odinFloatIsInf r.hi (-(1 : I64)) && !r.hi_inc) ||
  (r.has_lo && r.has_hi &&
    (decide (r.lo > r.hi) || (r.lo == r.hi && !(r.lo_inc && r.hi_inc))))

/-- Raw bound check of `interval_contains_value` (used after ruling out NaN and empty intervals). -/
def intervalContainsRaw (r : Semantic_Interval) (v : OdinFloat64) : Bool :=
  let loOk := !r.has_lo || !(decide (v < r.lo) || (v == r.lo && !r.lo_inc))
  let hiOk := !r.has_hi || !(decide (v > r.hi) || (v == r.hi && !r.hi_inc))
  loOk && hiOk

/-- Pure specification of patched `interval_contains_value` (rejects NaN and empty intervals). -/
def intervalContainsSpec (r : Semantic_Interval) (v : OdinFloat64) : Bool :=
  if odinFloatIsNaN v || intervalEmptySpec r then false
  else intervalContainsRaw r v

/-- Pure specification of `subtract_one_interval` (Dar '96 `Q ∧ ¬V` for one cached interval). -/
def subtractOneSpec (q v : Semantic_Interval) : Array Semantic_Interval :=
  if intervalEmptySpec q then #[]
  else if intervalEmptySpec v then #[q]
  else if v.has_hi && q.has_lo &&
      (decide (v.hi < q.lo) || (v.hi == q.lo && !(v.hi_inc && q.lo_inc))) then #[q]
  else if q.has_hi && v.has_lo &&
      (decide (q.hi < v.lo) || (q.hi == v.lo && !(q.hi_inc && v.lo_inc))) then #[q]
  else
    let withLeft :=
      if v.has_lo then
        let left : Semantic_Interval := {
          has_lo := q.has_lo, lo := q.lo, lo_inc := q.lo_inc,
          has_hi := true, hi := v.lo, hi_inc := !v.lo_inc
        }
        if !intervalEmptySpec left then #[left] else #[]
      else #[]
    if v.has_hi then
      let right : Semantic_Interval := {
        has_lo := true, lo := v.hi, lo_inc := !v.hi_inc,
        has_hi := q.has_hi, hi := q.hi, hi_inc := q.hi_inc
      }
      if !intervalEmptySpec right then withLeft.push right else withLeft
    else withLeft

/-- Apply `subtractOneSpec` across a slice of remainder segments starting at index `idx`. -/
def subtractStepAux (cur : Array Semantic_Interval) (v : Semantic_Interval)
    (acc : Array Semantic_Interval) : Nat → Array Semantic_Interval
  | idx =>
    if h : idx < cur.size then
      subtractStepAux cur v (acc ++ subtractOneSpec (cur[idx]'h) v) (idx + 1)
    else acc
termination_by idx => cur.size - idx

def subtractStepSpec (cur : Array Semantic_Interval) (v : Semantic_Interval) : Array Semantic_Interval :=
  subtractStepAux cur v #[] 0

/-- Pure specification of `subtract_semantic_intervals`: iterative Dar '96 remainder
splitting `Q \ ⋃_{v ∈ cached} v` with early exit when the remainder becomes empty. -/
def subtractManyAux (cur : Array Semantic_Interval) (cached : Array Semantic_Interval) :
    Nat → Array Semantic_Interval
  | idx =>
    if h : idx < cached.size then
      let next := subtractStepSpec cur (cached[idx]'h)
      if next.size == 0 then next
      else subtractManyAux next cached (idx + 1)
    else cur
termination_by idx => cached.size - idx

def subtractManySpec (q : Semantic_Interval) (cached : Array Semantic_Interval) :
    Array Semantic_Interval :=
  if intervalEmptySpec q then #[]
  else subtractManyAux #[q] cached 0

/-- Standard IEEE-754 non-NaN total preorder axioms on a subset `Ord` of `OdinFloat64`.
(Lean's built-in `Float` is opaque to the kernel; non-vacuity is witnessed against
bit-exact `LeadinTrusted.F64Bits` in `Stage30BatchProof.lean`.) -/
structure FloatOrdered (Ord : OdinFloat64 → Prop) : Prop where
  not_nan      : ∀ a, Ord a → a.isNaN = false
  not_lt_negInf : ∀ a b, Ord a → Ord b → odinFloatIsInf b (-(1 : I64)) = true → ¬(a < b)
  not_gt_posInf : ∀ a b, Ord a → Ord b → odinFloatIsInf b (1 : I64) = true → ¬(b < a)
  gt_iff_lt    : ∀ a b : OdinFloat64, (a > b) ↔ (b < a)
  lt_irrefl    : ∀ a, Ord a → ¬(a < a)
  lt_asym      : ∀ a b, Ord a → Ord b → a < b → ¬(b < a)
  lt_trans     : ∀ a b c, Ord a → Ord b → Ord c → a < b → b < c → a < c
  eq_refl      : ∀ a, Ord a → (a == a) = true
  eq_symm      : ∀ a b, Ord a → Ord b → (a == b) = true → (b == a) = true
  eq_trans     : ∀ a b c, Ord a → Ord b → Ord c → (a == b) = true → (b == c) = true → (a == c) = true
  lt_of_eq_l   : ∀ a b c, Ord a → Ord b → Ord c → (a == b) = true → b < c → a < c
  lt_of_eq_r   : ∀ a b c, Ord a → Ord b → Ord c → a < b → (b == c) = true → a < c
  lt_not_eq    : ∀ a b, Ord a → Ord b → a < b → (a == b) = false
  trichotomy   : ∀ a b, Ord a → Ord b → a < b ∨ (a == b) = true ∨ b < a

/-- An interval whose active endpoints satisfy `Ord` (i.e., are non-NaN). -/
def IntervalOrdered (Ord : OdinFloat64 → Prop) (r : Semantic_Interval) : Prop :=
  (r.has_lo = true → Ord r.lo) ∧ (r.has_hi = true → Ord r.hi)

/-- IEEE-754 NaN predicate: `isNaN = true` and unordered/unequal to every `f64` value. -/
def FloatIsNaN (x : OdinFloat64) : Prop :=
  x.isNaN = true ∧
  ∀ y : OdinFloat64,
    ¬(x < y) ∧ ¬(y < x) ∧ ¬(x > y) ∧ ¬(y > x) ∧ (x == y) = false ∧ (y == x) = false

/-- Membership of `x` in the union of a list of semantic intervals. -/
def memIntervals (segs : Array Semantic_Interval) (x : OdinFloat64) : Prop :=
  ∃ i : Nat, ∃ hi : i < segs.size, intervalContainsSpec (segs[i]'hi) x = true

/-- Pairwise disjointness of a list of semantic intervals over `Ord` points. -/
def PairwiseDisjoint (Ord : OdinFloat64 → Prop) (segs : Array Semantic_Interval) : Prop :=
  ∀ i j (hi : i < segs.size) (hj : j < segs.size), i ≠ j →
    ∀ x, Ord x →
      ¬(intervalContainsSpec (segs[i]'hi) x = true ∧
        intervalContainsSpec (segs[j]'hj) x = true)

end TinyQueryVerified.Stage30BatchSpec
