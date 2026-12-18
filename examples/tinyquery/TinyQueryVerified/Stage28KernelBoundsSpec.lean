import LeadinTrusted.Semantics
import LeadinTrusted.IEEE754
import TinyQueryVerified.Stage28KernelBoundsCaptured

open LeadinTrusted
open TinyQueryVerified.Stage28KernelBoundsCaptured

namespace TinyQueryVerified.Stage28KernelBoundsSpec

/-- Exact per-element byte size computed by `kernel.odin:kernel_bound_bytes`. -/
def elemBytesSpec : Kind → I64
  | .INT    => (9 : I64)
  | .FLOAT  => (9 : I64)
  | .BOOL   => (2 : I64)
  | .STRING => (33 : I64)
  | .NULL   => (48 : I64)

/-- Exact saturating non-negative `i64` multiplication specification for `kernel.odin:sat_mul_i64`. -/
def satMulI64Spec (a b : I64) : I64 :=
  Int64.ofInt (min (max a.toInt 0 * max b.toInt 0) i64MaxInt)

/-- Exact saturating non-negative `i64` addition specification for `kernel.odin:sat_add_i64`. -/
def satAddI64Spec (a b : I64) : I64 :=
  Int64.ofInt (min (max a.toInt 0 + max b.toInt 0) i64MaxInt)

/-- Exact output-row estimate computed by `kernel.odin:kernel_bound_bytes` with non-finite/overflow guard. -/
def kernelBoundOutRowsSpec (spec : Kernel_Spec) (rows groups : I64) : I64 :=
  if spec.kind != Kernel_Kind.AGGREGATE then
    if rows > (0 : I64) then
      let mult := if spec.contract.row_mult_max > (0.0 : OdinFloat64) then spec.contract.row_mult_max else (1.0 : OdinFloat64)
      let est := odinFloatCeil (i64ToF64 rows * mult)
      if odinFloatIsNaN est || odinFloatIsInf est (0 : I64) || est >= i64ToF64 (Int64.ofInt i64MaxInt) then
        Int64.ofInt i64MaxInt
      else
        f64ToI64 est
    else (0 : I64)
  else groups

/-- Exact reference specification of `kernel.odin:kernel_bound_bytes` (saturating, non-negative). -/
def kernelBoundBytesSpec (spec : Kernel_Spec) (in_rows est_groups : I64) : I64 :=
  let rows := odinMaxI64 in_rows (0 : I64)
  let groups := odinMaxI64 est_groups (0 : I64)
  let elemBytes := elemBytesSpec spec.out_kind
  let outRows := kernelBoundOutRowsSpec spec rows groups
  satAddI64Spec
    (satAddI64Spec (satMulI64Spec outRows elemBytes) (satMulI64Spec rows spec.contract.scratch_bytes_per_row))
    (satMulI64Spec groups spec.contract.state_bytes_per_group)

/-- Unbounded integer (ideal, non-overflowing) RAM bound for `.AGGREGATE` kernels. -/
def kernelBoundBytesAggMath (outKind : Kind) (in_rows est_groups scratch state : Int) : Int :=
  let rows := max in_rows 0
  let groups := max est_groups 0
  groups * (elemBytesSpec outKind).toInt + rows * max scratch 0 + groups * max state 0

/-- Helper constructor for an `.AGGREGATE` `Kernel_Spec` with given output kind and memory rates. -/
abbrev mkAggSpec (outKind : Kind) (scratch state : I64) : Kernel_Spec :=
  { kind := Kernel_Kind.AGGREGATE
  , out_kind := outKind
  , contract := { scratch_bytes_per_row := scratch, state_bytes_per_group := state } }

/-- Concrete `Kernel_Spec` witnesses triggering signed `i64` overflow bugs in `kernel_bound_bytes`. -/
abbrev wAggIntZero : Kernel_Spec := mkAggSpec Kind.INT (0 : I64) (0 : I64)
abbrev wAggNullZero : Kernel_Spec := mkAggSpec Kind.NULL (0 : I64) (0 : I64)
abbrev wAggIntScratch2p31 : Kernel_Spec := mkAggSpec Kind.INT (2147483648 : I64) (0 : I64)
abbrev wAggIntState2p31 : Kernel_Spec := mkAggSpec Kind.INT (0 : I64) (2147483648 : I64)
abbrev wAggBoolScratch2 : Kernel_Spec := mkAggSpec Kind.BOOL (2 : I64) (0 : I64)
abbrev wAggBoolState1 : Kernel_Spec := mkAggSpec Kind.BOOL (0 : I64) (1 : I64)
abbrev wAggBoolScratch2p31 : Kernel_Spec := mkAggSpec Kind.BOOL (2147483648 : I64) (0 : I64)

/-- Non-decreasing sorted predicate on an `I64` slice. -/
def isSortedI64 (ts : OdinSlice I64) : Prop :=
  ∀ i j (hi : i < ts.size) (hj : j < ts.size), i ≤ j → ts[i]'hi ≤ ts[j]'hj

/-- Concrete sorted slice witnesses for `asof_bsearch_num` golden vectors. -/
abbrev wEmptySlice : OdinSlice I64 := #[]
abbrev wSingleSlice : OdinSlice I64 := #[(42 : I64)]
abbrev wSorted5 : OdinSlice I64 := #[(10 : I64), (20 : I64), (30 : I64), (40 : I64), (50 : I64)]
abbrev wSortedDups6 : OdinSlice I64 := #[(10 : I64), (20 : I64), (20 : I64), (20 : I64), (30 : I64), (40 : I64)]
abbrev wSortedNeg3 : OdinSlice I64 := #[(-100 : I64), (0 : I64), (100 : I64)]

/-- Exact reference specification of `kernel.odin:f64_total_cmp`. -/
def f64TotalCmpSpec (a b : OdinFloat64) : I64 :=
  if a < b then (-1 : I64)
  else if a > b then (1 : I64)
  else
    let an := odinFloatIsNaN a
    let bn := odinFloatIsNaN b
    if an == bn then (0 : I64)
    else if an then (1 : I64)
    else (-1 : I64)

/-- Standard IEEE-754 ordering axioms for opaque `OdinFloat64` (`Float`). -/
structure StandardF64Order : Prop where
  gt_iff_lt : ∀ a b : OdinFloat64, (a > b) ↔ (b < a)
  lt_irrefl : ∀ a : OdinFloat64, ¬(a < a)
  lt_asym : ∀ a b : OdinFloat64, a < b → ¬(b < a)
  lt_trans : ∀ a b c : OdinFloat64, a < b → b < c → a < c
  nan_not_lt_left : ∀ a b : OdinFloat64, odinFloatIsNaN a = true → ¬(a < b)
  nan_not_lt_right : ∀ a b : OdinFloat64, odinFloatIsNaN b = true → ¬(a < b)
  non_nan_eq_trans : ∀ a b c : OdinFloat64,
    odinFloatIsNaN a = false → odinFloatIsNaN b = false → odinFloatIsNaN c = false →
    ¬(a < b) → ¬(b < a) → ¬(b < c) → ¬(c < b) → ¬(a < c) ∧ ¬(c < a)
  non_nan_lt_eq_trans : ∀ a b c : OdinFloat64,
    odinFloatIsNaN a = false → odinFloatIsNaN b = false → odinFloatIsNaN c = false →
    a < b → ¬(b < c) → ¬(c < b) → a < c
  non_nan_eq_lt_trans : ∀ a b c : OdinFloat64,
    odinFloatIsNaN a = false → odinFloatIsNaN b = false → odinFloatIsNaN c = false →
    ¬(a < b) → ¬(b < a) → b < c → a < c
  negZero_not_nan : odinFloatIsNaN (-0.0 : OdinFloat64) = false
  posZero_not_nan : odinFloatIsNaN (0.0 : OdinFloat64) = false
  negZero_not_lt_posZero : ¬((-0.0 : OdinFloat64) < (0.0 : OdinFloat64))
  posZero_not_lt_negZero : ¬((0.0 : OdinFloat64) < (-0.0 : OdinFloat64))

/-- Canonical quiet NaN bit pattern returned by `kernel.odin:f64_key_bits`. -/
def canonicalNaNBits : U64 := (9221120237041090560 : U64)

/-- Exact reference specification of `kernel.odin:f64_key_bits`. -/
def f64KeyBitsSpec (v : OdinFloat64) : U64 :=
  if odinFloatIsNaN v then canonicalNaNBits
  else if v == (0.0 : OdinFloat64) then (0 : U64)
  else f64ToU64Bits v

end TinyQueryVerified.Stage28KernelBoundsSpec
