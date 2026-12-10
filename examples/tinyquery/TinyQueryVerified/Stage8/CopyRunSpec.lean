import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import TinyQueryVerified.Stage8.CopyRunCaptured

namespace TinyQueryVerified.Stage8.CopyRunSpec

open LeadinTrusted

/-- The destination block for a `copy_run` lies inside the allocation at
`dp`, the offset is a valid LZ77 back-reference, and every position the
copy may touch is within both the block and the signed 64-bit range. -/
def validRunRange (h : SepHeap) (dp : Ptr) (out off n : Int) : Prop :=
  ∃ blk, h dp.alloc = some blk ∧
    (blk.size : Int) ≤ i64MaxInt ∧
    1 ≤ off ∧
    off ≤ out ∧
    0 ≤ n ∧
    out + n ≤ i64MaxInt ∧
    0 ≤ dp.offset.toInt + (out - off) ∧
    dp.offset.toInt + out + n ≤ blk.size ∧
    dp.offset.toInt + out + n ≤ i64MaxInt

/-- Postcondition of the general self-aliasing LZ77 copy: every other
allocation is untouched, the destination block keeps its size, bytes
outside the copied range are unchanged, and each copied byte equals the
byte `off` positions earlier in the final heap. -/
def lz77Post (h h' : SepHeap) (dp : Ptr) (out off n : Int) : Prop :=
  (∀ k : AllocId, k ≠ dp.alloc → h' k = h k) ∧
  (∀ blk, h dp.alloc = some blk →
    ∃ blk', h' dp.alloc = some blk' ∧ blk'.size = blk.size) ∧
  (∀ p : Int, 0 ≤ p → p ≤ i64MaxInt →
    (p < dp.offset.toInt + out ∨ p ≥ dp.offset.toInt + out + n) →
    readByte h' { alloc := dp.alloc, offset := Int64.ofInt p } =
      readByte h { alloc := dp.alloc, offset := Int64.ofInt p }) ∧
  (∀ j : Int, 0 ≤ j → j < n →
    readByte h' { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j) } =
      readByte h' { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j - off) })

/-- Postcondition of the period-1 RLE fast path: every other allocation
is untouched, the destination block keeps its size, bytes outside the
copied range are unchanged, and each copied byte equals the single byte
immediately before the destination range in the original heap. -/
def rlePeriod1Post (h h' : SepHeap) (dp : Ptr) (out n : Int) : Prop :=
  (∀ k : AllocId, k ≠ dp.alloc → h' k = h k) ∧
  (∀ blk, h dp.alloc = some blk →
    ∃ blk', h' dp.alloc = some blk' ∧ blk'.size = blk.size) ∧
  (∀ p : Int, 0 ≤ p → p ≤ i64MaxInt →
    (p < dp.offset.toInt + out ∨ p ≥ dp.offset.toInt + out + n) →
    readByte h' { alloc := dp.alloc, offset := Int64.ofInt p } =
      readByte h { alloc := dp.alloc, offset := Int64.ofInt p }) ∧
  (∀ j : Int, 0 ≤ j → j < n →
    readByte h' { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out + j) } =
      readByte h { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + out - 1) })

end TinyQueryVerified.Stage8.CopyRunSpec
