import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import TinyQueryVerified.Stage6.SnappyTotalCaptured

namespace TinyQueryVerified.Stage6.SnappyTotalSpec

open LeadinTrusted

/-- Postcondition for a byte copy from `sp + si` to `dp + di` of length `n`.

Every allocation other than the destination allocation is untouched, the
destination block keeps its size, each copied destination byte equals the
corresponding source byte in the original heap, and every destination byte
outside the copied range is unchanged. -/
def copiedBytesPost (h h' : SepHeap) (dp sp : Ptr) (di si n : Int) : Prop :=
  (∀ k : AllocId, k ≠ dp.alloc → h' k = h k) ∧
  (∀ blk, h dp.alloc = some blk →
    ∃ blk', h' dp.alloc = some blk' ∧ blk'.size = blk.size) ∧
  (∀ j : Int, 0 ≤ j → j < n →
    readByte h' { alloc := dp.alloc, offset := Int64.ofInt (dp.offset.toInt + di + j) } =
      readByte h { alloc := sp.alloc, offset := Int64.ofInt (sp.offset.toInt + si + j) }) ∧
  (∀ off : Int, (off < dp.offset.toInt + di ∨ off ≥ dp.offset.toInt + di + n) →
    0 ≤ off → off ≤ i64MaxInt →
    readByte h' { alloc := dp.alloc, offset := Int64.ofInt off } =
      readByte h { alloc := dp.alloc, offset := Int64.ofInt off })

/-- The range starting at `p.offset + off` of length `len` lies inside the
block allocated at `p.alloc`, with every relevant offset bounded by the
maximum signed 64-bit integer. -/
def validBlockRange (h : SepHeap) (p : Ptr) (off len : Int) : Prop :=
  ∃ blk, h p.alloc = some blk ∧
    0 ≤ p.offset.toInt + off ∧
    p.offset.toInt + off + len ≤ blk.size ∧
    (blk.size : Int) ≤ i64MaxInt ∧
    0 ≤ off ∧
    0 ≤ len ∧
    off + len ≤ i64MaxInt ∧
    p.offset.toInt + off + len ≤ i64MaxInt

end TinyQueryVerified.Stage6.SnappyTotalSpec
