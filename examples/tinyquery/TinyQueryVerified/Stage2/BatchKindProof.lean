import TinyQueryVerified.Stage2.BatchKindCaptured
import TinyQueryVerified.Stage2.BatchKindSpec
import LeadinTheory

namespace TinyQueryVerified.Stage2.BatchKindProof

open LeadinTrusted
open TinyQueryVerified.Stage2.BatchKindCaptured
open TinyQueryVerified.Stage2.BatchKindSpec

theorem batch_kind_no_ub (cells : OdinSlice Cell) (hsize : (cells.size : Int) ≤ i64MaxInt) :
    ∃ r, batch_kind cells = .ok r := by
  unfold batch_kind sliceLoop
  have hnot : ¬((cells.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]
  apply LeadinTheory.sliceLoopAux_bind_no_ub
  · intro k hk cur _
    cases cells[k].kind <;> cases cur.1 <;> exact ⟨_, rfl⟩
  · intro out
    cases out <;> exact ⟨_, rfl⟩

theorem batch_fits_no_ub (kind : Kind) (mixed all_null : OdinBool) (cells : OdinSlice Cell)
    (hsize : (cells.size : Int) ≤ i64MaxInt) :
    ∃ b, batch_fits kind mixed all_null cells = .ok b := by
  obtain ⟨⟨bk, bm⟩, hbk⟩ := batch_kind_no_ub cells hsize
  unfold batch_fits
  simp only [hbk, LeadinTheory.result_bind_ok]
  cases all_null <;> cases mixed <;> cases bm <;> cases bk <;> exact ⟨_, rfl⟩

theorem batch_kind_empty :
    batch_kind #[] = .ok (.NULL, false) := by
  unfold batch_kind sliceLoop sliceLoopAux
  rfl

theorem batch_fits_mixed_true (kind : Kind) (cells : OdinSlice Cell)
    (hsize : (cells.size : Int) ≤ i64MaxInt) :
    batch_fits kind true false cells = .ok true := by
  obtain ⟨⟨bk, bm⟩, hbk⟩ := batch_kind_no_ub cells hsize
  unfold batch_fits
  simp [hbk]

theorem batch_fits_all_null_empty (kind : Kind) :
    batch_fits kind false true #[] = .ok true := by
  unfold batch_fits
  rw [batch_kind_empty]
  rfl

end TinyQueryVerified.Stage2.BatchKindProof
