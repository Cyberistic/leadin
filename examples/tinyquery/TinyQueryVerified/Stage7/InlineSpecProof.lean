import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import TinyQueryVerified.Stage7.InlineSpecCaptured
import TinyQueryVerified.Stage7.InlineSpecSpec

namespace TinyQueryVerified.Stage7.InlineSpecProof

open LeadinTrusted
open TinyQueryVerified.Stage7.InlineSpecCaptured
open TinyQueryVerified.Stage7.InlineSpecSpec

/-- The inline `@leadin:ensures` spec of `clamp_nonneg` holds for every
input: the captured procedure always succeeds with a nonnegative result. -/
theorem clamp_nonneg_satisfies_inline_spec :
    ∀ x : I64, clamp_nonneg_inline_spec_0 x := by
  intro x
  unfold clamp_nonneg_inline_spec_0
  by_cases hx : x < (0 : I64)
  · refine ⟨0, ?_, ?_⟩
    · simp only [clamp_nonneg, hx, ↓reduceIte]
      rfl
    · decide
  · refine ⟨x, ?_, ?_⟩
    · simp only [clamp_nonneg, hx, ↓reduceIte]
      rfl
    · by_cases h : 0 ≤ x.toInt
      · exact h
      · exfalso
        have hlt : x.toInt < 0 := by omega
        exact hx (Int64.lt_iff_toInt_lt.mpr hlt)

/-- The inline `@leadin:ensures` spec of `sat_inc_u8` holds for every
input: the captured procedure always succeeds with a `u8` result at
least as large (as a natural number) as its input. -/
theorem sat_inc_u8_satisfies_inline_spec :
    ∀ x : U8, sat_inc_u8_inline_spec_0 x := by
  intro x
  unfold sat_inc_u8_inline_spec_0
  by_cases hx : (x == (255 : U8)) = true
  · refine ⟨255, ?_, ?_⟩
    · simp only [sat_inc_u8, hx, ↓reduceIte]
      rfl
    · have hlt := UInt8.toNat_lt x
      show x.toNat ≤ 255
      omega
  · have hxne : x ≠ 255 := by
      intro h
      apply hx
      rw [h]
      decide
    refine ⟨x + 1, ?_, ?_⟩
    · simp only [sat_inc_u8, hx]
      rfl
    · have hlt : x.toNat < 255 := by
        have h1 := UInt8.toNat_lt x
        have h2 : x.toNat ≠ 255 := by
          intro hh
          exact hxne (UInt8.toNat_inj.mp hh)
        omega
      have hto : (x + 1).toNat = x.toNat + 1 := by
        rw [UInt8.toNat_add]
        simp
        omega
      omega

/-- The inline `@leadin:ensures` spec of `xor_mask` holds for every key:
masking twice with the same key is the identity on `u64` words. -/
theorem xor_mask_satisfies_inline_spec :
    ∀ x k : U64, xor_mask_inline_spec_0 x k := by
  intro x k
  have hcancel : (x ^^^ k) ^^^ k = x := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_xor, UInt64.toNat_xor]
    simp [Nat.xor_assoc]
  unfold xor_mask_inline_spec_0 xor_mask
  simp only [Bind.bind, Pure.pure, hcancel]

/-- Full dynamic heap lifecycle on a fresh allocation id: allocate an
8-byte block, store a word, load it back, free the block, and then both
a use-after-free load and a double free are explicit undefined behavior. -/
theorem sep_heap_alloc_write_read_free_safe :
    ∀ (h : SepHeap) (id : AllocId) (v : U64), h id = none →
      ∃ h1 h2 h3, allocBlock h id 8 = .ok h1
        ∧ writeU64LE h1 { alloc := id, offset := 0 } v = .ok h2
        ∧ readU64LE h2 { alloc := id, offset := 0 } = .ok v
        ∧ freeBlock h2 id = .ok h3
        ∧ readU64LE h3 { alloc := id, offset := 0 }
            = .ub "dangling pointer dereference"
        ∧ freeBlock h3 id = .ub "double free / invalid free" := by
  intro h id v hh
  obtain ⟨h1, halloc⟩ : ∃ h1, allocBlock h id 8 = .ok h1 :=
    ⟨fun k => if k = id then some (Array.replicate 8 (0 : UInt8)) else h k,
     by unfold allocBlock; simp only [hh]⟩
  have hh1 : h1 = fun k => if k = id then some (Array.replicate 8 (0 : UInt8)) else h k := by
    unfold allocBlock at halloc
    simp only [hh] at halloc
    exact (Result.ok.inj halloc).symm
  have h1id : h1 id = some (Array.replicate 8 (0 : UInt8)) := by
    rw [hh1]
    simp
  obtain ⟨h2, hwrite⟩ : ∃ h2, writeU64LE h1 { alloc := id, offset := 0 } v = .ok h2 :=
    ⟨_, writeU64LE_of_lookup h1id (Int.le_refl 0) (by simp)⟩
  have hread : readU64LE h2 { alloc := id, offset := 0 } = .ok v :=
    readU64LE_writeU64LE hwrite
  obtain ⟨h3, hfree⟩ : ∃ h3, freeBlock h2 id = .ok h3 := by
    obtain ⟨blk, _hle, _hl, _hnn, hh2⟩ := exists_of_writeU64LE_eq_ok hwrite
    have h2id : h2 id = some (writeU64Block blk
        ({ alloc := id, offset := (0 : I64) } : Ptr).offset.toInt.toNat v) := by
      rw [hh2]
      simp
    exact ⟨fun k => if k = id then none else h2 k,
      by unfold freeBlock; simp only [h2id]⟩
  exact ⟨h1, h2, h3, halloc, hwrite, hread, hfree,
    freeBlock_dangling_readU64LE hfree 0, freeBlock_double_free_ub hfree⟩

end TinyQueryVerified.Stage7.InlineSpecProof
