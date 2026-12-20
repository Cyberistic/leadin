import LeadinTrusted.Semantics

/-!
# LeadinTrusted.SepHeap

Provenance-tagged byte heap with a partial commutative monoid structure,
strict-provenance pointer arithmetic, little-endian 64-bit loads and stores,
frame theorems, and separation-logic assertions. Every partial operation
returns `Result`, so dangling, negative, overflow, and out-of-bounds accesses
are explicit undefined-behavior outcomes.
-/

namespace LeadinTrusted

abbrev AllocId := Nat

abbrev Block := Array UInt8

structure Ptr where
  alloc : AllocId
  offset : Int64
  deriving DecidableEq, Repr, Inhabited

abbrev SepHeap := AllocId → Option Block

def SepHeap.empty : SepHeap := fun _ => none

def SepHeap.singleton (id : AllocId) (b : Block) : SepHeap :=
  fun k => if k = id then some b else none

def SepHeap.disjoint (h1 h2 : SepHeap) : Prop :=
  ∀ k, h1 k = none ∨ h2 k = none

def SepHeap.union (h1 h2 : SepHeap) : SepHeap :=
  fun k => match h1 k with
    | some b => some b
    | none => h2 k

theorem SepHeap.disjoint_symm {h1 h2 : SepHeap} (hd : SepHeap.disjoint h1 h2) :
    SepHeap.disjoint h2 h1 :=
  fun k => (hd k).symm

theorem SepHeap.disjoint_empty_left (h : SepHeap) : SepHeap.disjoint SepHeap.empty h :=
  fun _ => Or.inl rfl

theorem SepHeap.disjoint_empty_right (h : SepHeap) : SepHeap.disjoint h SepHeap.empty :=
  fun _ => Or.inr rfl

theorem SepHeap.union_empty_left (h : SepHeap) : SepHeap.union SepHeap.empty h = h := by
  funext k
  rfl

theorem SepHeap.union_empty_right (h : SepHeap) : SepHeap.union h SepHeap.empty = h := by
  funext k
  cases hk : h k <;> simp [SepHeap.union, SepHeap.empty, hk]

theorem SepHeap.union_comm_of_disjoint {h1 h2 : SepHeap}
    (hd : SepHeap.disjoint h1 h2) : SepHeap.union h1 h2 = SepHeap.union h2 h1 := by
  funext k
  have hk := hd k
  cases h1k : h1 k <;> cases h2k : h2 k <;> simp_all [SepHeap.union]

theorem SepHeap.union_assoc (h1 h2 h3 : SepHeap) :
    SepHeap.union (SepHeap.union h1 h2) h3 = SepHeap.union h1 (SepHeap.union h2 h3) := by
  funext k
  cases h1k : h1 k <;> cases h2k : h2 k <;> cases h3k : h3 k <;>
    simp [SepHeap.union, h1k, h2k, h3k]

theorem SepHeap.disjoint_union_left {h1 h2 h3 : SepHeap}
    (ha : SepHeap.disjoint h1 h3) (hb : SepHeap.disjoint h2 h3) :
    SepHeap.disjoint (SepHeap.union h1 h2) h3 := by
  intro k
  have hak := ha k
  have hbk := hb k
  cases h1k : h1 k <;> cases h2k : h2 k <;> cases h3k : h3 k <;> simp_all [SepHeap.union]

theorem SepHeap.disjoint_union_right {h1 h2 h3 : SepHeap}
    (ha : SepHeap.disjoint h1 h2) (hb : SepHeap.disjoint h1 h3) :
    SepHeap.disjoint h1 (SepHeap.union h2 h3) := by
  intro k
  have hak := ha k
  have hbk := hb k
  cases h1k : h1 k <;> cases h2k : h2 k <;> cases h3k : h3 k <;> simp_all [SepHeap.union]

theorem SepHeap.disjoint_singleton_of_ne {id1 id2 : AllocId} {b1 b2 : Block}
    (hne : id1 ≠ id2) :
    SepHeap.disjoint (SepHeap.singleton id1 b1) (SepHeap.singleton id2 b2) := by
  intro k
  by_cases h1 : k = id1
  · subst h1
    simp [SepHeap.singleton, hne]
  · by_cases h2 : k = id2
    · simp [SepHeap.singleton, h2, show id2 ≠ id1 from fun hh => hne hh.symm]
    · simp [SepHeap.singleton, h1, h2]

theorem SepHeap.singleton_apply_eq (id : AllocId) (b : Block) :
    SepHeap.singleton id b id = some b := by
  simp [SepHeap.singleton]

theorem SepHeap.singleton_apply_ne {id k : AllocId} (hk : k ≠ id) (b : Block) :
    SepHeap.singleton id b k = none := by
  simp [SepHeap.singleton, hk]

theorem SepHeap.union_apply_of_some_left {h1 h2 : SepHeap} {k : AllocId} {b : Block}
    (h : h1 k = some b) : SepHeap.union h1 h2 k = some b := by
  simp [SepHeap.union, h]

theorem SepHeap.union_apply_of_none_left {h1 h2 : SepHeap} {k : AllocId}
    (h : h1 k = none) : SepHeap.union h1 h2 k = h2 k := by
  simp [SepHeap.union, h]

def packU64LE (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  UInt64.ofNat (b0.toNat + 256 * b1.toNat + 256 ^ 2 * b2.toNat + 256 ^ 3 * b3.toNat
    + 256 ^ 4 * b4.toNat + 256 ^ 5 * b5.toNat + 256 ^ 6 * b6.toNat + 256 ^ 7 * b7.toNat)

def unpackU64LEByte (v : UInt64) (i : Nat) : UInt8 :=
  ((v >>> UInt64.ofNat (8 * i)) &&& 0xFF).toUInt8

def u64LEByteAt (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (j : Nat) : UInt8 :=
  match j with
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | 3 => b3
  | 4 => b4
  | 5 => b5
  | 6 => b6
  | _ => b7

theorem shiftRight_and_255 (x : Nat) (k : Nat) :
    (x >>> k) &&& 255 = (x / 2 ^ k) % 256 := by
  have h := Nat.and_two_pow_sub_one_eq_mod (x >>> k) 8
  rw [Nat.shiftRight_eq_div_pow] at h ⊢
  exact h

theorem uint64_toNat_ofNat (n : Nat) : (UInt64.ofNat n).toNat = n % 2 ^ 64 :=
  UInt64.toNat_ofNat

theorem unpackU64LEByte_toNat (v : UInt64) (i : Nat) (hi : i < 8) :
    (unpackU64LEByte v i).toNat = (v.toNat / 256 ^ i) % 256 := by
  unfold unpackU64LEByte
  rw [UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight]
  have h1 : (0xFF : UInt64).toNat = 255 := rfl
  have h2 : (UInt64.ofNat (8 * i)).toNat % 64 = 8 * i := by
    rw [uint64_toNat_ofNat]
    omega
  rw [h1, h2, shiftRight_and_255]
  have hpow : (2 : Nat) ^ (8 * i) = 256 ^ i := Nat.pow_mul 2 8 i
  rw [hpow]
  omega

theorem packU64LE_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (packU64LE b0 b1 b2 b3 b4 b5 b6 b7).toNat =
      b0.toNat + 256 * b1.toNat + 256 ^ 2 * b2.toNat + 256 ^ 3 * b3.toNat
        + 256 ^ 4 * b4.toNat + 256 ^ 5 * b5.toNat + 256 ^ 6 * b6.toNat
        + 256 ^ 7 * b7.toNat := by
  unfold packU64LE
  rw [uint64_toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have h0 := UInt8.toNat_lt b0
  have h1 := UInt8.toNat_lt b1
  have h2 := UInt8.toNat_lt b2
  have h3 := UInt8.toNat_lt b3
  have h4 := UInt8.toNat_lt b4
  have h5 := UInt8.toNat_lt b5
  have h6 := UInt8.toNat_lt b6
  have h7 := UInt8.toNat_lt b7
  omega

theorem unpack_packU64LE_byte {b0 b1 b2 b3 b4 b5 b6 b7 : UInt8} {j : Nat} (hj : j < 8) :
    unpackU64LEByte (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) j
      = u64LEByteAt b0 b1 b2 b3 b4 b5 b6 b7 j := by
  have h0 := UInt8.toNat_lt b0
  have h1 := UInt8.toNat_lt b1
  have h2 := UInt8.toNat_lt b2
  have h3 := UInt8.toNat_lt b3
  have h4 := UInt8.toNat_lt b4
  have h5 := UInt8.toNat_lt b5
  have h6 := UInt8.toNat_lt b6
  have h7 := UInt8.toNat_lt b7
  have hb0 : unpackU64LEByte (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 0 = b0 := by
    apply UInt8.toNat_inj.mp
    rw [unpackU64LEByte_toNat _ _ (by omega), packU64LE_toNat]
    omega
  have hb1 : unpackU64LEByte (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 1 = b1 := by
    apply UInt8.toNat_inj.mp
    rw [unpackU64LEByte_toNat _ _ (by omega), packU64LE_toNat]
    omega
  have hb2 : unpackU64LEByte (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 2 = b2 := by
    apply UInt8.toNat_inj.mp
    rw [unpackU64LEByte_toNat _ _ (by omega), packU64LE_toNat]
    omega
  have hb3 : unpackU64LEByte (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 3 = b3 := by
    apply UInt8.toNat_inj.mp
    rw [unpackU64LEByte_toNat _ _ (by omega), packU64LE_toNat]
    omega
  have hb4 : unpackU64LEByte (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 4 = b4 := by
    apply UInt8.toNat_inj.mp
    rw [unpackU64LEByte_toNat _ _ (by omega), packU64LE_toNat]
    omega
  have hb5 : unpackU64LEByte (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 5 = b5 := by
    apply UInt8.toNat_inj.mp
    rw [unpackU64LEByte_toNat _ _ (by omega), packU64LE_toNat]
    omega
  have hb6 : unpackU64LEByte (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 6 = b6 := by
    apply UInt8.toNat_inj.mp
    rw [unpackU64LEByte_toNat _ _ (by omega), packU64LE_toNat]
    omega
  have hb7 : unpackU64LEByte (packU64LE b0 b1 b2 b3 b4 b5 b6 b7) 7 = b7 := by
    apply UInt8.toNat_inj.mp
    rw [unpackU64LEByte_toNat _ _ (by omega), packU64LE_toNat]
    omega
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hb0
  · exact hb1
  · exact hb2
  · exact hb3
  · exact hb4
  · exact hb5
  · exact hb6
  · exact hb7

theorem packU64LE_unpackU64LEByte (v : UInt64) :
    packU64LE (unpackU64LEByte v 0) (unpackU64LEByte v 1) (unpackU64LEByte v 2)
      (unpackU64LEByte v 3) (unpackU64LEByte v 4) (unpackU64LEByte v 5)
      (unpackU64LEByte v 6) (unpackU64LEByte v 7) = v := by
  apply UInt64.toNat_inj.mp
  rw [packU64LE_toNat]
  rw [unpackU64LEByte_toNat v 0 (by omega), unpackU64LEByte_toNat v 1 (by omega),
    unpackU64LEByte_toNat v 2 (by omega), unpackU64LEByte_toNat v 3 (by omega),
    unpackU64LEByte_toNat v 4 (by omega), unpackU64LEByte_toNat v 5 (by omega),
    unpackU64LEByte_toNat v 6 (by omega), unpackU64LEByte_toNat v 7 (by omega)]
  have hv := UInt64.toNat_lt v
  omega

theorem u64LEByteAt_eq_getElem {blk : Block} {n j : Nat}
    (hle : n + 8 ≤ blk.size) (hj : j < 8) :
    u64LEByteAt (blk[n]'(by omega)) (blk[n + 1]'(by omega)) (blk[n + 2]'(by omega))
        (blk[n + 3]'(by omega)) (blk[n + 4]'(by omega)) (blk[n + 5]'(by omega))
        (blk[n + 6]'(by omega)) (blk[n + 7]'(by omega)) j
      = blk[n + j]'(by omega) := by
  have hjc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  rcases hjc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def writeU64Block (blk : Block) (off : Nat) (v : UInt64) : Block :=
  blk.mapIdx fun i b => if off ≤ i ∧ i < off + 8 then unpackU64LEByte v (i - off) else b

theorem writeU64Block_size (blk : Block) (off : Nat) (v : UInt64) :
    (writeU64Block blk off v).size = blk.size :=
  Array.size_mapIdx

theorem writeU64Block_getElem_in_range {blk : Block} {off : Nat} {v : UInt64} {j : Nat}
    (hj : j < 8) (hi : off + j < blk.size) :
    (writeU64Block blk off v)[off + j]'(by rw [writeU64Block_size]; exact hi)
      = unpackU64LEByte v j := by
  unfold writeU64Block
  rw [Array.getElem_mapIdx]
  have hcond : off ≤ off + j ∧ off + j < off + 8 := by omega
  simp [hcond]

theorem writeU64Block_getElem_outside {blk : Block} {off : Nat} {v : UInt64} {i : Nat}
    (hi : i < blk.size) (hout : ¬ (off ≤ i ∧ i < off + 8)) :
    (writeU64Block blk off v)[i]'(by rw [writeU64Block_size]; exact hi) = blk[i] := by
  unfold writeU64Block
  rw [Array.getElem_mapIdx]
  simp [hout]

theorem array_getElem_eq_of_index_eq {α : Type u} {a : Array α} {i j : Nat} (h : i = j)
    (hi : i < a.size) (hj : j < a.size) : a[i]'hi = a[j]'hj := by
  subst h
  rfl

theorem int64_toInt_ofInt_of_range {n : Int} (h0 : -(2 ^ 63 : Int) ≤ n) (h1 : n < 2 ^ 63) :
    (Int64.ofInt n).toInt = n := by
  rw [Int64.toInt_ofInt]
  unfold Int.bmod
  simp
  omega

theorem int64_toInt_mem (x : Int64) : i64MinInt ≤ x.toInt ∧ x.toInt ≤ i64MaxInt := by
  unfold i64MinInt i64MaxInt Int64.toInt BitVec.toInt
  have hx : x.toBitVec.toNat < 2 ^ 64 := x.toBitVec.isLt
  by_cases h : 2 * x.toBitVec.toNat < 2 ^ 64 <;> simp only [h, ↓reduceIte] <;> omega

def ptrAdd (p : Ptr) (delta : Int64) : Result Ptr :=
  let next := p.offset.toInt + delta.toInt
  if next < i64MinInt || next > i64MaxInt then .ub "pointer offset overflow"
  else .ok { alloc := p.alloc, offset := Int64.ofInt next }

theorem ptrAdd_of_in_range {p : Ptr} {delta : Int64}
    (hlo : i64MinInt ≤ p.offset.toInt + delta.toInt)
    (hhi : p.offset.toInt + delta.toInt ≤ i64MaxInt) :
    ptrAdd p delta = .ok { alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + delta.toInt) } := by
  have hc1 : ¬ (p.offset.toInt + delta.toInt < i64MinInt) := by omega
  have hc2 : ¬ (i64MaxInt < p.offset.toInt + delta.toInt) := by omega
  unfold ptrAdd
  simp [hc1, hc2]

theorem ptrAdd_ub_of_lt_min {p : Ptr} {delta : Int64}
    (h : p.offset.toInt + delta.toInt < i64MinInt) :
    ptrAdd p delta = .ub "pointer offset overflow" := by
  unfold ptrAdd
  simp [h]

theorem ptrAdd_ub_of_gt_max {p : Ptr} {delta : Int64}
    (h : i64MaxInt < p.offset.toInt + delta.toInt) :
    ptrAdd p delta = .ub "pointer offset overflow" := by
  unfold ptrAdd
  simp [h]

theorem exists_ptrAdd_offset_toInt_eq {p : Ptr} {delta : Int64}
    (hlo : i64MinInt ≤ p.offset.toInt + delta.toInt)
    (hhi : p.offset.toInt + delta.toInt ≤ i64MaxInt) :
    ∃ q : Ptr, ptrAdd p delta = .ok q ∧ q.alloc = p.alloc
      ∧ q.offset.toInt = p.offset.toInt + delta.toInt := by
  refine ⟨{ alloc := p.alloc, offset := Int64.ofInt (p.offset.toInt + delta.toInt) },
    ptrAdd_of_in_range hlo hhi, rfl, ?_⟩
  apply int64_toInt_ofInt_of_range
  · unfold i64MinInt at hlo
    omega
  · unfold i64MaxInt at hhi
    omega

def readByte (h : SepHeap) (p : Ptr) : Result UInt8 :=
  match h p.alloc with
  | none => .ub "dangling pointer dereference"
  | some blk =>
    if p.offset.toInt < 0 then .ub "pointer offset negative"
    else if hlt : p.offset.toInt.toNat < blk.size then .ok blk[p.offset.toInt.toNat]
    else .ub "pointer access out of bounds"

theorem readByte_of_lookup {h : SepHeap} {p : Ptr} {blk : Block}
    (hl : h p.alloc = some blk) (hnn : 0 ≤ p.offset.toInt)
    (hlt : p.offset.toInt.toNat < blk.size) :
    readByte h p = .ok (blk[p.offset.toInt.toNat]'hlt) := by
  unfold readByte
  have hn : ¬ p.offset.toInt < 0 := by omega
  simp only [hl, hn, hlt, ↓reduceIte, ↓reduceDIte]

theorem readByte_ub_of_none {h : SepHeap} {p : Ptr} (hl : h p.alloc = none) :
    readByte h p = .ub "dangling pointer dereference" := by
  unfold readByte
  simp only [hl]

theorem readByte_ub_of_negative {h : SepHeap} {p : Ptr} {blk : Block}
    (hl : h p.alloc = some blk) (hn : p.offset.toInt < 0) :
    readByte h p = .ub "pointer offset negative" := by
  unfold readByte
  simp only [hl, hn, ↓reduceIte]

theorem readByte_ub_of_out_of_bounds {h : SepHeap} {p : Ptr} {blk : Block}
    (hl : h p.alloc = some blk) (hnn : ¬ p.offset.toInt < 0)
    (hlt : ¬ p.offset.toInt.toNat < blk.size) :
    readByte h p = .ub "pointer access out of bounds" := by
  unfold readByte
  simp only [hl, hnn, hlt, ↓reduceIte, ↓reduceDIte]

theorem exists_of_readByte_eq_ok {h : SepHeap} {p : Ptr} {v : UInt8}
    (hr : readByte h p = .ok v) :
    ∃ blk : Block, ∃ hlt : p.offset.toInt.toNat < blk.size,
      h p.alloc = some blk ∧ 0 ≤ p.offset.toInt
        ∧ v = (blk[p.offset.toInt.toNat]'hlt) := by
  unfold readByte at hr
  by_cases hl0 : h p.alloc = none
  · simp only [hl0] at hr
    cases hr
  · obtain ⟨blk, hl'⟩ := Option.ne_none_iff_exists.mp hl0
    have hl : h p.alloc = some blk := hl'.symm
    by_cases hn : p.offset.toInt < 0
    · simp only [hl, hn, ↓reduceIte] at hr
      cases hr
    · by_cases hlt : p.offset.toInt.toNat < blk.size
      · simp only [hl, hn, hlt, ↓reduceIte, ↓reduceDIte] at hr
        exact ⟨blk, hlt, hl, by omega, (Result.ok.inj hr).symm⟩
      · simp only [hl, hn, hlt, ↓reduceIte, ↓reduceDIte] at hr
        cases hr

theorem readByte_congr {h1 h2 : SepHeap} {p : Ptr} (hl : h1 p.alloc = h2 p.alloc) :
    readByte h1 p = readByte h2 p := by
  unfold readByte
  rw [hl]

def writeByte (h : SepHeap) (p : Ptr) (v : UInt8) : Result SepHeap :=
  match h p.alloc with
  | none => .ub "dangling pointer dereference"
  | some blk =>
    if p.offset.toInt < 0 then .ub "pointer offset negative"
    else if hlt : p.offset.toInt.toNat < blk.size then
      .ok (fun k => if k = p.alloc then some (blk.set p.offset.toInt.toNat v hlt) else h k)
    else .ub "pointer access out of bounds"

theorem writeByte_of_lookup {h : SepHeap} {p : Ptr} {blk : Block} {v : UInt8}
    (hl : h p.alloc = some blk) (hnn : 0 ≤ p.offset.toInt)
    (hlt : p.offset.toInt.toNat < blk.size) :
    writeByte h p v
      = .ok (fun k => if k = p.alloc then some (blk.set p.offset.toInt.toNat v hlt) else h k) := by
  unfold writeByte
  have hn : ¬ p.offset.toInt < 0 := by omega
  simp only [hl, hn, hlt, ↓reduceIte, ↓reduceDIte]

theorem exists_of_writeByte_eq_ok {h h' : SepHeap} {p : Ptr} {v : UInt8}
    (hw : writeByte h p v = .ok h') :
    ∃ blk : Block, ∃ hlt : p.offset.toInt.toNat < blk.size,
      h p.alloc = some blk ∧ 0 ≤ p.offset.toInt
        ∧ h' = fun k => if k = p.alloc then some (blk.set p.offset.toInt.toNat v hlt) else h k := by
  unfold writeByte at hw
  by_cases hl0 : h p.alloc = none
  · simp only [hl0] at hw
    cases hw
  · obtain ⟨blk, hl'⟩ := Option.ne_none_iff_exists.mp hl0
    have hl : h p.alloc = some blk := hl'.symm
    by_cases hn : p.offset.toInt < 0
    · simp only [hl, hn, ↓reduceIte] at hw
      cases hw
    · by_cases hlt : p.offset.toInt.toNat < blk.size
      · simp only [hl, hn, hlt, ↓reduceIte, ↓reduceDIte] at hw
        exact ⟨blk, hlt, hl, by omega, (Result.ok.inj hw).symm⟩
      · simp only [hl, hn, hlt, ↓reduceIte, ↓reduceDIte] at hw
        cases hw

def readU64LE (h : SepHeap) (p : Ptr) : Result UInt64 :=
  match h p.alloc with
  | none => .ub "dangling pointer dereference"
  | some blk =>
    if p.offset.toInt < 0 then .ub "pointer offset negative"
    else if hle : p.offset.toInt.toNat + 8 ≤ blk.size then
      .ok (packU64LE (blk[p.offset.toInt.toNat]'(by omega))
        (blk[p.offset.toInt.toNat + 1]'(by omega)) (blk[p.offset.toInt.toNat + 2]'(by omega))
        (blk[p.offset.toInt.toNat + 3]'(by omega)) (blk[p.offset.toInt.toNat + 4]'(by omega))
        (blk[p.offset.toInt.toNat + 5]'(by omega)) (blk[p.offset.toInt.toNat + 6]'(by omega))
        (blk[p.offset.toInt.toNat + 7]'(by omega)))
    else .ub "pointer access out of bounds"

theorem readU64LE_of_lookup {h : SepHeap} {p : Ptr} {blk : Block}
    (hl : h p.alloc = some blk) (hnn : 0 ≤ p.offset.toInt)
    (hle : p.offset.toInt.toNat + 8 ≤ blk.size) :
    readU64LE h p = .ok (packU64LE (blk[p.offset.toInt.toNat]'(by omega))
      (blk[p.offset.toInt.toNat + 1]'(by omega)) (blk[p.offset.toInt.toNat + 2]'(by omega))
      (blk[p.offset.toInt.toNat + 3]'(by omega)) (blk[p.offset.toInt.toNat + 4]'(by omega))
      (blk[p.offset.toInt.toNat + 5]'(by omega)) (blk[p.offset.toInt.toNat + 6]'(by omega))
      (blk[p.offset.toInt.toNat + 7]'(by omega))) := by
  unfold readU64LE
  have hn : ¬ p.offset.toInt < 0 := by omega
  simp only [hl, hn, hle, ↓reduceIte, ↓reduceDIte]

theorem exists_of_readU64LE_eq_ok {h : SepHeap} {p : Ptr} {v : UInt64}
    (hr : readU64LE h p = .ok v) :
    ∃ blk : Block, ∃ hle : p.offset.toInt.toNat + 8 ≤ blk.size,
      h p.alloc = some blk ∧ 0 ≤ p.offset.toInt
        ∧ v = packU64LE (blk[p.offset.toInt.toNat]'(by omega))
          (blk[p.offset.toInt.toNat + 1]'(by omega)) (blk[p.offset.toInt.toNat + 2]'(by omega))
          (blk[p.offset.toInt.toNat + 3]'(by omega)) (blk[p.offset.toInt.toNat + 4]'(by omega))
          (blk[p.offset.toInt.toNat + 5]'(by omega)) (blk[p.offset.toInt.toNat + 6]'(by omega))
          (blk[p.offset.toInt.toNat + 7]'(by omega)) := by
  unfold readU64LE at hr
  by_cases hl0 : h p.alloc = none
  · simp only [hl0] at hr
    cases hr
  · obtain ⟨blk, hl'⟩ := Option.ne_none_iff_exists.mp hl0
    have hl : h p.alloc = some blk := hl'.symm
    by_cases hn : p.offset.toInt < 0
    · simp only [hl, hn, ↓reduceIte] at hr
      cases hr
    · by_cases hle : p.offset.toInt.toNat + 8 ≤ blk.size
      · simp only [hl, hn, hle, ↓reduceIte, ↓reduceDIte] at hr
        exact ⟨blk, hle, hl, by omega, (Result.ok.inj hr).symm⟩
      · simp only [hl, hn, hle, ↓reduceIte, ↓reduceDIte] at hr
        cases hr

theorem readU64LE_congr {h1 h2 : SepHeap} {p : Ptr} (hl : h1 p.alloc = h2 p.alloc) :
    readU64LE h1 p = readU64LE h2 p := by
  unfold readU64LE
  rw [hl]

def writeU64LE (h : SepHeap) (p : Ptr) (v : UInt64) : Result SepHeap :=
  match h p.alloc with
  | none => .ub "dangling pointer dereference"
  | some blk =>
    if p.offset.toInt < 0 then .ub "pointer offset negative"
    else if _hle : p.offset.toInt.toNat + 8 ≤ blk.size then
      .ok (fun k => if k = p.alloc then some (writeU64Block blk p.offset.toInt.toNat v) else h k)
    else .ub "pointer access out of bounds"

theorem writeU64LE_of_lookup {h : SepHeap} {p : Ptr} {blk : Block} {v : UInt64}
    (hl : h p.alloc = some blk) (hnn : 0 ≤ p.offset.toInt)
    (hle : p.offset.toInt.toNat + 8 ≤ blk.size) :
    writeU64LE h p v
      = .ok (fun k => if k = p.alloc then some (writeU64Block blk p.offset.toInt.toNat v)
          else h k) := by
  unfold writeU64LE
  have hn : ¬ p.offset.toInt < 0 := by omega
  simp only [hl, hn, hle, ↓reduceIte, ↓reduceDIte]

theorem exists_of_writeU64LE_eq_ok {h h' : SepHeap} {p : Ptr} {v : UInt64}
    (hw : writeU64LE h p v = .ok h') :
    ∃ blk : Block, ∃ _hle : p.offset.toInt.toNat + 8 ≤ blk.size,
      h p.alloc = some blk ∧ 0 ≤ p.offset.toInt
        ∧ h' = fun k => if k = p.alloc then some (writeU64Block blk p.offset.toInt.toNat v)
            else h k := by
  unfold writeU64LE at hw
  by_cases hl0 : h p.alloc = none
  · simp only [hl0] at hw
    cases hw
  · obtain ⟨blk, hl'⟩ := Option.ne_none_iff_exists.mp hl0
    have hl : h p.alloc = some blk := hl'.symm
    by_cases hn : p.offset.toInt < 0
    · simp only [hl, hn, ↓reduceIte] at hw
      cases hw
    · by_cases hle : p.offset.toInt.toNat + 8 ≤ blk.size
      · simp only [hl, hn, hle, ↓reduceIte, ↓reduceDIte] at hw
        exact ⟨blk, hle, hl, by omega, (Result.ok.inj hw).symm⟩
      · simp only [hl, hn, hle, ↓reduceIte, ↓reduceDIte] at hw
        cases hw

def readI64LE (h : SepHeap) (p : Ptr) : Result Int64 := do
  let u ← readU64LE h p
  pure u.toInt64

def writeI64LE (h : SepHeap) (p : Ptr) (v : Int64) : Result SepHeap :=
  writeU64LE h p v.toUInt64

theorem readByte_frame {h1 h2 : SepHeap} {p : Ptr} {v : UInt8}
    (_hd : SepHeap.disjoint h1 h2) (hr : readByte h1 p = .ok v) :
    readByte (SepHeap.union h1 h2) p = .ok v := by
  obtain ⟨blk, _hlt, hl, _hnn, _hv⟩ := exists_of_readByte_eq_ok hr
  have hlookup : SepHeap.union h1 h2 p.alloc = h1 p.alloc := by
    rw [SepHeap.union_apply_of_some_left hl, hl]
  rw [readByte_congr hlookup]
  exact hr

theorem writeByte_frame {h1 h2 h1' : SepHeap} {p : Ptr} {v : UInt8}
    (hd : SepHeap.disjoint h1 h2) (hw : writeByte h1 p v = .ok h1') :
    SepHeap.disjoint h1' h2 ∧ writeByte (SepHeap.union h1 h2) p v = .ok (SepHeap.union h1' h2) := by
  obtain ⟨blk, hlt, hl, hnn, hh'⟩ := exists_of_writeByte_eq_ok hw
  have halloc' : h1' p.alloc = some (blk.set p.offset.toInt.toNat v hlt) := by
    rw [hh']
    simp
  have hne' : ∀ k : AllocId, k ≠ p.alloc → h1' k = h1 k := by
    intro k hk
    rw [hh']
    simp [hk]
  constructor
  · intro k
    by_cases hk : k = p.alloc
    · subst hk
      have hd2 := hd p.alloc
      rw [hl] at hd2
      rcases hd2 with hbad | hnone
      · simp at hbad
      · exact Or.inr hnone
    · rw [hne' k hk]
      exact hd k
  · rw [writeByte_of_lookup (SepHeap.union_apply_of_some_left hl) hnn hlt]
    congr 1
    funext k
    by_cases hk : k = p.alloc
    · subst hk
      simp [SepHeap.union_apply_of_some_left halloc']
    · simp [hk, hne' k hk, SepHeap.union]

theorem readU64LE_frame {h1 h2 : SepHeap} {p : Ptr} {v : UInt64}
    (_hd : SepHeap.disjoint h1 h2) (hr : readU64LE h1 p = .ok v) :
    readU64LE (SepHeap.union h1 h2) p = .ok v := by
  obtain ⟨blk, _hle, hl, hnn, _hv⟩ := exists_of_readU64LE_eq_ok hr
  have hlookup : SepHeap.union h1 h2 p.alloc = h1 p.alloc := by
    rw [SepHeap.union_apply_of_some_left hl, hl]
  rw [readU64LE_congr hlookup]
  exact hr

theorem writeU64LE_frame {h1 h2 h1' : SepHeap} {p : Ptr} {v : UInt64}
    (hd : SepHeap.disjoint h1 h2) (hw : writeU64LE h1 p v = .ok h1') :
    SepHeap.disjoint h1' h2 ∧ writeU64LE (SepHeap.union h1 h2) p v = .ok (SepHeap.union h1' h2) := by
  obtain ⟨blk, hle, hl, hnn, hh'⟩ := exists_of_writeU64LE_eq_ok hw
  have halloc' : h1' p.alloc = some (writeU64Block blk p.offset.toInt.toNat v) := by
    rw [hh']
    simp
  have hne' : ∀ k : AllocId, k ≠ p.alloc → h1' k = h1 k := by
    intro k hk
    rw [hh']
    simp [hk]
  constructor
  · intro k
    by_cases hk : k = p.alloc
    · subst hk
      have hd2 := hd p.alloc
      rw [hl] at hd2
      rcases hd2 with hbad | hnone
      · simp at hbad
      · exact Or.inr hnone
    · rw [hne' k hk]
      exact hd k
  · rw [writeU64LE_of_lookup (SepHeap.union_apply_of_some_left hl) hnn hle]
    congr 1
    funext k
    by_cases hk : k = p.alloc
    · subst hk
      simp [SepHeap.union_apply_of_some_left halloc']
    · simp [hk, hne' k hk, SepHeap.union]

theorem readByte_writeByte_self {h h' : SepHeap} {p : Ptr} {v : UInt8}
    (hw : writeByte h p v = .ok h') : readByte h' p = .ok v := by
  obtain ⟨blk, hlt, hl, hnn, hh'⟩ := exists_of_writeByte_eq_ok hw
  have halloc' : h' p.alloc = some (blk.set p.offset.toInt.toNat v hlt) := by
    rw [hh']
    simp
  have hbound : p.offset.toInt.toNat < (blk.set p.offset.toInt.toNat v hlt).size := by
    rw [Array.size_set hlt]
    exact hlt
  rw [readByte_of_lookup halloc' hnn hbound]
  congr 1
  exact Array.getElem_set_self hlt

theorem readByte_writeByte_other_alloc {h h' : SepHeap} {p q : Ptr} {v : UInt8}
    (hw : writeByte h p v = .ok h') (hne : q.alloc ≠ p.alloc) :
    readByte h' q = readByte h q := by
  obtain ⟨blk, hlt, hl, hnn, hh'⟩ := exists_of_writeByte_eq_ok hw
  apply readByte_congr
  rw [hh']
  simp [hne]

theorem readByte_writeByte_other_off {h h' : SepHeap} {p q : Ptr} {v : UInt8}
    (hw : writeByte h p v = .ok h') (halloc : q.alloc = p.alloc)
    (hoff : q.offset.toInt ≠ p.offset.toInt) :
    readByte h' q = readByte h q := by
  obtain ⟨blk, hlt, hl, hnn, hh'⟩ := exists_of_writeByte_eq_ok hw
  have halloc' : h' p.alloc = some (blk.set p.offset.toInt.toNat v hlt) := by
    rw [hh']
    simp
  have hqalloc' : h' q.alloc = some (blk.set p.offset.toInt.toNat v hlt) := by
    have htmp := halloc'
    rwa [← halloc] at htmp
  have hqlookup : h q.alloc = some blk := by
    have htmp := hl
    rwa [← halloc] at htmp
  by_cases hnq : q.offset.toInt < 0
  · rw [readByte_ub_of_negative hqalloc' hnq, readByte_ub_of_negative hqlookup hnq]
  · have hnnq : 0 ≤ q.offset.toInt := by omega
    by_cases hltq : q.offset.toInt.toNat < blk.size
    · have hbound : q.offset.toInt.toNat < (blk.set p.offset.toInt.toNat v hlt).size := by
        rw [Array.size_set hlt]
        exact hltq
      rw [readByte_of_lookup hqalloc' hnnq hbound, readByte_of_lookup hqlookup hnnq hltq]
      exact congrArg Result.ok (Array.getElem_set_ne hlt hltq (by omega))
    · have hbound : ¬ q.offset.toInt.toNat < (blk.set p.offset.toInt.toNat v hlt).size := by
        rw [Array.size_set hlt]
        exact hltq
      rw [readByte_ub_of_out_of_bounds hqalloc' hnq hbound,
        readByte_ub_of_out_of_bounds hqlookup hnq hltq]

theorem writeU64LE_preserves_other_alloc {h h' : SepHeap} {p : Ptr} {v : UInt64}
    {k : AllocId} (hw : writeU64LE h p v = .ok h') (hk : k ≠ p.alloc) :
    h' k = h k := by
  obtain ⟨blk, hle, hl, hnn, hh'⟩ := exists_of_writeU64LE_eq_ok hw
  rw [hh']
  simp [hk]

theorem writeU64LE_readByte_in_range {h h' : SepHeap} {p q : Ptr} {v : UInt64} {j : Nat}
    (hw : writeU64LE h p v = .ok h') (hj : j < 8) (halloc : q.alloc = p.alloc)
    (hoff : q.offset.toInt = p.offset.toInt + (j : Int)) :
    readByte h' q = .ok (unpackU64LEByte v j) := by
  obtain ⟨blk, hle, hl, hnn, hh'⟩ := exists_of_writeU64LE_eq_ok hw
  have halloc' : h' p.alloc = some (writeU64Block blk p.offset.toInt.toNat v) := by
    rw [hh']
    simp
  have hqalloc' : h' q.alloc = some (writeU64Block blk p.offset.toInt.toNat v) := by
    have htmp := halloc'
    rwa [← halloc] at htmp
  have hnnq : 0 ≤ q.offset.toInt := by omega
  have hqnat : q.offset.toInt.toNat = p.offset.toInt.toNat + j := by omega
  have hbound_blk : p.offset.toInt.toNat + j < blk.size := by omega
  have hbound' : q.offset.toInt.toNat < (writeU64Block blk p.offset.toInt.toNat v).size := by
    rw [writeU64Block_size, hqnat]
    exact hbound_blk
  rw [readByte_of_lookup hqalloc' hnnq hbound']
  congr 1
  calc (writeU64Block blk p.offset.toInt.toNat v)[q.offset.toInt.toNat]'hbound'
      = (writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat + j]'(by
          rw [writeU64Block_size]; exact hbound_blk) :=
        array_getElem_eq_of_index_eq hqnat hbound' _
    _ = unpackU64LEByte v j := writeU64Block_getElem_in_range hj hbound_blk

theorem writeU64LE_readByte_outside {h h' : SepHeap} {p q : Ptr} {v : UInt64}
    (hw : writeU64LE h p v = .ok h') (halloc : q.alloc = p.alloc)
    (hout : ∀ j : Nat, j < 8 → q.offset.toInt ≠ p.offset.toInt + (j : Int)) :
    readByte h' q = readByte h q := by
  obtain ⟨blk, hle, hl, hnn, hh'⟩ := exists_of_writeU64LE_eq_ok hw
  have halloc' : h' p.alloc = some (writeU64Block blk p.offset.toInt.toNat v) := by
    rw [hh']
    simp
  have hqalloc' : h' q.alloc = some (writeU64Block blk p.offset.toInt.toNat v) := by
    have htmp := halloc'
    rwa [← halloc] at htmp
  have hqlookup : h q.alloc = some blk := by
    have htmp := hl
    rwa [← halloc] at htmp
  by_cases hnq : q.offset.toInt < 0
  · rw [readByte_ub_of_negative hqalloc' hnq, readByte_ub_of_negative hqlookup hnq]
  · have hnnq : 0 ≤ q.offset.toInt := by omega
    by_cases hltq : q.offset.toInt.toNat < blk.size
    · have hbound : q.offset.toInt.toNat < (writeU64Block blk p.offset.toInt.toNat v).size := by
        rw [writeU64Block_size]
        exact hltq
      have hout' : ¬ (p.offset.toInt.toNat ≤ q.offset.toInt.toNat
          ∧ q.offset.toInt.toNat < p.offset.toInt.toNat + 8) := by
        rintro ⟨hlo, hhi⟩
        apply hout (q.offset.toInt.toNat - p.offset.toInt.toNat) (by omega)
        omega
      rw [readByte_of_lookup hqalloc' hnnq hbound, readByte_of_lookup hqlookup hnnq hltq]
      exact congrArg Result.ok (writeU64Block_getElem_outside hltq hout')
    · have hbound : ¬ q.offset.toInt.toNat < (writeU64Block blk p.offset.toInt.toNat v).size := by
        rw [writeU64Block_size]
        exact hltq
      rw [readByte_ub_of_out_of_bounds hqalloc' hnq hbound,
        readByte_ub_of_out_of_bounds hqlookup hnq hltq]

theorem readU64LE_writeU64LE {h h' : SepHeap} {p : Ptr} {v : UInt64}
    (hw : writeU64LE h p v = .ok h') : readU64LE h' p = .ok v := by
  obtain ⟨blk, hle, hl, hnn, hh'⟩ := exists_of_writeU64LE_eq_ok hw
  have halloc' : h' p.alloc = some (writeU64Block blk p.offset.toInt.toNat v) := by
    rw [hh']
    simp
  have hbound' : p.offset.toInt.toNat + 8 ≤ (writeU64Block blk p.offset.toInt.toNat v).size := by
    rw [writeU64Block_size]
    exact hle
  rw [readU64LE_of_lookup halloc' hnn hbound']
  congr 1
  calc packU64LE ((writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat]'(by omega))
        ((writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat + 1]'(by omega))
        ((writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat + 2]'(by omega))
        ((writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat + 3]'(by omega))
        ((writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat + 4]'(by omega))
        ((writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat + 5]'(by omega))
        ((writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat + 6]'(by omega))
        ((writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat + 7]'(by omega))
      = packU64LE (unpackU64LEByte v 0) (unpackU64LEByte v 1) (unpackU64LEByte v 2)
          (unpackU64LEByte v 3) (unpackU64LEByte v 4) (unpackU64LEByte v 5)
          (unpackU64LEByte v 6) (unpackU64LEByte v 7) := by
        have hb0 : (writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat]'(by rw [writeU64Block_size]; omega)
            = unpackU64LEByte v 0 := writeU64Block_getElem_in_range (j := 0) (by omega) (by omega)
        have hb1 : (writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat + 1]'(by rw [writeU64Block_size]; omega)
            = unpackU64LEByte v 1 := writeU64Block_getElem_in_range (j := 1) (by omega) (by omega)
        have hb2 : (writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat + 2]'(by rw [writeU64Block_size]; omega)
            = unpackU64LEByte v 2 := writeU64Block_getElem_in_range (j := 2) (by omega) (by omega)
        have hb3 : (writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat + 3]'(by rw [writeU64Block_size]; omega)
            = unpackU64LEByte v 3 := writeU64Block_getElem_in_range (j := 3) (by omega) (by omega)
        have hb4 : (writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat + 4]'(by rw [writeU64Block_size]; omega)
            = unpackU64LEByte v 4 := writeU64Block_getElem_in_range (j := 4) (by omega) (by omega)
        have hb5 : (writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat + 5]'(by rw [writeU64Block_size]; omega)
            = unpackU64LEByte v 5 := writeU64Block_getElem_in_range (j := 5) (by omega) (by omega)
        have hb6 : (writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat + 6]'(by rw [writeU64Block_size]; omega)
            = unpackU64LEByte v 6 := writeU64Block_getElem_in_range (j := 6) (by omega) (by omega)
        have hb7 : (writeU64Block blk p.offset.toInt.toNat v)[p.offset.toInt.toNat + 7]'(by rw [writeU64Block_size]; omega)
            = unpackU64LEByte v 7 := writeU64Block_getElem_in_range (j := 7) (by omega) (by omega)
        simp only [hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
    _ = v := packU64LE_unpackU64LEByte v

abbrev HProp := SepHeap → Prop

def HProp.emp : HProp := fun h => h = SepHeap.empty

def HProp.sepStar (P Q : HProp) : HProp :=
  fun h => ∃ h1 h2, SepHeap.disjoint h1 h2 ∧ h = SepHeap.union h1 h2 ∧ P h1 ∧ Q h2

def HProp.pointsToBlock (id : AllocId) (b : Block) : HProp :=
  fun h => h = SepHeap.singleton id b

theorem HProp.sepStar_comm {P Q : HProp} {h : SepHeap} :
    HProp.sepStar P Q h ↔ HProp.sepStar Q P h := by
  constructor
  · rintro ⟨h1, h2, hd, rfl, hp, hq⟩
    exact ⟨h2, h1, SepHeap.disjoint_symm hd, SepHeap.union_comm_of_disjoint hd, hq, hp⟩
  · rintro ⟨h1, h2, hd, rfl, hp, hq⟩
    exact ⟨h2, h1, SepHeap.disjoint_symm hd, SepHeap.union_comm_of_disjoint hd, hq, hp⟩

theorem HProp.sepStar_assoc {P Q R : HProp} {h : SepHeap} :
    HProp.sepStar (HProp.sepStar P Q) R h ↔ HProp.sepStar P (HProp.sepStar Q R) h := by
  constructor
  · rintro ⟨x, y, hdxy, rfl, ⟨a1, a2, hd12, rfl, hp, hq⟩, hr⟩
    have hd_a1y : SepHeap.disjoint a1 y := by
      intro k
      rcases hdxy k with hk | hk
      · cases h1k : a1 k <;> simp_all [SepHeap.union]
      · exact Or.inr hk
    refine ⟨a1, SepHeap.union a2 y, SepHeap.disjoint_union_right hd12 hd_a1y,
      SepHeap.union_assoc _ _ _, hp, ⟨a2, y, ?_, rfl, hq, hr⟩⟩
    intro k
    rcases hdxy k with hk | hk
    · cases h2k : a2 k with
      | none => exact Or.inl rfl
      | some b =>
        exfalso
        cases h1k : a1 k <;> simp [SepHeap.union, h1k, h2k] at hk
    · exact Or.inr hk
  · rintro ⟨a1, x, hdax, rfl, hp, ⟨a2, y, hd2y, rfl, hq, hr⟩⟩
    have hd12 : SepHeap.disjoint a1 a2 := by
      intro k
      rcases hdax k with hk | hk
      · exact Or.inl hk
      · cases h2k : a2 k <;> simp_all [SepHeap.union]
    have hd_a1y : SepHeap.disjoint a1 y := by
      intro k
      rcases hdax k with hk | hk
      · exact Or.inl hk
      · cases h2k : a2 k <;> simp_all [SepHeap.union]
    refine ⟨SepHeap.union a1 a2, y, SepHeap.disjoint_union_left hd_a1y hd2y,
      (SepHeap.union_assoc _ _ _).symm, ⟨a1, a2, hd12, rfl, hp, hq⟩, hr⟩

theorem HProp.sepStar_emp_left {P : HProp} {h : SepHeap} :
    HProp.sepStar HProp.emp P h ↔ P h := by
  constructor
  · rintro ⟨h1, h2, hd, rfl, rfl, hp⟩
    rw [SepHeap.union_empty_left]
    exact hp
  · intro hp
    exact ⟨SepHeap.empty, h, SepHeap.disjoint_empty_left h,
      (SepHeap.union_empty_left h).symm, rfl, hp⟩

theorem HProp.sepStar_emp_right {P : HProp} {h : SepHeap} :
    HProp.sepStar P HProp.emp h ↔ P h := by
  constructor
  · rintro ⟨h1, h2, hd, rfl, hp, rfl⟩
    rw [SepHeap.union_empty_right]
    exact hp
  · intro hp
    exact ⟨h, SepHeap.empty, SepHeap.disjoint_empty_right h,
      (SepHeap.union_empty_right h).symm, hp, rfl⟩

theorem HProp.sepStar_mono {P P' Q Q' : HProp}
    (hp : ∀ h : SepHeap, P h → P' h) (hq : ∀ h : SepHeap, Q h → Q' h) :
    ∀ h : SepHeap, HProp.sepStar P Q h → HProp.sepStar P' Q' h := by
  rintro h ⟨h1, h2, hd, hh, hp1, hq2⟩
  exact ⟨h1, h2, hd, hh, hp h1 hp1, hq h2 hq2⟩

def FramePreserving {α : Type u} (f : SepHeap → Result (α × SepHeap)) : Prop :=
  ∀ h1 h2 : SepHeap, ∀ (a : α) (h1' : SepHeap), SepHeap.disjoint h1 h2 →
    f h1 = .ok (a, h1') →
      SepHeap.disjoint h1' h2 ∧ f (SepHeap.union h1 h2) = .ok (a, SepHeap.union h1' h2)

theorem HProp.wp_frame {α : Type u} {f : SepHeap → Result (α × SepHeap)}
    {P : HProp} {Q : α → HProp} {R : HProp}
    (hf : FramePreserving f)
    (hpost : ∀ h : SepHeap, P h → ∃ (a : α) (h' : SepHeap), f h = .ok (a, h') ∧ Q a h') :
    ∀ h : SepHeap, HProp.sepStar P R h →
      ∃ (a : α) (h' : SepHeap), f h = .ok (a, h') ∧ HProp.sepStar (Q a) R h' := by
  rintro h ⟨h1, h2, hd, rfl, hp, hr⟩
  obtain ⟨a, h1', hfe, hq⟩ := hpost h1 hp
  obtain ⟨hd', hf'⟩ := hf h1 h2 a h1' hd hfe
  exact ⟨a, SepHeap.union h1' h2, hf', ⟨h1', h2, hd', rfl, hq, hr⟩⟩

def allocBlock (h : SepHeap) (id : AllocId) (n : Nat) : Result SepHeap :=
  match h id with
  | some _ => .ub "allocation id already live"
  | none => .ok (fun k => if k = id then some (Array.replicate n (0 : UInt8)) else h k)

def freeBlock (h : SepHeap) (id : AllocId) : Result SepHeap :=
  match h id with
  | none => .ub "double free / invalid free"
  | some _ => .ok (fun k => if k = id then none else h k)

theorem exists_of_freeBlock_eq_ok {h h' : SepHeap} {id : AllocId}
    (hf : freeBlock h id = .ok h') :
    ∃ blk : Block, h id = some blk
      ∧ h' = fun k => if k = id then none else h k := by
  unfold freeBlock at hf
  by_cases hl0 : h id = none
  · simp only [hl0] at hf
    cases hf
  · obtain ⟨blk, hl'⟩ := Option.ne_none_iff_exists.mp hl0
    have hl : h id = some blk := hl'.symm
    simp only [hl] at hf
    exact ⟨blk, hl, (Result.ok.inj hf).symm⟩

theorem allocBlock_fresh_union {h : SepHeap} {id : AllocId} {n : Nat}
    (hh : h id = none) :
    allocBlock h id n
      = .ok (SepHeap.union (SepHeap.singleton id (Array.replicate n (0 : UInt8))) h) := by
  have hfun : (fun k => if k = id then some (Array.replicate n (0 : UInt8)) else h k)
      = SepHeap.union (SepHeap.singleton id (Array.replicate n (0 : UInt8))) h := by
    funext k
    by_cases hk : k = id <;> simp [hk, SepHeap.union, SepHeap.singleton]
  unfold allocBlock
  simp only [hh]
  rw [hfun]

theorem allocBlock_disjoint_singleton {h : SepHeap} {id : AllocId} {n : Nat}
    (hh : h id = none) :
    SepHeap.disjoint (SepHeap.singleton id (Array.replicate n (0 : UInt8))) h := by
  intro k
  by_cases hk : k = id
  · subst hk
    exact Or.inr hh
  · exact Or.inl (SepHeap.singleton_apply_ne hk _)

theorem freeBlock_dangling_readByte {h h' : SepHeap} {id : AllocId}
    (hf : freeBlock h id = .ok h') (off : Int64) :
    readByte h' { alloc := id, offset := off } = .ub "dangling pointer dereference" := by
  obtain ⟨_blk, _hl, hh'⟩ := exists_of_freeBlock_eq_ok hf
  apply readByte_ub_of_none
  rw [hh']
  simp

theorem freeBlock_dangling_readU64LE {h h' : SepHeap} {id : AllocId}
    (hf : freeBlock h id = .ok h') (off : Int64) :
    readU64LE h' { alloc := id, offset := off } = .ub "dangling pointer dereference" := by
  obtain ⟨_blk, _hl, hh'⟩ := exists_of_freeBlock_eq_ok hf
  have hnone : h' ({ alloc := id, offset := off } : Ptr).alloc = none := by
    show h' id = none
    rw [hh']
    simp
  unfold readU64LE
  simp only [hnone]

theorem freeBlock_double_free_ub {h h' : SepHeap} {id : AllocId}
    (hf : freeBlock h id = .ok h') :
    freeBlock h' id = .ub "double free / invalid free" := by
  obtain ⟨_blk, _hl, hh'⟩ := exists_of_freeBlock_eq_ok hf
  have hnone : h' id = none := by
    rw [hh']
    simp
  unfold freeBlock
  simp only [hnone]

theorem freeBlock_frame {h1 h2 h1' : SepHeap} {id : AllocId}
    (hd : SepHeap.disjoint h1 h2) (hf : freeBlock h1 id = .ok h1') :
    SepHeap.disjoint h1' h2
      ∧ freeBlock (SepHeap.union h1 h2) id = .ok (SepHeap.union h1' h2) := by
  obtain ⟨blk, hl, hh'⟩ := exists_of_freeBlock_eq_ok hf
  have hne' : ∀ k : AllocId, k ≠ id → h1' k = h1 k := by
    intro k hk
    rw [hh']
    simp [hk]
  have h1'id : h1' id = none := by
    rw [hh']
    simp
  have h2id : h2 id = none := by
    have hd2 := hd id
    rw [hl] at hd2
    rcases hd2 with hbad | hnone2
    · simp at hbad
    · exact hnone2
  constructor
  · intro k
    by_cases hk : k = id
    · subst hk
      exact Or.inl h1'id
    · rw [hne' k hk]
      exact hd k
  · have hunion : SepHeap.union h1 h2 id = some blk :=
      SepHeap.union_apply_of_some_left hl
    unfold freeBlock
    simp only [hunion]
    congr 1
    funext k
    by_cases hk : k = id
    · subst hk
      simp [SepHeap.union, h1'id, h2id]
    · simp [hk, hne' k hk, SepHeap.union]

def readArrU64LE (h : SepHeap) (p : Ptr) (n : Nat) (idx : Int64) : Result UInt64 := do
  if idx.toInt < 0 || idx.toInt ≥ n then .ub "heap array index out of bounds (u64)"
  else
    let q ← ptrAdd p (Int64.ofInt (idx.toInt * 8))
    readU64LE h q

def writeArrU64LE (h : SepHeap) (p : Ptr) (n : Nat) (idx : Int64) (v : UInt64) : Result SepHeap := do
  if idx.toInt < 0 || idx.toInt ≥ n then .ub "heap array index out of bounds (u64)"
  else
    let q ← ptrAdd p (Int64.ofInt (idx.toInt * 8))
    writeU64LE h q v

def readArrByte (h : SepHeap) (p : Ptr) (n : Nat) (idx : Int64) : Result UInt8 := do
  if idx.toInt < 0 || idx.toInt ≥ n then .ub "heap array index out of bounds (u8)"
  else
    let q ← ptrAdd p idx
    readByte h q

def writeArrByte (h : SepHeap) (p : Ptr) (n : Nat) (idx : Int64) (v : UInt8) : Result SepHeap := do
  if idx.toInt < 0 || idx.toInt ≥ n then .ub "heap array index out of bounds (u8)"
  else
    let q ← ptrAdd p idx
    writeByte h q v

def zeroBytes (h : SepHeap) (p : Ptr) (n : Nat) : Result SepHeap :=
  match h p.alloc with
  | none => .ub "dangling pointer dereference (zeroBytes)"
  | some blk =>
    if p.offset.toInt < 0 then .ub "negative pointer offset (zeroBytes)"
    else
      let off := p.offset.toInt.toNat
      if off + n ≤ blk.size then
        let blk' := blk.mapIdx fun i b => if off ≤ i ∧ i < off + n then (0 : UInt8) else b
        .ok (fun k => if k = p.alloc then some blk' else h k)
      else .ub "out-of-bounds memory write (zeroBytes)"

def copyBytes (h : SepHeap) (dst src : Ptr) (n : Nat) : Result SepHeap :=
  match h dst.alloc, h src.alloc with
  | none, _ => .ub "dangling pointer dereference (copyBytes dst)"
  | _, none => .ub "dangling pointer dereference (copyBytes src)"
  | some dstBlk, some srcBlk =>
    if dst.offset.toInt < 0 || src.offset.toInt < 0 then .ub "negative pointer offset (copyBytes)"
    else
      let doff := dst.offset.toInt.toNat
      let soff := src.offset.toInt.toNat
      if hbounds : doff + n ≤ dstBlk.size ∧ soff + n ≤ srcBlk.size then
        let dstBlk' := dstBlk.mapIdx fun i b =>
          if hlt : doff ≤ i ∧ i < doff + n then
            srcBlk[soff + (i - doff)]'(by omega)
          else b
        .ok (fun k => if k = dst.alloc then some dstBlk' else h k)
      else .ub "out-of-bounds memory copy (copyBytes)"

def compareBytesCTAux (b1 b2 : Block) (o1 o2 : Nat) (h1 : o1 + n ≤ b1.size) (h2 : o2 + n ≤ b2.size) :
    (k : Nat) → k ≤ n → UInt8 → UInt8
  | 0, _, acc => acc
  | m + 1, hm, acc =>
    let idx := n - (m + 1)
    let x := b1[o1 + idx]'(by omega)
    let y := b2[o2 + idx]'(by omega)
    compareBytesCTAux b1 b2 o1 o2 h1 h2 m (by omega) (acc ||| (x ^^^ y))

def compareBytesCT (h : SepHeap) (p1 p2 : Ptr) (n : Nat) : Result Int64 :=
  match h p1.alloc, h p2.alloc with
  | none, _ => .ub "dangling pointer dereference (compareBytesCT)"
  | _, none => .ub "dangling pointer dereference (compareBytesCT)"
  | some b1, some b2 =>
    if p1.offset.toInt < 0 || p2.offset.toInt < 0 then .ub "negative pointer offset (compareBytesCT)"
    else
      let o1 := p1.offset.toInt.toNat
      let o2 := p2.offset.toInt.toNat
      if hbounds : o1 + n ≤ b1.size ∧ o2 + n ≤ b2.size then
        let diff := compareBytesCTAux b1 b2 o1 o2 hbounds.1 hbounds.2 n (Nat.le_refl n) (0 : UInt8)
        .ok (if diff == (0 : UInt8) then (1 : Int64) else (0 : Int64))
      else .ub "out-of-bounds memory read (compareBytesCT)"

def allocConstU64Arr (h : SepHeap) (id : AllocId) (vals : Array UInt64) : Result SepHeap :=
  match h id with
  | some _ => .ub "allocation id already live"
  | none =>
    let blk : Block := Array.ofFn (n := vals.size * 8) fun i =>
      unpackU64LEByte (vals[i.1 / 8]'(Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.2 (Nat.mul_comm _ _)))) (i.1 % 8)
    .ok (fun k => if k = id then some blk else h k)

def packU32LE (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)

def unpackU32LEByte (v : UInt32) (i : Nat) : UInt8 :=
  ((v >>> UInt32.ofNat (8 * i)) &&& 0xFF).toUInt8

def writeU32Block (blk : Block) (off : Nat) (v : UInt32) : Block :=
  blk.mapIdx fun i b => if off ≤ i ∧ i < off + 4 then unpackU32LEByte v (i - off) else b

def readU32LE (h : SepHeap) (p : Ptr) : Result UInt32 :=
  match h p.alloc with
  | none => .ub "dangling pointer dereference (u32)"
  | some blk =>
    if p.offset.toInt < 0 then .ub "pointer offset negative (u32)"
    else
      let off := p.offset.toInt.toNat
      if hlt : off + 4 ≤ blk.size then
        .ok (packU32LE (blk[off]'(by omega)) (blk[off + 1]'(by omega))
          (blk[off + 2]'(by omega)) (blk[off + 3]'(by omega)))
      else .ub "pointer access out of bounds (u32)"

def writeU32LE (h : SepHeap) (p : Ptr) (v : UInt32) : Result SepHeap :=
  match h p.alloc with
  | none => .ub "dangling pointer dereference (u32)"
  | some blk =>
    if p.offset.toInt < 0 then .ub "pointer offset negative (u32)"
    else
      let off := p.offset.toInt.toNat
      if off + 4 ≤ blk.size then
        .ok (fun k => if k = p.alloc then some (writeU32Block blk off v) else h k)
      else .ub "pointer access out of bounds (u32)"

def readArrU32LE (h : SepHeap) (p : Ptr) (n : Nat) (idx : Int64) : Result UInt32 := do
  if idx.toInt < 0 || idx.toInt ≥ n then .ub "heap array index out of bounds (u32)"
  else
    let q ← ptrAdd p (Int64.ofInt (idx.toInt * 4))
    readU32LE h q

def writeArrU32LE (h : SepHeap) (p : Ptr) (n : Nat) (idx : Int64) (v : UInt32) : Result SepHeap := do
  if idx.toInt < 0 || idx.toInt ≥ n then .ub "heap array index out of bounds (u32)"
  else
    let q ← ptrAdd p (Int64.ofInt (idx.toInt * 4))
    writeU32LE h q v

def readBoolByte (h : SepHeap) (p : Ptr) : Result Bool := do
  let b ← readByte h p
  pure (b != (0 : UInt8))

def writeBoolByte (h : SepHeap) (p : Ptr) (v : Bool) : Result SepHeap :=
  writeByte h p (if v then (1 : UInt8) else (0 : UInt8))

def readBytesSlice (h : SepHeap) (p : Ptr) (arrLen : Nat) (lo hi : Int64) : Result (Array UInt8) :=
  if lo.toInt < 0 then .ub "slice low index negative"
  else if lo.toInt > hi.toInt then .ub "slice low > high"
  else if hi.toInt.toNat > arrLen then .ub "slice high index out of bounds"
  else
    match h p.alloc with
    | none => .ub "dangling pointer dereference (readBytesSlice)"
    | some blk =>
      if p.offset.toInt < 0 then .ub "negative pointer offset (readBytesSlice)"
      else
        let off := p.offset.toInt.toNat
        if off + hi.toInt.toNat ≤ blk.size then
          .ok (blk.extract (off + lo.toInt.toNat) (off + hi.toInt.toNat))
        else .ub "out-of-bounds memory read (readBytesSlice)"

def writeBytesSlice (h : SepHeap) (p : Ptr) (arrLen : Nat) (lo hi : Int64) (src : Array UInt8) : Result SepHeap :=
  if lo.toInt < 0 then .ub "slice low index negative"
  else if lo.toInt > hi.toInt then .ub "slice low > high"
  else if hi.toInt.toNat > arrLen then .ub "slice high index out of bounds"
  else
    match h p.alloc with
    | none => .ub "dangling pointer dereference (writeBytesSlice)"
    | some blk =>
      if p.offset.toInt < 0 then .ub "negative pointer offset (writeBytesSlice)"
      else
        let off := p.offset.toInt.toNat
        if hbounds : off + hi.toInt.toNat ≤ blk.size then
          let loN := lo.toInt.toNat
          let hiN := hi.toInt.toNat
          let n := min (hiN - loN) src.size
          let dstOff := off + loN
          let blk' := blk.mapIdx fun i b =>
            if hlt : dstOff ≤ i ∧ i < dstOff + n then
              src[i - dstOff]'(by omega)
            else b
          .ok (fun k => if k = p.alloc then some blk' else h k)
        else .ub "out-of-bounds memory write (writeBytesSlice)"

def compareHeapSliceCT (h : SepHeap) (p : Ptr) (n : Nat) (s : Array UInt8) : Result Int64 :=
  match h p.alloc with
  | none => .ub "dangling pointer dereference (compareHeapSliceCT)"
  | some blk =>
    if p.offset.toInt < 0 then .ub "negative pointer offset (compareHeapSliceCT)"
    else
      let off := p.offset.toInt.toNat
      if hbounds : off + n ≤ blk.size then
        if hs : n = s.size then
          let diff := compareBytesCTAux blk s off 0 hbounds (by omega) n (Nat.le_refl n) (0 : UInt8)
          .ok (if diff == (0 : UInt8) then (1 : Int64) else (0 : Int64))
        else .ok (0 : Int64)
      else .ub "out-of-bounds memory read (compareHeapSliceCT)"

def allocConstByteArr (h : SepHeap) (id : AllocId) (vals : Array UInt8) : Result SepHeap :=
  match h id with
  | some _ => .ub "allocation id already live"
  | none => .ok (fun k => if k = id then some vals else h k)

def readSliceI64LE (h : SepHeap) (p : Ptr) (n : Int64) (idx : Int64) : Result Int64 := do
  if idx.toInt < 0 || idx.toInt ≥ n.toInt then .ub "heap slice index out of bounds (i64)"
  else if idx.toInt * 8 > i64MaxInt then .ub "heap slice byte offset overflow (i64)"
  else
    let q ← ptrAdd p (Int64.ofInt (idx.toInt * 8))
    readI64LE h q

def writeSliceI64LE (h : SepHeap) (p : Ptr) (n : Int64) (idx : Int64) (v : Int64) : Result SepHeap := do
  if idx.toInt < 0 || idx.toInt ≥ n.toInt then .ub "heap slice index out of bounds (i64)"
  else if idx.toInt * 8 > i64MaxInt then .ub "heap slice byte offset overflow (i64)"
  else
    let q ← ptrAdd p (Int64.ofInt (idx.toInt * 8))
    writeI64LE h q v

def readI8 (h : SepHeap) (p : Ptr) : Result Int8 := do
  let b ← readByte h p
  pure b.toInt8

def writeI8 (h : SepHeap) (p : Ptr) (v : Int8) : Result SepHeap :=
  writeByte h p v.toUInt8

def readArrI8 (h : SepHeap) (p : Ptr) (n : Nat) (idx : Int64) : Result Int8 := do
  if idx.toInt < 0 || idx.toInt ≥ n then .ub "heap array index out of bounds (i8)"
  else
    let q ← ptrAdd p idx
    readI8 h q

def writeArrI8 (h : SepHeap) (p : Ptr) (n : Nat) (idx : Int64) (v : Int8) : Result SepHeap := do
  if idx.toInt < 0 || idx.toInt ≥ n then .ub "heap array index out of bounds (i8)"
  else
    let q ← ptrAdd p idx
    writeI8 h q v

def indexHeapArr2DI8 (p : Ptr) (rows cols : Nat) (rowIdx : Int64) : Result Ptr :=
  if rowIdx.toInt < 0 || rowIdx.toInt ≥ rows then .ub "heap 2d array row index out of bounds (i8)"
  else if rowIdx.toInt * cols > i64MaxInt then .ub "heap 2d array row offset overflow (i8)"
  else ptrAdd p (Int64.ofInt (rowIdx.toInt * cols))

def readArrI64LE (h : SepHeap) (p : Ptr) (n : Nat) (idx : Int64) : Result Int64 := do
  if idx.toInt < 0 || idx.toInt ≥ n then .ub "heap array index out of bounds (i64)"
  else if idx.toInt * 8 > i64MaxInt then .ub "heap array byte offset overflow (i64)"
  else
    let q ← ptrAdd p (Int64.ofInt (idx.toInt * 8))
    readI64LE h q

def writeArrI64LE (h : SepHeap) (p : Ptr) (n : Nat) (idx : Int64) (v : Int64) : Result SepHeap := do
  if idx.toInt < 0 || idx.toInt ≥ n then .ub "heap array index out of bounds (i64)"
  else if idx.toInt * 8 > i64MaxInt then .ub "heap array byte offset overflow (i64)"
  else
    let q ← ptrAdd p (Int64.ofInt (idx.toInt * 8))
    writeI64LE h q v

def readSliceI64LEOpt (h : SepHeap) (p : Option Ptr) (n : Int64) (idx : Int64) : Result Int64 :=
  if n.toInt < 0 then .ub "negative heap slice length"
  else if idx.toInt < 0 || idx.toInt ≥ n.toInt then .ub "heap slice index out of bounds (i64)"
  else match p with
    | none => .ub "nil heap slice dereference (i64)"
    | some q => readSliceI64LE h q n idx

def subSliceI64Opt (s : Option Ptr × Int64) (lo hi : Int64) : Result (Option Ptr × Int64) :=
  if s.2.toInt < 0 then .ub "negative heap slice length"
  else if lo.toInt < 0 then .ub "slice low index negative"
  else if lo.toInt > hi.toInt then .ub "slice low > high"
  else if hi.toInt > s.2.toInt then .ub "slice high index out of bounds"
  else match s.1 with
    | none =>
      if lo.toInt == 0 && hi.toInt == 0 then .ok (none, (0 : Int64))
      else .ub "nil heap slice sub-slice out of bounds"
    | some p =>
      if lo.toInt * 8 > i64MaxInt then .ub "heap slice byte offset overflow (i64)"
      else do
        let q ← ptrAdd p (Int64.ofInt (lo.toInt * 8))
        .ok (some q, Int64.ofInt (hi.toInt - lo.toInt))

def sliceEqualI64Aux (h : SepHeap) (pa pb : Ptr) (n : Int64) (i : Nat) : Nat → Result Bool
  | 0 => .ok true
  | fuel + 1 => do
    let va ← readSliceI64LE h pa n (Int64.ofInt (i : Int))
    let vb ← readSliceI64LE h pb n (Int64.ofInt (i : Int))
    if va != vb then .ok false
    else sliceEqualI64Aux h pa pb n (i + 1) fuel

def sliceEqualI64Opt (h : SepHeap) (a b : Option Ptr × Int64) : Result Bool := do
  if a.2.toInt < 0 || b.2.toInt < 0 then .ub "negative heap slice length"
  else if a.2 != b.2 then .ok false
  else
    let n := a.2.toInt.toNat
    if n == 0 then .ok true
    else if a.2.toInt * 8 > i64MaxInt then .ub "heap slice byte size overflow (i64)"
    else match a.1, b.1 with
      | some pa, some pb =>
        let _ ← readSliceI64LE h pa a.2 (0 : Int64)
        let _ ← readSliceI64LE h pb b.2 (0 : Int64)
        let _ ← readSliceI64LE h pa a.2 (Int64.ofInt ((n - 1 : Nat) : Int))
        let _ ← readSliceI64LE h pb b.2 (Int64.ofInt ((n - 1 : Nat) : Int))
        sliceEqualI64Aux h pa pb a.2 0 n
      | _, _ => .ub "nil heap slice dereference (slice.equal)"

end LeadinTrusted
