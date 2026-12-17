import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage24RelSortCaptured
import TinyQueryVerified.Stage24RelSortSpec

namespace TinyQueryVerified.Stage24RelSortProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage24RelSortCaptured
open TinyQueryVerified.Stage24RelSortSpec

/-! ## Shared `Int64` / `Slice` helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : Int64.size = 2 ^ 64 := rfl
  rw [hsz]
  unfold i64MaxInt at hmax
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem int64_ofNat_eq_ofInt (n : Nat) : Int64.ofNat n = Int64.ofInt (n : Int) := by
  exact Int64.toBitVec_inj.mp (by simp [Int64.toBitVec_ofInt, BitVec.ofInt_natCast])

private theorem int64_toInt_ofNat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofNat n).toInt = (n : Int) := by
  rw [int64_ofNat_eq_ofInt]
  exact int64_toInt_ofInt_nat hmax

private theorem int64_sub_nat {a b : Nat} (hle : b ≤ a) (hmax : (a : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) - Int64.ofInt (b : Int)).toInt = ((a - b : Nat) : Int) := by
  rw [Int64.toInt_sub, int64_toInt_ofInt_nat hmax, int64_toInt_ofInt_nat (by omega)]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem int64_add_one_nat {a : Nat} (hmax : ((a + 1 : Nat) : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) + (1 : I64)).toInt = ((a + 1 : Nat) : Int) := by
  rw [Int64.toInt_add, int64_toInt_ofInt_nat (by omega)]
  have h1 : (1 : I64).toInt = 1 := rfl
  rw [h1]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem int64_sub_one_nat {a : Nat} (hpos : 1 ≤ a) (hmax : (a : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) - (1 : I64)).toInt = ((a - 1 : Nat) : Int) := by
  rw [Int64.toInt_sub, int64_toInt_ofInt_nat hmax]
  have h1 : (1 : I64).toInt = 1 := rfl
  rw [h1]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem sliceLen_ok {α : Type} (s : Array α) (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]

private theorem sliceSub_ok_toInt {α : Type} (s : Array α) (lo hi : Int64)
    (loN hiN : Nat)
    (hlo : lo.toInt = (loN : Int)) (hhi : hi.toInt = (hiN : Int))
    (hle : loN ≤ hiN) (hsz : hiN ≤ s.size) :
    sliceSub s lo hi = .ok (s.extract loN hiN) := by
  unfold sliceSub
  rw [hlo, hhi]
  have h1 : ¬ ((loN : Int) < 0) := by omega
  have h2 : ¬ ((loN : Int) > (hiN : Int)) := by omega
  have h3 : ¬ (hiN > s.size) := by omega
  simp only [h1, h2, Int.toNat_natCast, h3, ↓reduceIte]

private theorem sliceGet_ok_toInt {α : Type} (s : Array α) (idx : Int64) (idxN : Nat)
    (hidx : idx.toInt = (idxN : Int)) (hlt : idxN < s.size) :
    sliceGet s idx = .ok (s[idxN]'hlt) := by
  unfold sliceGet
  rw [hidx]
  have h1 : ¬ ((idxN : Int) < 0) := by omega
  simp only [h1, ↓reduceIte, Int.toNat_natCast, hlt, ↓reduceDIte]

private theorem int64_ge_iff (a b : Int64) : (a ≥ b) ↔ b.toInt ≤ a.toInt := by
  change b ≤ a ↔ b.toInt ≤ a.toInt
  exact Int64.le_iff_toInt_le

private theorem int64_gt_iff (a b : Int64) : (a > b) ↔ b.toInt < a.toInt := by
  change b < a ↔ b.toInt < a.toInt
  exact Int64.lt_iff_toInt_lt

/-! ## 1. `order_cmp` & `cell_order_less` exactness and NULL laws -/

theorem order_cmp_and_cell_order_less_exact (x y : Cell) (desc nulls_first : OdinBool) :
    order_cmp x y = .ok (orderCmpSpec x y) ∧
    cell_order_less x y desc nulls_first = .ok (cellOrderLessSpec x y desc nulls_first) ∧
    (x.kind = .NULL → y.kind = .NULL → cell_order_less x y desc nulls_first = .ok (false, false)) ∧
    (x.kind = .NULL → y.kind ≠ .NULL → cell_order_less x y desc nulls_first = .ok (nulls_first, true)) ∧
    (x.kind ≠ .NULL → y.kind = .NULL → cell_order_less x y desc nulls_first = .ok (!nulls_first, true)) := by
  have hOrd : order_cmp x y = .ok (orderCmpSpec x y) := by
    unfold order_cmp orderCmpSpec
    cases hx : x.kind <;> cases hy : y.kind <;> simp [kindOrd, result_pure_eq]
  have hCol : cell_order_less x y desc nulls_first = .ok (cellOrderLessSpec x y desc nulls_first) := by
    unfold cell_order_less cellOrderLessSpec
    cases hx : x.kind <;> cases hy : y.kind
    all_goals
      simp only [beq_self_eq_true, reduceCtorEq, Bool.true_or, Bool.or_true, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte, result_pure_eq]
    all_goals
      try rfl
    all_goals
      rw [hOrd, result_bind_ok]
      by_cases hc : orderCmpSpec x y != (0 : I64)
      · simp [hc]
      · simp [hc]
  refine ⟨hOrd, hCol, ?_, ?_, ?_⟩
  · intro hx hy; rw [hCol]; simp [cellOrderLessSpec, hx, hy]
  · intro hx hy; rw [hCol]
    have hne : (Kind.NULL == y.kind) = false := beq_false_of_ne (Ne.symm hy)
    simp [cellOrderLessSpec, hx, hne]
  · intro hx hy; rw [hCol]
    have hne : (x.kind == Kind.NULL) = false := beq_false_of_ne hx
    simp [cellOrderLessSpec, hy, hne]

/-! ## 2. `odinStringCompare` total preorder laws -/

private theorem odinStringCompareAux_refl (a : OdinString) :
    ∀ i, odinStringCompareAux a a i = (0 : I64) := by
  intro i
  induction h : min a.size a.size - i generalizing i with
  | zero =>
    have hge : ¬ (i < a.size) := by omega
    rw [odinStringCompareAux]
    have hnlt : ¬ (a.size < a.size) := Nat.lt_irrefl _
    simp [hge, hnlt]
  | succ k ih =>
    have hlt : i < a.size ∧ i < a.size := by omega
    rw [odinStringCompareAux]
    have hnirr : ¬ (a[i]'hlt.1 < a[i]'hlt.1) := by rw [UInt8.lt_iff_toNat_lt]; omega
    simp only [hlt, ↓reduceDIte, hnirr, ↓reduceIte]
    exact ih (i + 1) (by omega)

private theorem odinStringCompareAux_antisymm (a b : OdinString) :
    ∀ i, (odinStringCompareAux a b i).toInt = -(odinStringCompareAux b a i).toInt := by
  intro i
  have hm : ((-1 : I64)).toInt = -1 := rfl
  have hp : ((1 : I64)).toInt = 1 := rfl
  have hz : ((0 : I64)).toInt = 0 := rfl
  induction h : min a.size b.size - i generalizing i with
  | zero =>
    have hge1 : ¬ (i < a.size ∧ i < b.size) := by omega
    have hge2 : ¬ (i < b.size ∧ i < a.size) := by omega
    rw [odinStringCompareAux.eq_def a b i, odinStringCompareAux.eq_def b a i]
    simp only [hge1, hge2, ↓reduceDIte]
    by_cases hlt : a.size < b.size
    · have hgt : ¬ (b.size < a.size) := by omega
      have hgt2 : b.size > a.size := by omega
      simp [hlt, hgt, hgt2, hm, hp]
    · by_cases hgt : a.size > b.size
      · have hlt2 : b.size < a.size := by omega
        simp [hlt, hgt, hlt2, hm, hp]
      · have h1 : ¬ (b.size < a.size) := by omega
        have h2 : ¬ (b.size > a.size) := by omega
        simp [hlt, hgt, h1, h2, hz]
  | succ k ih =>
    have hlt1 : i < a.size ∧ i < b.size := by omega
    have hlt2 : i < b.size ∧ i < a.size := ⟨hlt1.2, hlt1.1⟩
    rw [odinStringCompareAux.eq_def a b i, odinStringCompareAux.eq_def b a i]
    simp only [hlt1, hlt2, ↓reduceDIte]
    have hba : ∀ (x y : UInt8), x < y ↔ x.toNat < y.toNat := fun _ _ => UInt8.lt_iff_toNat_lt
    by_cases h1 : a[i]'hlt1.1 < b[i]'hlt1.2
    · have h2 : ¬ (b[i]'hlt1.2 < a[i]'hlt1.1) := by rw [hba] at h1 ⊢; omega
      have h3 : b[i]'hlt1.2 > a[i]'hlt1.1 := h1
      simp [h1, h2, h3, hm, hp]
    · by_cases h2 : a[i]'hlt1.1 > b[i]'hlt1.2
      · have h3 : b[i]'hlt1.2 < a[i]'hlt1.1 := h2
        simp [h1, h2, h3, hm, hp]
      · have h3 : ¬ (b[i]'hlt1.2 < a[i]'hlt1.1) := h2
        have h4 : ¬ (b[i]'hlt1.2 > a[i]'hlt1.1) := h1
        simp only [h1, h2, h3, h4, ↓reduceIte]
        exact ih (i + 1) (by omega)

private theorem odinStringCompareAux_trans (a b c : OdinString) :
    ∀ i,
      ((odinStringCompareAux a b i).toInt ≤ 0 → (odinStringCompareAux b c i).toInt ≤ 0 →
        (odinStringCompareAux a c i).toInt ≤ 0) ∧
      ((odinStringCompareAux a b i).toInt < 0 → (odinStringCompareAux b c i).toInt ≤ 0 →
        (odinStringCompareAux a c i).toInt < 0) ∧
      ((odinStringCompareAux a b i).toInt ≤ 0 → (odinStringCompareAux b c i).toInt < 0 →
        (odinStringCompareAux a c i).toInt < 0) := by
  intro i
  have hm : ((-1 : I64)).toInt = -1 := rfl
  have hp : ((1 : I64)).toInt = 1 := rfl
  induction h : min a.size (min b.size c.size) - i generalizing i with
  | zero =>
    have hmin : ¬ (i < a.size ∧ i < b.size ∧ i < c.size) := by omega
    have hcmp_le : ∀ x y : OdinString, ¬ (i < x.size ∧ i < y.size) →
        (odinStringCompareAux x y i).toInt = if x.size < y.size then -1 else if x.size > y.size then 1 else 0 := by
      intro x y hng
      rw [odinStringCompareAux]
      simp only [hng, ↓reduceDIte]
      by_cases h1 : x.size < y.size
      · simp [h1, hm]
      · by_cases h2 : x.size > y.size
        · simp [h1, h2, hp]
        · simp [h1, h2]
    by_cases ha : i < a.size
    · by_cases hb : i < b.size
      · have hc : ¬ (i < c.size) := fun h' => hmin ⟨ha, hb, h'⟩
        have hbc : (odinStringCompareAux b c i).toInt = 1 := by
          rw [hcmp_le b c (by intro h'; exact hc h'.2)]
          have h1 : ¬ (b.size < c.size) := by omega
          have h2 : b.size > c.size := by omega
          simp [h1, h2]
        refine ⟨fun _ h2 => by omega, fun _ h2 => by omega, fun _ h2 => by omega⟩
      · have hab : (odinStringCompareAux a b i).toInt = 1 := by
          rw [hcmp_le a b (by intro h'; exact hb h'.2)]
          have h1 : ¬ (a.size < b.size) := by omega
          have h2 : a.size > b.size := by omega
          simp [h1, h2]
        refine ⟨fun h1 _ => by omega, fun h1 _ => by omega, fun h1 _ => by omega⟩
    · by_cases hc : i < c.size
      · have hac : (odinStringCompareAux a c i).toInt = -1 := by
          rw [hcmp_le a c (by intro h'; exact ha h'.1)]
          have h1 : a.size < c.size := by omega
          simp [h1]
        refine ⟨fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
      · by_cases hb : i < b.size
        · have hbc : (odinStringCompareAux b c i).toInt = 1 := by
            rw [hcmp_le b c (by intro h'; exact hc h'.2)]
            have h1 : ¬ (b.size < c.size) := by omega
            have h2 : b.size > c.size := by omega
            simp [h1, h2]
          refine ⟨fun _ h2 => by omega, fun _ h2 => by omega, fun _ h2 => by omega⟩
        · have hab := hcmp_le a b (by intro h'; exact ha h'.1)
          have hbc := hcmp_le b c (by intro h'; exact hb h'.1)
          have hac := hcmp_le a c (by intro h'; exact ha h'.1)
          rw [hab, hbc, hac]
          by_cases h1 : a.size < b.size <;> by_cases h2 : b.size < c.size
          · have h3 : a.size < c.size := by omega
            simp [h1, h2, h3]
          · by_cases h2' : b.size > c.size
            · simp [h1, h2, h2']
            · have h3 : a.size < c.size := by omega
              simp [h1, h2, h2', h3]
          · by_cases h1' : a.size > b.size
            · simp [h1, h1', h2]
            · have h3 : a.size < c.size := by omega
              simp [h1, h1', h2, h3]
          · by_cases h1' : a.size > b.size
            · simp [h1, h1', h2]
            · by_cases h2' : b.size > c.size
              · simp [h1, h1', h2, h2']
              · have h3 : ¬ (a.size < c.size) := by omega
                have h3' : ¬ (a.size > c.size) := by omega
                simp [h1, h1', h2, h2', h3, h3']
  | succ k ih =>
    have ha : i < a.size := by omega
    have hb : i < b.size := by omega
    have hc : i < c.size := by omega
    have hab_b : i < a.size ∧ i < b.size := ⟨ha, hb⟩
    have hbc_b : i < b.size ∧ i < c.size := ⟨hb, hc⟩
    have hac_b : i < a.size ∧ i < c.size := ⟨ha, hc⟩
    rw [odinStringCompareAux.eq_def a b i, odinStringCompareAux.eq_def b c i, odinStringCompareAux.eq_def a c i]
    simp only [dif_pos hab_b, dif_pos hbc_b, dif_pos hac_b]
    have hu : ∀ x y : UInt8, x < y ↔ x.toNat < y.toNat := fun _ _ => UInt8.lt_iff_toNat_lt
    by_cases h1 : a[i]'ha < b[i]'hb
    · by_cases h2 : b[i]'hb < c[i]'hc
      · have h3 : a[i]'ha < c[i]'hc := (hu _ _).mpr (Nat.lt_trans ((hu _ _).mp h1) ((hu _ _).mp h2))
        simp only [h1, h2, h3, ↓reduceIte, hm]; exact ⟨fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
      · by_cases h2' : b[i]'hb > c[i]'hc
        · simp only [h1, h2, h2', ↓reduceIte, hp]; exact ⟨fun _ h' => by omega, fun _ h' => by omega, fun _ h' => by omega⟩
        · have hbe : (b[i]'hb).toNat = (c[i]'hc).toNat := by
            have hn1 : ¬ (b[i]'hb).toNat < (c[i]'hc).toNat := fun h => h2 ((hu _ _).mpr h)
            have hn2 : ¬ (c[i]'hc).toNat < (b[i]'hb).toNat := fun h => h2' ((hu _ _).mpr h)
            omega
          have h3 : a[i]'ha < c[i]'hc := (hu _ _).mpr (by rw [← hbe]; exact (hu _ _).mp h1)
          simp only [h1, h2, h2', h3, ↓reduceIte, hm]; exact ⟨fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
    · by_cases h1' : a[i]'ha > b[i]'hb
      · simp only [h1, h1', ↓reduceIte, hp]; exact ⟨fun h' _ => by omega, fun h' _ => by omega, fun h' _ => by omega⟩
      · have hae : (a[i]'ha).toNat = (b[i]'hb).toNat := by
          have hn1 : ¬ (a[i]'ha).toNat < (b[i]'hb).toNat := fun h => h1 ((hu _ _).mpr h)
          have hn2 : ¬ (b[i]'hb).toNat < (a[i]'ha).toNat := fun h => h1' ((hu _ _).mpr h)
          omega
        by_cases h2 : b[i]'hb < c[i]'hc
        · have h3 : a[i]'ha < c[i]'hc := (hu _ _).mpr (by rw [hae]; exact (hu _ _).mp h2)
          simp only [h1, h1', h2, h3, ↓reduceIte, hm]; exact ⟨fun _ _ => by omega, fun _ _ => by omega, fun _ _ => by omega⟩
        · by_cases h2' : b[i]'hb > c[i]'hc
          · simp only [h1, h1', h2, h2', ↓reduceIte, hp]; exact ⟨fun _ h' => by omega, fun _ h' => by omega, fun _ h' => by omega⟩
          · have hbe : (b[i]'hb).toNat = (c[i]'hc).toNat := by
              have hn1 : ¬ (b[i]'hb).toNat < (c[i]'hc).toNat := fun h => h2 ((hu _ _).mpr h)
              have hn2 : ¬ (c[i]'hc).toNat < (b[i]'hb).toNat := fun h => h2' ((hu _ _).mpr h)
              omega
            have h3 : ¬ (a[i]'ha < c[i]'hc) := fun h => by have := (hu _ _).mp h; omega
            have h3' : ¬ (a[i]'ha > c[i]'hc) := fun h => by have := (hu _ _).mp h; omega
            have hk' : min a.size (min b.size c.size) - (i + 1) = k := by omega
            have hih := ih (i + 1) hk'
            simp only [h1, h1', h2, h2', h3, h3', ↓reduceIte]
            exact hih

/-! ## 3. `order_cmp` & `cell_order_less` Strict Weak Ordering on all non-FLOAT cells -/

private theorem orderCmpSpec_nonfloat_same_kind_laws (x y z : Cell)
    (hx : x.kind ≠ .FLOAT) (hy : y.kind = x.kind) (hz : z.kind = x.kind) :
    orderCmpSpec x x = (0 : I64) ∧
    (orderCmpSpec x y).toInt = -(orderCmpSpec y x).toInt ∧
    ((orderCmpSpec x y).toInt ≤ 0 → (orderCmpSpec y z).toInt ≤ 0 → (orderCmpSpec x z).toInt ≤ 0) ∧
    ((orderCmpSpec x y).toInt < 0 → (orderCmpSpec y z).toInt ≤ 0 → (orderCmpSpec x z).toInt < 0) ∧
    ((orderCmpSpec x y).toInt ≤ 0 → (orderCmpSpec y z).toInt < 0 → (orderCmpSpec x z).toInt < 0) := by
  cases hxk : x.kind
  · -- NULL
    rw [hxk] at hy hz
    unfold orderCmpSpec
    simp [hxk, hy, hz]
  · -- INT
    rw [hxk] at hy hz
    have hm : ((-1 : I64)).toInt = -1 := rfl
    have hp : ((1 : I64)).toInt = 1 := rfl
    have hz0 : ((0 : I64)).toInt = 0 := rfl
    have hint : ∀ a b : Cell, a.kind = .INT → b.kind = .INT →
        (orderCmpSpec a b).toInt = if a.i.toInt < b.i.toInt then -1 else if a.i.toInt > b.i.toInt then 1 else 0 := by
      intro a b ha hb
      unfold orderCmpSpec
      simp only [ha, hb, reduceCtorEq, beq_self_eq_true, Bool.false_or, Bool.and_self, ↓reduceIte]
      by_cases h1 : a.i < b.i
      · have h1' : a.i.toInt < b.i.toInt := Int64.lt_iff_toInt_lt.mp h1
        simp [h1, h1', hm]
      · have h1' : ¬ (a.i.toInt < b.i.toInt) := fun h => h1 (Int64.lt_iff_toInt_lt.mpr h)
        by_cases h2 : a.i > b.i
        · have h2' : a.i.toInt > b.i.toInt := Int64.lt_iff_toInt_lt.mp h2
          simp [h1, h1', h2, h2', hp]
        · have h2' : ¬ (a.i.toInt > b.i.toInt) := fun h => h2 (Int64.lt_iff_toInt_lt.mpr h)
          simp [h1, h1', h2, h2', hz0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Int64.toInt_inj.mp (by rw [hint x x hxk hxk]; simp [hz0])
    · rw [hint x y hxk hy, hint y x hy hxk]
      by_cases h1 : x.i.toInt < y.i.toInt
      · have h2 : ¬ (y.i.toInt < x.i.toInt) := by omega
        have h3 : y.i.toInt > x.i.toInt := by omega
        simp [h1, h2, h3]
      · by_cases h2 : x.i.toInt > y.i.toInt
        · have h3 : y.i.toInt < x.i.toInt := by omega
          simp [h1, h2, h3]
        · have h3 : ¬ (y.i.toInt < x.i.toInt) := by omega
          have h4 : ¬ (y.i.toInt > x.i.toInt) := by omega
          simp [h1, h2, h3, h4]
    · rw [hint x y hxk hy, hint y z hy hz, hint x z hxk hz]
      intro hxy hyz
      have hle1 : x.i.toInt ≤ y.i.toInt := by
        by_cases h1 : x.i.toInt < y.i.toInt
        · omega
        · by_cases h2 : x.i.toInt > y.i.toInt
          · simp [h1, h2] at hxy
          · omega
      have hle2 : y.i.toInt ≤ z.i.toInt := by
        by_cases h1 : y.i.toInt < z.i.toInt
        · omega
        · by_cases h2 : y.i.toInt > z.i.toInt
          · simp [h1, h2] at hyz
          · omega
      by_cases h3 : x.i.toInt < z.i.toInt
      · simp [h3]
      · have h3' : ¬ (x.i.toInt > z.i.toInt) := by omega
        simp [h3, h3']
    · rw [hint x y hxk hy, hint y z hy hz, hint x z hxk hz]
      intro hxy hyz
      have hlt1 : x.i.toInt < y.i.toInt := by
        by_cases h1 : x.i.toInt < y.i.toInt
        · exact h1
        · by_cases h2 : x.i.toInt > y.i.toInt <;> simp [h1, h2] at hxy
      have hle2 : y.i.toInt ≤ z.i.toInt := by
        by_cases h1 : y.i.toInt < z.i.toInt
        · omega
        · by_cases h2 : y.i.toInt > z.i.toInt
          · simp [h1, h2] at hyz
          · omega
      have h3 : x.i.toInt < z.i.toInt := by omega
      simp [h3]
    · rw [hint x y hxk hy, hint y z hy hz, hint x z hxk hz]
      intro hxy hyz
      have hle1 : x.i.toInt ≤ y.i.toInt := by
        by_cases h1 : x.i.toInt < y.i.toInt
        · omega
        · by_cases h2 : x.i.toInt > y.i.toInt
          · simp [h1, h2] at hxy
          · omega
      have hlt2 : y.i.toInt < z.i.toInt := by
        by_cases h1 : y.i.toInt < z.i.toInt
        · exact h1
        · by_cases h2 : y.i.toInt > z.i.toInt <;> simp [h1, h2] at hyz
      have h3 : x.i.toInt < z.i.toInt := by omega
      simp [h3]
  · exact absurd hxk hx
  · -- BOOL
    rw [hxk] at hy hz
    have hbool : ∀ a b : Cell, a.kind = .BOOL → b.kind = .BOOL →
        orderCmpSpec a b = boolToI64 a.b - boolToI64 b.b := by
      intro a b ha hb
      unfold orderCmpSpec
      simp [ha, hb]
    rw [hbool x x hxk hxk, hbool x y hxk hy, hbool y x hy hxk, hbool y z hy hz, hbool x z hxk hz]
    cases x.b <;> cases y.b <;> cases z.b <;> decide
  · -- STRING
    rw [hxk] at hy hz
    have hstr : ∀ a b : Cell, a.kind = .STRING → b.kind = .STRING →
        orderCmpSpec a b = odinStringCompare a.s b.s := by
      intro a b ha hb
      unfold orderCmpSpec
      simp [ha, hb]
    rw [hstr x x hxk hxk, hstr x y hxk hy, hstr y x hy hxk, hstr y z hy hz, hstr x z hxk hz]
    have htr := odinStringCompareAux_trans x.s y.s z.s 0
    exact ⟨odinStringCompareAux_refl x.s 0, odinStringCompareAux_antisymm x.s y.s 0,
      htr.1, htr.2.1, htr.2.2⟩

private theorem orderCmpSpec_nonfloat_diff_kind (x y : Cell)
    (hx : x.kind ≠ .FLOAT) (hy : y.kind ≠ .FLOAT) (hne : x.kind ≠ y.kind) :
    ((orderCmpSpec x y).toInt < 0 ↔ (kindOrd x.kind).toInt < (kindOrd y.kind).toInt) ∧
    ((orderCmpSpec x y).toInt > 0 ↔ (kindOrd x.kind).toInt > (kindOrd y.kind).toInt) ∧
    (orderCmpSpec x y).toInt = -(orderCmpSpec y x).toInt := by
  cases hxk : x.kind <;> cases hyk : y.kind
  all_goals first
    | exact absurd (hxk.trans hyk.symm) hne
    | exact absurd hxk hx
    | exact absurd hyk hy
    | (unfold orderCmpSpec kindOrd; simp [hxk, hyk])

theorem order_cmp_nonfloat_total_preorder (x y z : Cell)
    (hx : x.kind ≠ .FLOAT) (hy : y.kind ≠ .FLOAT) (hz : z.kind ≠ .FLOAT) :
    order_cmp x x = .ok (0 : I64) ∧
    (orderCmpSpec x y).toInt = -(orderCmpSpec y x).toInt ∧
    ((orderCmpSpec x y).toInt ≤ 0 → (orderCmpSpec y z).toInt ≤ 0 → (orderCmpSpec x z).toInt ≤ 0) ∧
    ((orderCmpSpec x y).toInt < 0 → (orderCmpSpec y z).toInt ≤ 0 → (orderCmpSpec x z).toInt < 0) ∧
    ((orderCmpSpec x y).toInt ≤ 0 → (orderCmpSpec y z).toInt < 0 → (orderCmpSpec x z).toInt < 0) := by
  have hRefl : order_cmp x x = .ok (0 : I64) := by
    rw [(order_cmp_and_cell_order_less_exact x x false false).1]
    exact congrArg Result.ok (orderCmpSpec_nonfloat_same_kind_laws x x x hx rfl rfl).1
  have hAnti : (orderCmpSpec x y).toInt = -(orderCmpSpec y x).toInt := by
    by_cases hxy : y.kind = x.kind
    · exact (orderCmpSpec_nonfloat_same_kind_laws x y x hx hxy rfl).2.1
    · exact (orderCmpSpec_nonfloat_diff_kind x y hx hy (Ne.symm hxy)).2.2
  have hSign : ∀ a b : Cell, a.kind ≠ .FLOAT → b.kind ≠ .FLOAT →
      ((orderCmpSpec a b).toInt ≤ 0 ↔
        (kindOrd a.kind).toInt < (kindOrd b.kind).toInt ∨
        (a.kind = b.kind ∧ (orderCmpSpec a b).toInt ≤ 0)) ∧
      ((orderCmpSpec a b).toInt < 0 ↔
        (kindOrd a.kind).toInt < (kindOrd b.kind).toInt ∨
        (a.kind = b.kind ∧ (orderCmpSpec a b).toInt < 0)) := by
    intro a b ha hb
    by_cases hab : a.kind = b.kind
    · rw [hab]; simp
    · have hd := orderCmpSpec_nonfloat_diff_kind a b ha hb hab
      have hne_ord : (kindOrd a.kind).toInt ≠ (kindOrd b.kind).toInt := by
        cases h1 : a.kind <;> cases h2 : b.kind <;> simp_all [kindOrd]
      constructor <;> simp only [hab, false_and, or_false]
      · constructor
        · intro hle
          exact Classical.byContradiction fun hnot => by
            have hgt : (kindOrd a.kind).toInt > (kindOrd b.kind).toInt := by omega
            have := hd.2.1.mpr hgt; omega
        · intro hlt
          have := hd.1.mpr hlt; omega
      · exact hd.1
  have hxyS := hSign x y hx hy
  have hyzS := hSign y z hy hz
  have hxzS := hSign x z hx hz
  refine ⟨hRefl, hAnti, ?_, ?_, ?_⟩
  · intro h1 h2
    rcases hxyS.1.mp h1 with hlt1 | ⟨heq1, hle1⟩ <;> rcases hyzS.1.mp h2 with hlt2 | ⟨heq2, hle2⟩
    · exact hxzS.1.mpr (Or.inl (by omega))
    · rw [heq2] at hlt1; exact hxzS.1.mpr (Or.inl hlt1)
    · rw [← heq1] at hlt2; exact hxzS.1.mpr (Or.inl hlt2)
    · exact hxzS.1.mpr (Or.inr ⟨heq1.trans heq2,
        (orderCmpSpec_nonfloat_same_kind_laws x y z hx heq1.symm (heq1.trans heq2).symm).2.2.1 hle1 hle2⟩)
  · intro h1 h2
    rcases hxyS.2.mp h1 with hlt1 | ⟨heq1, hlt1⟩ <;> rcases hyzS.1.mp h2 with hlt2 | ⟨heq2, hle2⟩
    · exact hxzS.2.mpr (Or.inl (by omega))
    · rw [heq2] at hlt1; exact hxzS.2.mpr (Or.inl hlt1)
    · rw [← heq1] at hlt2; exact hxzS.2.mpr (Or.inl hlt2)
    · exact hxzS.2.mpr (Or.inr ⟨heq1.trans heq2,
        (orderCmpSpec_nonfloat_same_kind_laws x y z hx heq1.symm (heq1.trans heq2).symm).2.2.2.1 hlt1 hle2⟩)
  · intro h1 h2
    rcases hxyS.1.mp h1 with hlt1 | ⟨heq1, hle1⟩ <;> rcases hyzS.2.mp h2 with hlt2 | ⟨heq2, hlt2⟩
    · exact hxzS.2.mpr (Or.inl (by omega))
    · rw [heq2] at hlt1; exact hxzS.2.mpr (Or.inl hlt1)
    · rw [← heq1] at hlt2; exact hxzS.2.mpr (Or.inl hlt2)
    · exact hxzS.2.mpr (Or.inr ⟨heq1.trans heq2,
        (orderCmpSpec_nonfloat_same_kind_laws x y z hx heq1.symm (heq1.trans heq2).symm).2.2.2.2 hle1 hlt2⟩)

private theorem cellOrderLess_lt_iff (x y : Cell) (desc nf : Bool) :
    (cellOrderLessSpec x y desc nf).1 = true ↔
      (x.kind = .NULL ∧ y.kind ≠ .NULL ∧ nf = true) ∨
      (x.kind ≠ .NULL ∧ y.kind = .NULL ∧ nf = false) ∨
      (x.kind ≠ .NULL ∧ y.kind ≠ .NULL ∧
        if desc then (orderCmpSpec x y).toInt > 0 else (orderCmpSpec x y).toInt < 0) := by
  unfold cellOrderLessSpec
  by_cases hx : x.kind = .NULL <;> by_cases hy : y.kind = .NULL
  · simp [hx, hy]
  · have hny : (y.kind == .NULL) = false := beq_false_of_ne hy
    have hxy : (Kind.NULL == y.kind) = false := beq_false_of_ne (Ne.symm hy)
    simp [hx, hy, hny, hxy]
  · have hnx : (x.kind == .NULL) = false := beq_false_of_ne hx
    simp [hx, hy, hnx]
  · have hnx : (x.kind == .NULL) = false := beq_false_of_ne hx
    have hny : (y.kind == .NULL) = false := beq_false_of_ne hy
    simp only [hnx, hny, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hx, hy,
      false_and, not_false_eq_true, true_and, false_or]
    have h0 : (0 : I64).toInt = 0 := rfl
    by_cases hcz : orderCmpSpec x y = (0 : I64)
    · have hcz' : (orderCmpSpec x y).toInt = 0 := by rw [hcz]; rfl
      cases desc <;> simp [hcz, hcz']
    · have hcb : (orderCmpSpec x y != (0 : I64)) = true := by simp [bne, beq_false_of_ne hcz]
      simp only [hcb, ↓reduceIte]
      cases desc
      · simp [hx, hy, Int64.lt_iff_toInt_lt, h0]
      · simp [hx, hy, int64_gt_iff, h0]

theorem cell_order_less_nonfloat_strict_weak_order (x y z : Cell)
    (hx : x.kind ≠ .FLOAT) (hy : y.kind ≠ .FLOAT) (hz : z.kind ≠ .FLOAT)
    (desc nf : OdinBool) :
    let lt := fun a b => (cellOrderLessSpec a b desc nf).1 = true
    let equiv := fun a b => ¬ lt a b ∧ ¬ lt b a
    cell_order_less x x desc nf = .ok (false, false) ∧
    (¬ lt x x) ∧
    (lt x y → ¬ lt y x) ∧
    (lt x y → lt y z → lt x z) ∧
    (equiv x y → equiv y z → equiv x z) := by
  have hTP := order_cmp_nonfloat_total_preorder x y z hx hy hz
  have hTP_zy := order_cmp_nonfloat_total_preorder z y x hz hy hx
  have hTP_zx := order_cmp_nonfloat_total_preorder z x y hz hx hy
  have hRefl : cell_order_less x x desc nf = .ok (false, false) := by
    rw [(order_cmp_and_cell_order_less_exact x x desc nf).2.1]
    unfold cellOrderLessSpec
    by_cases hxn : x.kind = .NULL
    · simp [hxn]
    · have hnx : (x.kind == .NULL) = false := beq_false_of_ne hxn
      have hc0 : orderCmpSpec x x = (0 : I64) :=
        (orderCmpSpec_nonfloat_same_kind_laws x x x hx rfl rfl).1
      simp [hnx, hc0]
  have hIrr : (cellOrderLessSpec x x desc nf).1 ≠ true := by
    have h := (order_cmp_and_cell_order_less_exact x x desc nf).2.1
    rw [hRefl] at h
    have hff := Result.ok.inj h
    rw [← hff]; decide
  have hAsymm : (cellOrderLessSpec x y desc nf).1 = true → ¬ (cellOrderLessSpec y x desc nf).1 = true := by
    rw [cellOrderLess_lt_iff, cellOrderLess_lt_iff]
    intro h1 h2
    have hAnti := hTP.2.1
    rcases h1 with ⟨hx0, hy0, hnf1⟩ | ⟨hx0, hy0, hnf1⟩ | ⟨hx0, hy0, hord1⟩
    · rcases h2 with ⟨hy1, _, _⟩ | ⟨_, hx1, hnf2⟩ | ⟨_, hx1, _⟩
      · exact hy0 hy1
      · rw [hnf1] at hnf2; exact Bool.noConfusion hnf2
      · exact hx1 hx0
    · rcases h2 with ⟨_, hx1, hnf2⟩ | ⟨_, hx1, _⟩ | ⟨hy1, _, _⟩
      · rw [hnf1] at hnf2; exact Bool.noConfusion hnf2
      · exact hx0 hx1
      · exact hy1 hy0
    · rcases h2 with ⟨hy1, _, _⟩ | ⟨_, hx1, _⟩ | ⟨_, _, hord2⟩
      · exact hy0 hy1
      · exact hx0 hx1
      · cases desc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hord1 hord2 <;> omega
  have hTrans : (cellOrderLessSpec x y desc nf).1 = true → (cellOrderLessSpec y z desc nf).1 = true →
      (cellOrderLessSpec x z desc nf).1 = true := by
    rw [cellOrderLess_lt_iff, cellOrderLess_lt_iff, cellOrderLess_lt_iff]
    intro h1 h2
    rcases h1 with ⟨hx0, hy0, hnf1⟩ | ⟨hx0, hy0, hnf1⟩ | ⟨hx0, hy0, hord1⟩
    · rcases h2 with ⟨hy1, _, _⟩ | ⟨_, hz1, hnf2⟩ | ⟨_, hz1, _⟩
      · exact absurd hy1 hy0
      · rw [hnf1] at hnf2; exact Bool.noConfusion hnf2
      · exact Or.inl ⟨hx0, hz1, hnf1⟩
    · rcases h2 with ⟨_, _, hnf2⟩ | ⟨hy1, _, _⟩ | ⟨hy1, _, _⟩
      · rw [hnf1] at hnf2; exact Bool.noConfusion hnf2
      · exact absurd hy0 hy1
      · exact absurd hy0 hy1
    · rcases h2 with ⟨hy1, _, _⟩ | ⟨_, hz1, hnf2⟩ | ⟨_, hz1, hord2⟩
      · exact absurd hy1 hy0
      · exact Or.inr (Or.inl ⟨hx0, hz1, hnf2⟩)
      · refine Or.inr (Or.inr ⟨hx0, hz1, ?_⟩)
        cases desc
        · simp only [Bool.false_eq_true, ↓reduceIte] at hord1 hord2 ⊢
          exact hTP.2.2.2.1 hord1 (by omega)
        · simp only [↓reduceIte] at hord1 hord2 ⊢
          have hzy : (orderCmpSpec z y).toInt < 0 := by have := hTP_zy.2.1; omega
          have hyx : (orderCmpSpec y x).toInt < 0 := by have := hTP.2.1; omega
          have hzx := hTP_zy.2.2.2.1 hzy (by omega)
          have hAntiXZ := hTP_zx.2.1
          omega
  have hEquiv : ∀ a b : Cell, a.kind ≠ .FLOAT → b.kind ≠ .FLOAT →
      (¬ (cellOrderLessSpec a b desc nf).1 = true ∧ ¬ (cellOrderLessSpec b a desc nf).1 = true) →
      (a.kind = .NULL ∧ b.kind = .NULL) ∨ (a.kind ≠ .NULL ∧ b.kind ≠ .NULL ∧ (orderCmpSpec a b).toInt = 0) := by
    intro a b ha hb ⟨h1, h2⟩
    rw [cellOrderLess_lt_iff] at h1 h2
    have hAnti := (order_cmp_nonfloat_total_preorder a b a ha hb ha).2.1
    by_cases han : a.kind = .NULL <;> by_cases hbn : b.kind = .NULL
    · exact Or.inl ⟨han, hbn⟩
    · cases nf
      · exact absurd (Or.inr (Or.inl ⟨hbn, han, rfl⟩)) h2
      · exact absurd (Or.inl ⟨han, hbn, rfl⟩) h1
    · cases nf
      · exact absurd (Or.inr (Or.inl ⟨han, hbn, rfl⟩)) h1
      · exact absurd (Or.inl ⟨hbn, han, rfl⟩) h2
    · refine Or.inr ⟨han, hbn, ?_⟩
      cases desc
      · have hn1 : ¬ (orderCmpSpec a b).toInt < 0 := fun h => h1 (Or.inr (Or.inr ⟨han, hbn, by simpa using h⟩))
        have hn2 : ¬ (orderCmpSpec b a).toInt < 0 := fun h => h2 (Or.inr (Or.inr ⟨hbn, han, by simpa using h⟩))
        omega
      · have hn1 : ¬ (orderCmpSpec a b).toInt > 0 := fun h => h1 (Or.inr (Or.inr ⟨han, hbn, by simpa using h⟩))
        have hn2 : ¬ (orderCmpSpec b a).toInt > 0 := fun h => h2 (Or.inr (Or.inr ⟨hbn, han, by simpa using h⟩))
        omega
  have hTransIncomp :
      (¬ (cellOrderLessSpec x y desc nf).1 = true ∧ ¬ (cellOrderLessSpec y x desc nf).1 = true) →
      (¬ (cellOrderLessSpec y z desc nf).1 = true ∧ ¬ (cellOrderLessSpec z y desc nf).1 = true) →
      (¬ (cellOrderLessSpec x z desc nf).1 = true ∧ ¬ (cellOrderLessSpec z x desc nf).1 = true) := by
    intro he1 he2
    rcases hEquiv x y hx hy he1 with ⟨hx0, hy0⟩ | ⟨hx0, hy0, hxy0⟩ <;>
    rcases hEquiv y z hy hz he2 with ⟨hy1, hz1⟩ | ⟨hy1, hz1, hyz0⟩
    · rw [cellOrderLess_lt_iff, cellOrderLess_lt_iff]; simp [hx0, hz1]
    · exact absurd hy0 hy1
    · exact absurd hy1 hy0
    · have hle1 : (orderCmpSpec x z).toInt ≤ 0 := hTP.2.2.1 (by omega) (by omega)
      have hyx0 : (orderCmpSpec y x).toInt = 0 := by have := hTP.2.1; omega
      have hzy0 : (orderCmpSpec z y).toInt = 0 := by have := hTP_zy.2.1; omega
      have hle2 : (orderCmpSpec z x).toInt ≤ 0 := hTP_zy.2.2.1 (by omega) (by omega)
      have hAntiXZ := hTP_zx.2.1
      have hxz0 : (orderCmpSpec x z).toInt = 0 := by omega
      have hzx0 : (orderCmpSpec z x).toInt = 0 := by omega
      rw [cellOrderLess_lt_iff, cellOrderLess_lt_iff]
      cases desc <;> simp [hx0, hz1, hxz0, hzx0]
  exact ⟨hRefl, hIrr, hAsymm, hTrans, hTransIncomp⟩

/-! ## 4. CRITICAL REAL BUGS: `NaN` & `> 2^53` INT/FLOAT strict-weak-order violations -/

theorem cell_order_less_float_swo_violations
    (nanVal bf : OdinFloat64) (a c : I64) (desc nf : OdinBool)
    (hnan1_lt : ¬ (i64ToF64 (1 : I64) < nanVal)) (hnan1_gt : ¬ (i64ToF64 (1 : I64) > nanVal))
    (hnan2_lt : ¬ (nanVal < i64ToF64 (2 : I64))) (hnan2_gt : ¬ (nanVal > i64ToF64 (2 : I64)))
    (hac : a < c)
    (hab_lt : ¬ (i64ToF64 a < bf)) (hab_gt : ¬ (i64ToF64 a > bf))
    (hbc_lt : ¬ (bf < i64ToF64 c)) (hbc_gt : ¬ (bf > i64ToF64 c)) :
    -- Bug 1 (NaN breaks SWO): 1 ~ NaN, NaN ~ 2, yet 1 < 2
    order_cmp (intCell 1) (floatCell nanVal) = .ok 0 ∧
    order_cmp (floatCell nanVal) (intCell 2) = .ok 0 ∧
    order_cmp (intCell 1) (intCell 2) = .ok (-1) ∧
    cell_order_less (intCell 1) (floatCell nanVal) desc nf = .ok (false, false) ∧
    cell_order_less (floatCell nanVal) (intCell 2) desc nf = .ok (false, false) ∧
    cell_order_less (intCell 1) (intCell 2) desc nf = .ok (!desc, true) ∧
    -- Bug 2 (>2^53 INT/FLOAT rounding breaks SWO on finite numbers): a ~ bf, bf ~ c, yet a < c
    order_cmp (intCell a) (floatCell bf) = .ok 0 ∧
    order_cmp (floatCell bf) (intCell c) = .ok 0 ∧
    order_cmp (intCell a) (intCell c) = .ok (-1) ∧
    cell_order_less (intCell a) (floatCell bf) desc nf = .ok (false, false) ∧
    cell_order_less (floatCell bf) (intCell c) desc nf = .ok (false, false) ∧
    cell_order_less (intCell a) (intCell c) desc nf = .ok (!desc, true) := by
  have h1 : order_cmp (intCell 1) (floatCell nanVal) = .ok 0 := by
    rw [(order_cmp_and_cell_order_less_exact _ _ desc nf).1]
    simp [orderCmpSpec, intCell, floatCell, hnan1_lt, hnan1_gt]
  have h2 : order_cmp (floatCell nanVal) (intCell 2) = .ok 0 := by
    rw [(order_cmp_and_cell_order_less_exact _ _ desc nf).1]
    simp [orderCmpSpec, intCell, floatCell, hnan2_lt, hnan2_gt]
  have h3 : order_cmp (intCell 1) (intCell 2) = .ok (-1) := by
    rw [(order_cmp_and_cell_order_less_exact _ _ desc nf).1]
    decide
  have h4 : cell_order_less (intCell 1) (floatCell nanVal) desc nf = .ok (false, false) := by
    rw [(order_cmp_and_cell_order_less_exact _ _ desc nf).2.1]
    simp [cellOrderLessSpec, orderCmpSpec, intCell, floatCell, hnan1_lt, hnan1_gt]
  have h5 : cell_order_less (floatCell nanVal) (intCell 2) desc nf = .ok (false, false) := by
    rw [(order_cmp_and_cell_order_less_exact _ _ desc nf).2.1]
    simp [cellOrderLessSpec, orderCmpSpec, intCell, floatCell, hnan2_lt, hnan2_gt]
  have h6 : cell_order_less (intCell 1) (intCell 2) desc nf = .ok (!desc, true) := by
    rw [(order_cmp_and_cell_order_less_exact _ _ desc nf).2.1]
    have hoc : orderCmpSpec (intCell 1) (intCell 2) = -1 := by decide
    have hne : ((-1 : I64) != (0 : I64)) = true := by decide
    have hlt0 : ((-1 : I64) < (0 : I64)) := by decide
    have hgt0 : ¬ ((-1 : I64) > (0 : I64)) := by decide
    unfold cellOrderLessSpec
    rw [hoc]
    cases desc <;> simp [intCell, hne, hlt0, hgt0]
  have h7 : order_cmp (intCell a) (floatCell bf) = .ok 0 := by
    rw [(order_cmp_and_cell_order_less_exact _ _ desc nf).1]
    simp [orderCmpSpec, intCell, floatCell, hab_lt, hab_gt]
  have h8 : order_cmp (floatCell bf) (intCell c) = .ok 0 := by
    rw [(order_cmp_and_cell_order_less_exact _ _ desc nf).1]
    simp [orderCmpSpec, intCell, floatCell, hbc_lt, hbc_gt]
  have h9 : order_cmp (intCell a) (intCell c) = .ok (-1) := by
    rw [(order_cmp_and_cell_order_less_exact _ _ desc nf).1]
    simp [orderCmpSpec, intCell, hac]
  have h10 : cell_order_less (intCell a) (floatCell bf) desc nf = .ok (false, false) := by
    rw [(order_cmp_and_cell_order_less_exact _ _ desc nf).2.1]
    simp [cellOrderLessSpec, orderCmpSpec, intCell, floatCell, hab_lt, hab_gt]
  have h11 : cell_order_less (floatCell bf) (intCell c) desc nf = .ok (false, false) := by
    rw [(order_cmp_and_cell_order_less_exact _ _ desc nf).2.1]
    simp [cellOrderLessSpec, orderCmpSpec, intCell, floatCell, hbc_lt, hbc_gt]
  have h12 : cell_order_less (intCell a) (intCell c) desc nf = .ok (!desc, true) := by
    rw [(order_cmp_and_cell_order_less_exact _ _ desc nf).2.1]
    have hne : ((-1 : I64) != (0 : I64)) = true := by decide
    have hlt0 : ((-1 : I64) < (0 : I64)) := by decide
    have hgt0 : ¬ ((-1 : I64) > (0 : I64)) := by decide
    have hoc : orderCmpSpec (intCell a) (intCell c) = -1 := by
      simp [orderCmpSpec, intCell, hac]
    unfold cellOrderLessSpec
    rw [hoc]
    cases desc <;> simp [intCell, hne, hlt0, hgt0]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-! ## 5. `strings_has_suffix` exact verification (`#no_bounds_check` verified) -/

theorem strings_has_suffix_exact (s suffix : OdinString)
    (hs : (s.size : Int) ≤ i64MaxInt) (hsuf : (suffix.size : Int) ≤ i64MaxInt) :
    strings_has_suffix s suffix = .ok (hasSuffixSpec s suffix) := by
  unfold strings_has_suffix hasSuffixSpec
  dsimp only
  rw [sliceLen_ok s hs, result_bind_ok, sliceLen_ok suffix hsuf, result_bind_ok]
  have hge_iff : (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int)) ↔ s.size ≥ suffix.size := by
    rw [int64_ge_iff, int64_toInt_ofInt_nat hs, int64_toInt_ofInt_nat hsuf]
    omega
  by_cases hle : s.size ≥ suffix.size
  · have hge : Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int) := hge_iff.mpr hle
    simp only [hge, hle, ↓reduceIte, result_bind_ok]
    have hsub := sliceSub_ok_toInt s (Int64.ofInt (s.size : Int) - Int64.ofInt (suffix.size : Int))
      (Int64.ofInt (s.size : Int)) (s.size - suffix.size) s.size
      (int64_sub_nat hle hs) (int64_toInt_ofInt_nat hs) (by omega) (Nat.le_refl _)
    rw [hsub, result_bind_ok, result_pure_eq]
  · have hnge : ¬ (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suffix.size : Int)) := fun h => hle (hge_iff.mp h)
    simp only [hnge, hle, ↓reduceIte, result_pure_eq]

/-! ## 6. `last_segment` exactness, dot-free invariant, & idempotence -/

private theorem matchAt_dot (s : OdinString) (pos : Nat) :
    odinStringMatchAt s #[(46 : U8)] pos 1 =
      if h : pos < s.size then s[pos]'h == (46 : U8) else false := by
  unfold odinStringMatchAt
  by_cases h : pos < s.size
  · have h1 : pos + 0 < s.size := by omega
    have h2 : (0 : Nat) < (#[(46 : U8)] : OdinString).size := by decide
    simp only [h, h1, h2, ↓reduceDIte]
    have hg0 : (#[(46 : U8)] : OdinString)[0]'h2 = (46 : U8) := rfl
    have hg1 : s[pos + 0]'h1 = s[pos]'h := by simp
    simp only [hg0, hg1]
    cases s[pos]'h == (46 : U8) <;> rfl
  · have h1 : ¬ (pos + 0 < s.size) := by omega
    simp [h, h1]

private theorem lastIndexAux_dot_eq (s : OdinString) :
    ∀ k, k ≤ s.size →
      odinStringLastIndexAux s #[(46 : U8)] k =
        match lastDotIndexAux s k with
        | some idx => Int64.ofNat idx
        | none => (-1 : I64) := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
    intro hle
    have hlt : m < s.size := by omega
    unfold odinStringLastIndexAux lastDotIndexAux
    have hsz1 : (#[(46 : U8)] : OdinString).size = 1 := rfl
    rw [hsz1, matchAt_dot]
    simp only [hlt, ↓reduceDIte]
    by_cases hm : s[m]'hlt == (46 : U8)
    · simp [hm]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      exact ih (by omega)

private theorem lastDotIndexAux_some_bounds (s : OdinString) :
    ∀ k idx (hle : k ≤ s.size), lastDotIndexAux s k = some idx →
      idx < k ∧ idx < s.size ∧
      ∀ j, idx < j → ∀ (hj : j < k), (s[j]'(Nat.lt_of_lt_of_le hj hle)) ≠ (46 : U8) := by
  intro k
  induction k with
  | zero => intro _ _ h; simp [lastDotIndexAux] at h
  | succ m ih =>
    intro idx hle hs
    have hlt : m < s.size := by omega
    unfold lastDotIndexAux at hs
    simp only [hlt, ↓reduceDIte] at hs
    by_cases hm : s[m]'hlt == (46 : U8)
    · simp only [hm, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      refine ⟨by omega, hlt, fun j hj1 hj2 => by omega⟩
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨h1, h2, h4⟩ := ih idx (by omega) hs
      refine ⟨by omega, h2, fun j hj1 hj2 => ?_⟩
      by_cases hjm : j = m
      · subst hjm; exact fun heq => hm (beq_iff_eq.mpr heq)
      · exact h4 j hj1 (by omega)

private theorem lastDotIndexAux_none_nodot (s : OdinString) :
    ∀ k (hle : k ≤ s.size), lastDotIndexAux s k = none →
      ∀ j (hj : j < k), (s[j]'(Nat.lt_of_lt_of_le hj hle)) ≠ (46 : U8) := by
  intro k
  induction k with
  | zero => intro _ _ j hj; omega
  | succ m ih =>
    intro hle hn j hj
    have hlt : m < s.size := by omega
    unfold lastDotIndexAux at hn
    simp only [hlt, ↓reduceDIte] at hn
    by_cases hm : s[m]'hlt == (46 : U8)
    · simp [hm] at hn
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hn
      by_cases hjm : j = m
      · subst hjm; exact fun heq => hm (beq_iff_eq.mpr heq)
      · exact ih (by omega) hn j (by omega)

private theorem lastDotIndexAux_of_nodot (s : OdinString)
    (hnd : ∀ j (hj : j < s.size), s[j]'hj ≠ (46 : U8)) :
    ∀ k, k ≤ s.size → lastDotIndexAux s k = none := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ m ih =>
    intro hle
    have hlt : m < s.size := by omega
    unfold lastDotIndexAux
    simp only [hlt, ↓reduceDIte]
    have hne : (s[m]'hlt == (46 : U8)) = false := beq_false_of_ne (hnd m hlt)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (by omega)

theorem last_segment_exact_and_idempotent (name : OdinString)
    (hsz : (name.size : Int) ≤ i64MaxInt) :
    last_segment name = .ok (lastSegmentSpec name) ∧
    (lastSegmentSpec name).size ≤ name.size ∧
    (∀ j (hj : j < (lastSegmentSpec name).size), (lastSegmentSpec name)[j]'hj ≠ (46 : U8)) ∧
    last_segment (lastSegmentSpec name) = .ok (lastSegmentSpec name) := by
  have hExact : ∀ s : OdinString, (s.size : Int) ≤ i64MaxInt → last_segment s = .ok (lastSegmentSpec s) := by
    intro s hs
    unfold last_segment lastSegmentSpec lastDotIndex
    unfold odinStringLastIndex
    have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
    have hsubsz : (#[(46 : U8)] : OdinString).size = 1 := rfl
    simp only [hgt, ↓reduceIte, hsubsz]
    by_cases he : s.size = 0
    · have h1 : (1 : Nat) > s.size := by omega
      simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, h1, result_bind_ok]
      have hneg : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
      simp [hneg, he, lastDotIndexAux, result_pure_eq]
    · have h1 : ¬ ((1 : Nat) > s.size) := by omega
      have hcnt : s.size - 1 + 1 = s.size := by omega
      simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, h1, hcnt, result_bind_ok]
      rw [lastIndexAux_dot_eq s s.size (Nat.le_refl _)]
      cases hld : lastDotIndexAux s s.size with
      | none =>
        have hneg : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
        simp [hneg, result_pure_eq]
      | some idx =>
        obtain ⟨_, hlt, _⟩ := lastDotIndexAux_some_bounds s s.size idx (Nat.le_refl _) hld
        have hge : Int64.ofNat idx ≥ (0 : I64) := by
          rw [int64_ge_iff, int64_toInt_ofNat (by omega)]
          have h0 : (0 : I64).toInt = 0 := rfl
          omega
        simp only [hge, ↓reduceIte]
        rw [sliceLen_ok s hs, result_bind_ok]
        have hlo : (Int64.ofNat idx + (1 : I64)).toInt = ((idx + 1 : Nat) : Int) := by
          rw [int64_ofNat_eq_ofInt]
          exact int64_add_one_nat (by omega)
        exact sliceSub_ok_toInt s (Int64.ofNat idx + (1 : I64)) (Int64.ofInt (s.size : Int))
          (idx + 1) s.size hlo (int64_toInt_ofInt_nat hs) (by omega) (Nat.le_refl _)
  have hLen : (lastSegmentSpec name).size ≤ name.size := by
    unfold lastSegmentSpec lastDotIndex
    cases lastDotIndexAux name name.size with
    | none => exact Nat.le_refl _
    | some idx => rw [Array.size_extract]; omega
  have hNoDot : ∀ j (hj : j < (lastSegmentSpec name).size), (lastSegmentSpec name)[j]'hj ≠ (46 : U8) := by
    intro j hj
    unfold lastSegmentSpec lastDotIndex at hj ⊢
    revert hj
    cases hld : lastDotIndexAux name name.size with
    | none =>
      intro hj
      exact lastDotIndexAux_none_nodot name name.size (Nat.le_refl _) hld j hj
    | some idx =>
      intro hj
      obtain ⟨_, hlt, hafter⟩ := lastDotIndexAux_some_bounds name name.size idx (Nat.le_refl _) hld
      rw [Array.getElem_extract]
      rw [Array.size_extract] at hj
      exact hafter (idx + 1 + j) (by omega) (by omega)
  have hIdem : last_segment (lastSegmentSpec name) = .ok (lastSegmentSpec name) := by
    let t := lastSegmentSpec name
    have ht_sz : (t.size : Int) ≤ i64MaxInt := by
      change ((lastSegmentSpec name).size : Int) ≤ i64MaxInt; omega
    have ht_eq : lastSegmentSpec t = t := by
      unfold lastSegmentSpec lastDotIndex
      rw [lastDotIndexAux_of_nodot t hNoDot t.size (Nat.le_refl _)]
    change last_segment t = .ok t
    rw [hExact t ht_sz, ht_eq]
  exact ⟨hExact name hsz, hLen, hNoDot, hIdem⟩

/-! ## 7. `find` exactness and bounds -/

private theorem indexAux_dot_eq (s : OdinString) (hsz : (s.size : Int) ≤ i64MaxInt) :
    ∀ rem i, i + rem = s.size →
      ((odinStringIndexAux s #[(46 : U8)] i rem >= (0 : I64)) ↔ hasDotAux s i rem = true) := by
  intro rem
  induction rem with
  | zero =>
    intro i _
    unfold odinStringIndexAux hasDotAux
    decide
  | succ k ih =>
    intro i hi
    have hlt : i < s.size := by omega
    have hsub : (#[(46 : U8)] : OdinString).size = 1 := rfl
    unfold odinStringIndexAux hasDotAux
    rw [hsub, matchAt_dot]
    have hle : i + 1 ≤ s.size := by omega
    simp only [hle, hlt, ↓reduceIte, ↓reduceDIte]
    by_cases hm : s[i]'hlt == (46 : U8)
    · simp only [hm, ↓reduceIte, iff_true]
      rw [int64_ge_iff, int64_toInt_ofNat (by omega)]
      have h0 : (0 : I64).toInt = 0 := rfl; omega
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega)

private theorem odinStringContains_dot (s : OdinString) (hsz : (s.size : Int) ≤ i64MaxInt) :
    odinStringContains s #[(46 : U8)] = .ok (hasDot s) := by
  unfold odinStringContains odinStringIndex hasDot
  have hgt : ¬ ((s.size : Int) > i64MaxInt) := by omega
  have hsub : (#[(46 : U8)] : OdinString).size = 1 := rfl
  simp only [hgt, ↓reduceIte, hsub]
  by_cases he : s.size = 0
  · have h1 : (1 : Nat) > s.size := by omega
    simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, h1, result_bind_ok, result_pure_eq, he, hasDotAux]
    rfl
  · have h1 : ¬ ((1 : Nat) > s.size) := by omega
    have hcnt : s.size - 1 + 1 = s.size := by omega
    simp only [beq_iff_eq, Nat.one_ne_zero, ↓reduceIte, h1, hcnt, result_bind_ok, result_pure_eq]
    have hiff := indexAux_dot_eq s hsz s.size 0 (by omega)
    cases hd : hasDotAux s 0 s.size
    · have hf : ¬ (odinStringIndexAux s #[46] 0 s.size ≥ (0 : I64)) := by
        intro h; exact Bool.false_ne_true (hd ▸ hiff.mp h)
      exact congrArg Result.ok (decide_eq_false hf)
    · exact congrArg Result.ok (decide_eq_true (hiff.mpr hd))

private theorem findExact_loop (names : OdinSlice OdinString) (name : OdinString) :
    ∀ rem i, names.size - i = rem →
      sliceLoopAux names i () (fun (n : OdinString) (idx : I64) (_ : Unit) =>
        if (n == name) = true then pure (LoopStep.ret idx) else pure (LoopStep.cont ())) =
      .ok (match findExactAux names name i rem with
        | some j => LoopOut.ret (Int64.ofInt j)
        | none => LoopOut.done ()) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    have hge : ¬ (i < names.size) := by omega
    rw [sliceLoopAux]; simp [hge, findExactAux]
  | succ k ih =>
    intro i hi
    have hlt : i < names.size := by omega
    rw [sliceLoopAux, findExactAux]
    simp only [hlt, ↓reduceDIte]
    by_cases hm : names[i]'hlt == name
    · simp [hm, result_pure_eq, result_bind_ok]
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
      exact ih (i + 1) (by omega)

private theorem findSuffix_loop (names : OdinSlice OdinString) (name : OdinString)
    (hname : (name.size : Int) ≤ i64MaxInt)
    (hnames : ∀ j (hj : j < names.size), ((names[j]'hj).size : Int) ≤ i64MaxInt) :
    ∀ rem i found, names.size - i = rem →
      (do
        match ← sliceLoopAux names i found (fun (n : OdinString) (idx : I64) (st : I64) => do
          let mut found : I64 := st
          if (← (if (← (if (← sliceLen n) > (← sliceLen name) then do pure (← strings_has_suffix n name) else pure false))
              then do pure ((← sliceGet n (((← sliceLen n) - (← sliceLen name)) - (1 : I64))) == (46 : U8))
              else pure false)) then
            if found ≥ (0 : I64) then return LoopStep.ret (-1 : I64)
            let __asgn : I64 := idx
            found := __asgn
          return LoopStep.cont found) with
        | .ret r => return r
        | .done f => return f) =
      .ok (findSuffixAux names name i found rem) := by
  intro rem
  induction rem with
  | zero =>
    intro i found hi
    have hge : ¬ (i < names.size) := by omega
    rw [sliceLoopAux]; simp [hge, findSuffixAux, result_bind_ok, result_pure_eq]
  | succ k ih =>
    intro i found hi
    have hlt : i < names.size := by omega
    have hni := hnames i hlt
    rw [sliceLoopAux, findSuffixAux]
    simp only [hlt, ↓reduceDIte]
    have hstep :
        (do
          let mut found : I64 := found
          if (← (if (← (if (← sliceLen (names[i]'hlt)) > (← sliceLen name) then do pure (← strings_has_suffix (names[i]'hlt) name) else pure false))
              then do pure ((← sliceGet (names[i]'hlt) (((← sliceLen (names[i]'hlt)) - (← sliceLen name)) - (1 : I64))) == (46 : U8))
              else pure false)) then
            if found ≥ (0 : I64) then return LoopStep.ret (-1 : I64)
            let __asgn : I64 := Int64.ofInt i
            found := __asgn
          return LoopStep.cont found) =
        .ok (if isDotSuffix (names[i]'hlt) name then
               if found ≥ (0 : I64) then LoopStep.ret (-1 : I64)
               else LoopStep.cont (Int64.ofInt i)
             else LoopStep.cont found) := by
      rw [sliceLen_ok (names[i]'hlt) hni, sliceLen_ok name hname]
      simp only [result_bind_ok]
      unfold isDotSuffix
      have hgt_iff : (Int64.ofInt ((names[i]'hlt).size : Int) > Int64.ofInt (name.size : Int)) ↔
          (names[i]'hlt).size > name.size := by
        rw [int64_gt_iff, int64_toInt_ofInt_nat hni, int64_toInt_ofInt_nat hname]; omega
      by_cases hgt : (names[i]'hlt).size > name.size
      · have hgt' : Int64.ofInt ((names[i]'hlt).size : Int) > Int64.ofInt (name.size : Int) := hgt_iff.mpr hgt
        simp only [hgt, hgt', ↓reduceIte, ↓reduceDIte]
        rw [strings_has_suffix_exact (names[i]'hlt) name hni hname, result_bind_ok]
        cases hsuf : hasSuffixSpec (names[i]'hlt) name
        · simp [result_pure_eq, result_bind_ok]
        · simp only [Bool.true_and, ↓reduceIte]
          have hsub1 : (Int64.ofInt ((names[i]'hlt).size : Int) - Int64.ofInt (name.size : Int)) =
              Int64.ofInt (((names[i]'hlt).size - name.size : Nat) : Int) := by
            apply Int64.toInt_inj.mp
            rw [int64_sub_nat (by omega) hni, int64_toInt_ofInt_nat (by omega)]
          rw [hsub1]
          have hget := sliceGet_ok_toInt (names[i]'hlt)
            (Int64.ofInt (((names[i]'hlt).size - name.size : Nat) : Int) - (1 : I64))
            ((names[i]'hlt).size - name.size - 1)
            (int64_sub_one_nat (by omega) (by omega)) (by omega)
          rw [hget, result_bind_ok, result_pure_eq, result_bind_ok]
          cases (names[i]'hlt)[(names[i]'hlt).size - name.size - 1]'(by omega) == (46 : U8)
          · simp [result_pure_eq]
          · by_cases hf : found ≥ (0 : I64) <;> simp [hf, result_pure_eq]
      · have hngt : ¬ (Int64.ofInt ((names[i]'hlt).size : Int) > Int64.ofInt (name.size : Int)) :=
          fun h => hgt (hgt_iff.mp h)
        simp [hgt, hngt, result_pure_eq, result_bind_ok]
    rw [hstep, result_bind_ok]
    cases hds : isDotSuffix (names[i]'hlt) name
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) found (by omega)
    · simp only [↓reduceIte]
      by_cases hf : found ≥ (0 : I64)
      · simp [hf, result_pure_eq, result_bind_ok]
      · simp only [hf, ↓reduceIte]
        exact ih (i + 1) (Int64.ofInt i) (by omega)

private theorem findExactAux_bounds (names : OdinSlice OdinString) (name : OdinString) :
    ∀ rem i j, names.size - i = rem → findExactAux names name i rem = some j → j < names.size := by
  intro rem
  induction rem with
  | zero => intro _ _ _ h; simp [findExactAux] at h
  | succ k ih =>
    intro i j hi hs
    have hlt : i < names.size := by omega
    unfold findExactAux at hs
    simp only [hlt, ↓reduceDIte] at hs
    by_cases hm : names[i]'hlt == name
    · simp only [hm, ↓reduceIte, Option.some.injEq] at hs; subst hs; exact hlt
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hs
      exact ih (i + 1) j (by omega) hs

private theorem findSuffixAux_bounds (names : OdinSlice OdinString) (name : OdinString)
    (hnsz : (names.size : Int) ≤ i64MaxInt) :
    ∀ rem i found, names.size - i = rem →
      (found.toInt = -1 ∨ (0 ≤ found.toInt ∧ found.toInt < (names.size : Int))) →
      let r := findSuffixAux names name i found rem
      r.toInt = -1 ∨ (0 ≤ r.toInt ∧ r.toInt < (names.size : Int)) := by
  intro rem
  induction rem with
  | zero => intro i found _ h; simpa [findSuffixAux] using h
  | succ k ih =>
    intro i found hi hf
    have hlt : i < names.size := by omega
    unfold findSuffixAux
    simp only [hlt, ↓reduceDIte]
    cases isDotSuffix (names[i]'hlt) name
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) found (by omega) hf
    · simp only [↓reduceIte]
      by_cases hge : found ≥ (0 : I64)
      · simp only [hge, ↓reduceIte]; left; rfl
      · simp only [hge, ↓reduceIte]
        apply ih (i + 1) (Int64.ofInt i) (by omega)
        right
        rw [int64_toInt_ofInt_nat (by omega)]
        omega

theorem find_exact_and_bounds (names : OdinSlice OdinString) (name : OdinString)
    (hnsz : (names.size : Int) ≤ i64MaxInt)
    (hname : (name.size : Int) ≤ i64MaxInt)
    (hnames : ∀ j (hj : j < names.size), ((names[j]'hj).size : Int) ≤ i64MaxInt) :
    find names name = .ok (findSpec names name) ∧
    ((findSpec names name).toInt = -1 ∨
      (0 ≤ (findSpec names name).toInt ∧ (findSpec names name).toInt < (names.size : Int))) := by
  have hExact : find names name = .ok (findSpec names name) := by
    unfold find findSpec sliceLoop
    have hgt : ¬ ((names.size : Int) > i64MaxInt) := by omega
    simp only [hgt, ↓reduceIte]
    have h1 := findExact_loop names name names.size 0 (by omega)
    change (do
      match ← sliceLoopAux names 0 () (fun (n : OdinString) (i : I64) (_ : Unit) =>
        if (n == name) = true then pure (LoopStep.ret i) else pure (LoopStep.cont ())) with
      | .ret r => return r
      | .done _ => pure ()
      if (← odinStringContains name #[46]) then return (-1 : I64)
      let mut found : I64 := (-1 : I64)
      match ← sliceLoopAux names 0 found (fun (n : OdinString) (idx : I64) (st : I64) => do
        let mut found : I64 := st
        if (← (if (← (if (← sliceLen n) > (← sliceLen name) then do pure (← strings_has_suffix n name) else pure false))
            then do pure ((← sliceGet n (((← sliceLen n) - (← sliceLen name)) - (1 : I64))) == (46 : U8))
            else pure false)) then
          if found ≥ (0 : I64) then return LoopStep.ret (-1 : I64)
          let __asgn : I64 := idx
          found := __asgn
        return LoopStep.cont found) with
      | .ret r => return r
      | .done f => found := f
      return found) = _
    rw [h1, result_bind_ok]
    cases hex : findExactAux names name 0 names.size with
    | some idx =>
      simp [result_pure_eq]
    | none =>
      simp only [result_pure_eq, result_bind_ok]
      rw [odinStringContains_dot name hname, result_bind_ok]
      cases hdot : hasDot name
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h2 := findSuffix_loop names name hname hnames names.size 0 (-1 : I64) (by omega)
        simpa [result_bind_ok, result_pure_eq] using h2
      · simp [result_pure_eq]
  have hBnd : (findSpec names name).toInt = -1 ∨
      (0 ≤ (findSpec names name).toInt ∧ (findSpec names name).toInt < (names.size : Int)) := by
    unfold findSpec
    cases hex : findExactAux names name 0 names.size with
    | some idx =>
      have hlt := findExactAux_bounds names name names.size 0 idx (by omega) hex
      right
      rw [int64_toInt_ofInt_nat (by omega)]
      omega
    | none =>
      cases hasDot name
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact findSuffixAux_bounds names name hnsz names.size 0 (-1 : I64) (by omega) (Or.inl rfl)
      · simp only [↓reduceIte]; left; rfl
  exact ⟨hExact, hBnd⟩

/-! ## 8. `find_col_or_pos` exactness, bounds, & 1-based positional resolution -/

private theorem findUniqueBare_loop (names : OdinSlice OdinString) (bare : OdinString) :
    ∀ rem i found, names.size - i = rem →
      sliceLoopAux (ρ := I64) names i (bare, found) (fun (n : OdinString) (idx : I64) (st : OdinString × I64) => do
        let (b, f) := st
        let mut bare := b
        let mut found := f
        if (n == bare) = true then
          if found ≥ (0 : I64) then
            found := (-1 : I64)
            return LoopStep.brk (bare, found)
          found := idx
        return LoopStep.cont (bare, found)) =
      .ok (.done (bare, findUniqueBareAux names bare i found rem)) := by
  intro rem
  induction rem with
  | zero =>
    intro i found hi
    have hge : ¬ (i < names.size) := by omega
    rw [sliceLoopAux]; simp [hge, findUniqueBareAux]
  | succ k ih =>
    intro i found hi
    have hlt : i < names.size := by omega
    rw [sliceLoopAux, findUniqueBareAux]
    simp only [hlt, ↓reduceDIte]
    by_cases hm : names[i]'hlt == bare
    · simp only [hm, ↓reduceIte]
      by_cases hf : found ≥ (0 : I64)
      · simp [hf, result_pure_eq, result_bind_ok]
      · simp only [hf, ↓reduceIte, result_pure_eq, result_bind_ok]
        exact ih (i + 1) (Int64.ofInt i) (by omega)
    · simp only [hm, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
      exact ih (i + 1) found (by omega)

private theorem findUniqueBareAux_bounds (names : OdinSlice OdinString) (bare : OdinString)
    (hnsz : (names.size : Int) ≤ i64MaxInt) :
    ∀ rem i found, names.size - i = rem →
      (found.toInt = -1 ∨ (0 ≤ found.toInt ∧ found.toInt < (names.size : Int))) →
      let r := findUniqueBareAux names bare i found rem
      r.toInt = -1 ∨ (0 ≤ r.toInt ∧ r.toInt < (names.size : Int)) := by
  intro rem
  induction rem with
  | zero => intro i found _ h; simpa [findUniqueBareAux] using h
  | succ k ih =>
    intro i found hi hf
    have hlt : i < names.size := by omega
    unfold findUniqueBareAux
    simp only [hlt, ↓reduceDIte]
    by_cases hm : names[i]'hlt == bare
    · simp only [hm, ↓reduceIte]
      by_cases hge : found ≥ (0 : I64)
      · simp only [hge, ↓reduceIte]; left; rfl
      · simp only [hge, ↓reduceIte]
        apply ih (i + 1) (Int64.ofInt i) (by omega)
        right
        rw [int64_toInt_ofInt_nat (by omega)]
        omega
    · simp only [hm, Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) found (by omega) hf

private theorem allDigits_loop_exact (name : OdinString) (hname : (name.size : Int) ≤ i64MaxInt) :
    ∀ rem (i : Nat), i + rem = name.size →
      @rangeLoopNat OdinBool I64 (i : Int) rem true
        (fun (idx : I64) (__bst : OdinBool) => do
          let mut all_digits : OdinBool := __bst
          if (← (if ((← sliceGet name idx) < (48 : U8)) then pure true else (do pure (((← sliceGet name idx) > (57 : U8)))))) then do
            all_digits := false
            return LoopStep.brk all_digits
          return LoopStep.cont all_digits) =
      .ok (.done (isAllAsciiDigitsAux name i rem)) := by
  intro rem
  induction rem with
  | zero =>
    intro i _; rfl
  | succ k ih =>
    intro i hi
    have hlt : i < name.size := by omega
    have hget : sliceGet name (Int64.ofInt (i : Int)) = .ok (name[i]'hlt) :=
      sliceGet_ok_toInt name (Int64.ofInt (i : Int)) i (int64_toInt_ofInt_nat (by omega)) hlt
    unfold rangeLoopNat isAllAsciiDigitsAux
    simp only [hlt, ↓reduceDIte]
    rw [hget]
    dsimp only [Bind.bind, pure]
    by_cases hlo : name[i]'hlt < (48 : U8)
    · simp only [hlo, ↓reduceIte, decide_true, Bool.true_or]
    · simp only [hlo, ↓reduceIte, decide_false, Bool.false_or]
      by_cases hhi : name[i]'hlt > (57 : U8)
      · simp only [hhi, ↓reduceIte, decide_true]
      · simp only [hhi, decide_false]
        have hinc : (i : Int) + 1 = ((i + 1 : Nat) : Int) := by omega
        rw [hinc]
        exact ih (i + 1) (by omega)

private theorem isAllAsciiDigitsAux_iff (s : OdinString) :
    ∀ rem i, i + rem = s.size →
      (isAllAsciiDigitsAux s i rem = true ↔
        ∀ j (hj : j < s.size), i ≤ j → (48 : U8) ≤ s[j]'hj ∧ s[j]'hj ≤ (57 : U8)) := by
  intro rem
  induction rem with
  | zero =>
    intro i hi
    simp only [isAllAsciiDigitsAux, true_iff]
    intro j hj hge; omega
  | succ k ih =>
    intro i hi
    have hlt : i < s.size := by omega
    unfold isAllAsciiDigitsAux
    simp only [hlt, ↓reduceDIte]
    have hord : ∀ b : U8, (decide (b < (48 : U8)) || decide (b > (57 : U8))) = false ↔
        ((48 : U8) ≤ b ∧ b ≤ (57 : U8)) := by
      intro b
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UInt8.lt_iff_toNat_lt, UInt8.le_iff_toNat_le]
      change (¬ b.toNat < 48 ∧ ¬ 57 < b.toNat) ↔ (48 ≤ b.toNat ∧ b.toNat ≤ 57)
      omega
    cases hc : (decide (s[i]'hlt < (48 : U8)) || decide (s[i]'hlt > (57 : U8)))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [ih (i + 1) (by omega)]
      have hbi := (hord (s[i]'hlt)).mp hc
      constructor
      · intro htail j hj hge
        by_cases hji : j = i
        · subst hji; exact hbi
        · exact htail j hj (by omega)
      · intro hall j hj hge
        exact hall j hj (by omega)
    · simp only [↓reduceIte, Bool.false_eq_true, false_iff]
      intro hall
      have hbi := hall i hlt (Nat.le_refl i)
      have hf := (hord (s[i]'hlt)).mpr hbi
      rw [hf] at hc; cases hc

private theorem isAllAsciiDigits_iff (s : OdinString) :
    isAllAsciiDigits s = true ↔
      (0 < s.size ∧ ∀ j (hj : j < s.size), (48 : U8) ≤ s[j]'hj ∧ s[j]'hj ≤ (57 : U8)) := by
  unfold isAllAsciiDigits
  rw [Bool.and_eq_true, decide_eq_true_eq, isAllAsciiDigitsAux_iff s s.size 0 (by omega)]
  constructor
  · rintro ⟨hpos, hall⟩; exact ⟨hpos, fun j hj => hall j hj (Nat.zero_le j)⟩
  · rintro ⟨hpos, hall⟩; exact ⟨hpos, fun j hj _ => hall j hj⟩

private theorem parseInt10_eq (name : OdinString) :
    odinStrconvParseInt name (10 : I64) = .ok (parsePos10 name) := by
  unfold odinStrconvParseInt parsePos10
  have h10 : (10 : I64).toInt = 10 := rfl
  rw [h10]
  have hok : (decide ((10 : Int) < 1) || decide ((10 : Int) > 16)) = false := by decide
  simp only [hok, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : (name.size == 0) = true
  · simp [h0]
  · simp [h0]

theorem find_col_or_pos_exact_and_bounds (names : OdinSlice OdinString) (name : OdinString)
    (hnsz : (names.size : Int) ≤ i64MaxInt)
    (hname : (name.size : Int) ≤ i64MaxInt)
    (hnames : ∀ j (hj : j < names.size), ((names[j]'hj).size : Int) ≤ i64MaxInt) :
    find_col_or_pos names name = .ok (findColOrPosSpec names name) ∧
    ((findColOrPosSpec names name).toInt = -1 ∨
      (0 ≤ (findColOrPosSpec names name).toInt ∧ (findColOrPosSpec names name).toInt < (names.size : Int))) ∧
    (findSpec names name = (-1 : I64) →
      lastSegmentSpec name = name →
      (isAllAsciiDigits name = true → (parsePos10 name).2 = true → 1 ≤ (parsePos10 name).1.toInt → (parsePos10 name).1.toInt ≤ (names.size : Int) →
        find_col_or_pos names name = .ok ((parsePos10 name).1 - (1 : I64))) ∧
      ((isAllAsciiDigits name = false ∨ (parsePos10 name).2 = false ∨ (parsePos10 name).1.toInt < 1 ∨ (names.size : Int) < (parsePos10 name).1.toInt) →
        find_col_or_pos names name = .ok (-1 : I64))) := by
  have hFind := find_exact_and_bounds names name hnsz hname hnames
  have hLast := last_segment_exact_and_idempotent name hname
  have hTail :
      (do
        if ((← sliceLen name) > (0 : I64)) then do
          let mut all_digits : OdinBool := true
          match ← rangeLoop (ρ := I64) (0 : I64) (← sliceLen name) all_digits
            (fun (i : I64) (__bst : OdinBool) => do
              let mut all_digits : OdinBool := __bst
              if (← (if ((← sliceGet name i) < (48 : U8)) then pure true else (do pure (((← sliceGet name i) > (57 : U8)))))) then do
                all_digits := false
                return LoopStep.brk all_digits
              return LoopStep.cont all_digits) with
          | .ret __lret => return __lret
          | .done __ldone => all_digits := __ldone
          if all_digits then do
            let __tup ← odinStrconvParseInt name (10 : I64)
            let mut pos : I64 := __tup.1
            let mut ok : OdinBool := __tup.2
            if (← (if (ok && (pos ≥ (1 : I64))) then do pure (decide (pos ≤ (← sliceLen names))) else pure false)) then
              return pos - (1 : I64)
        return (-1 : I64)) =
      .ok (if isAllAsciiDigits name then
        let (pos, ok) := parsePos10 name
        if ok && pos ≥ (1 : I64) && pos.toInt ≤ (names.size : Int) then pos - (1 : I64) else (-1 : I64)
      else (-1 : I64)) := by
    rw [sliceLen_ok name hname, result_bind_ok]
    have hgt0_iff : (Int64.ofInt (name.size : Int) > (0 : I64)) ↔ name.size > 0 := by
      rw [int64_gt_iff, int64_toInt_ofInt_nat hname]
      have h0 : (0 : I64).toInt = 0 := rfl
      omega
    by_cases hpos : name.size > 0
    · have hgt : Int64.ofInt (name.size : Int) > (0 : I64) := hgt0_iff.mpr hpos
      simp only [hgt, ↓reduceIte]
      rw [result_bind_ok]
      unfold rangeLoop
      have h0i : (0 : I64).toInt = 0 := rfl
      have hsz : (Int64.ofInt (name.size : Int)).toInt = (name.size : Int) := int64_toInt_ofInt_nat hname
      rw [h0i, hsz]
      have hlt0 : (0 : Int) < (name.size : Int) := by omega
      simp only [hlt0, ↓reduceIte, Int.sub_zero, Int.toNat_natCast]
      have hloop := allDigits_loop_exact name hname name.size 0 (by omega)
      rw [Int.natCast_zero] at hloop
      rw [hloop, result_bind_ok]
      dsimp only
      unfold isAllAsciiDigits
      simp only [hpos, decide_true, Bool.true_and]
      cases had : isAllAsciiDigitsAux name 0 name.size
      · simp only [Bool.false_eq_true, ↓reduceIte, pure]
      · simp only [↓reduceIte]
        rw [parseInt10_eq name, result_bind_ok]
        cases hpp : parsePos10 name with
        | mk pos ok =>
          dsimp only
          by_cases h1 : (ok && (pos ≥ (1 : I64))) = true
          · simp only [h1, Bool.true_and, ↓reduceIte]
            rw [sliceLen_ok names hnsz, result_bind_ok, result_pure_eq, result_bind_ok]
            have hle_iff : pos ≤ Int64.ofInt (names.size : Int) ↔ pos.toInt ≤ (names.size : Int) := by
              rw [Int64.le_iff_toInt_le, int64_toInt_ofInt_nat hnsz]
            by_cases hle : pos.toInt ≤ (names.size : Int)
            · have hle' : pos ≤ Int64.ofInt (names.size : Int) := hle_iff.mpr hle
              simp [hle, hle', result_pure_eq]
            · have hle' : ¬ (pos ≤ Int64.ofInt (names.size : Int)) := fun h => hle (hle_iff.mp h)
              simp [hle, hle', result_pure_eq]
          · simp only [h1, Bool.false_eq_true, Bool.false_and, ↓reduceIte, result_pure_eq, result_bind_ok]
    · have hngt : ¬ (Int64.ofInt (name.size : Int) > (0 : I64)) := fun h => hpos (hgt0_iff.mp h)
      unfold isAllAsciiDigits
      simp only [hngt, hpos, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure]
  have hExact : find_col_or_pos names name = .ok (findColOrPosSpec names name) := by
    unfold find_col_or_pos findColOrPosSpec
    rw [hFind.1, result_bind_ok]
    by_cases hj : findSpec names name ≥ (0 : I64)
    · simp [hj, result_pure_eq]
    · simp only [hj, ↓reduceIte]
      rw [hLast.1, result_bind_ok]
      by_cases hne : (lastSegmentSpec name != name) = true
      · simp only [hne, ↓reduceIte]
        have hloop := findUniqueBare_loop names (lastSegmentSpec name) names.size 0 (-1 : I64) (by omega)
        have hgt : ¬ ((names.size : Int) > i64MaxInt) := by omega
        unfold sliceLoop
        simp only [hgt, ↓reduceIte]
        change (do
          match ← sliceLoopAux (ρ := I64) names 0 (lastSegmentSpec name, (-1 : I64))
            (fun (n : OdinString) (idx : I64) (st : OdinString × I64) => do
              let (b, f) := st
              let mut bare := b
              let mut found := f
              if (n == bare) = true then
                if found ≥ (0 : I64) then
                  found := (-1 : I64)
                  return LoopStep.brk (bare, found)
                found := idx
              return LoopStep.cont (bare, found)) with
          | .ret r => return r
          | .done st =>
            if st.2 ≥ (0 : I64) then return st.2
            if ((← sliceLen name) > (0 : I64)) then do
              let mut all_digits : OdinBool := true
              match ← rangeLoop (ρ := I64) (0 : I64) (← sliceLen name) all_digits
                (fun (i : I64) (__bst : OdinBool) => do
                  let mut all_digits : OdinBool := __bst
                  if (← (if ((← sliceGet name i) < (48 : U8)) then pure true else (do pure (((← sliceGet name i) > (57 : U8)))))) then do
                    all_digits := false
                    return LoopStep.brk all_digits
                  return LoopStep.cont all_digits) with
              | .ret __lret => return __lret
              | .done __ldone => all_digits := __ldone
              if all_digits then do
                let __tup ← odinStrconvParseInt name (10 : I64)
                let mut pos : I64 := __tup.1
                let mut ok : OdinBool := __tup.2
                if (← (if (ok && (pos ≥ (1 : I64))) then do pure (decide (pos ≤ (← sliceLen names))) else pure false)) then
                  return pos - (1 : I64)
            return (-1 : I64)) = _
        rw [hloop, result_bind_ok]
        dsimp only
        by_cases hge : findUniqueBareAux names (lastSegmentSpec name) 0 (-1 : I64) names.size ≥ (0 : I64)
        · simp [hge, result_pure_eq]
        · simp only [hge, ↓reduceIte]; exact hTail
      · have hneg1 : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hneg1]
        exact hTail
  have hBndTail :
      let r := if isAllAsciiDigits name then
          let (pos, ok) := parsePos10 name
          if ok && pos ≥ (1 : I64) && pos.toInt ≤ (names.size : Int) then pos - (1 : I64) else (-1 : I64)
        else (-1 : I64)
      r.toInt = -1 ∨ (0 ≤ r.toInt ∧ r.toInt < (names.size : Int)) := by
    dsimp only
    by_cases had : isAllAsciiDigits name = true
    · simp only [had, ↓reduceIte]
      cases hpp : parsePos10 name with
      | mk pos ok =>
        dsimp only
        by_cases hc : (ok && decide (pos ≥ (1 : I64)) && decide (pos.toInt ≤ (names.size : Int))) = true
        · simp only [hc, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          have hge1 : (1 : I64).toInt ≤ pos.toInt := (int64_ge_iff pos 1).mp hc.1.2
          have h1 : (1 : I64).toInt = 1 := rfl
          have hle : pos.toInt ≤ (names.size : Int) := hc.2
          have hsub : (pos - (1 : I64)).toInt = pos.toInt - 1 := by
            rw [Int64.toInt_sub, h1]
            unfold i64MaxInt at hnsz
            exact Int.bmod_eq_of_le (by omega) (by omega)
          right; omega
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; left; rfl
    · simp only [had, ↓reduceIte]; left; rfl
  have hBnd : (findColOrPosSpec names name).toInt = -1 ∨
      (0 ≤ (findColOrPosSpec names name).toInt ∧ (findColOrPosSpec names name).toInt < (names.size : Int)) := by
    unfold findColOrPosSpec
    by_cases hj : findSpec names name ≥ (0 : I64)
    · simp only [hj, ↓reduceIte]; exact hFind.2
    · simp only [hj, ↓reduceIte]
      by_cases hne : (lastSegmentSpec name != name) = true
      · simp only [hne, ↓reduceIte]
        have hbf := findUniqueBareAux_bounds names (lastSegmentSpec name) hnsz names.size 0 (-1 : I64) (by omega) (Or.inl rfl)
        by_cases hge : findUniqueBareAux names (lastSegmentSpec name) 0 (-1 : I64) names.size ≥ (0 : I64)
        · simp only [hge, ↓reduceIte]; exact hbf
        · simp only [hge, ↓reduceIte]; exact hBndTail
      · have hneg1 : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
        simp only [hne, Bool.false_eq_true, ↓reduceIte, hneg1]
        exact hBndTail
  refine ⟨hExact, hBnd, ?_⟩
  intro hfn hls
  rw [hExact]
  unfold findColOrPosSpec
  have hneg1 : ¬ ((-1 : I64) ≥ (0 : I64)) := by decide
  have hneF : (name != name) = false := by simp [bne]
  rw [hfn, hls]
  simp only [hneg1, hneF, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, ?_⟩
  · intro had hok hp1 hple
    simp only [had, ↓reduceIte]
    cases hpp : parsePos10 name with
    | mk pos ok =>
      rw [hpp] at hok hp1 hple
      dsimp only at hok hp1 hple ⊢
      have h1 : (1 : I64).toInt = 1 := rfl
      have hge1 : pos ≥ (1 : I64) := (int64_ge_iff pos 1).mpr (by omega)
      simp [hok, hge1, hple]
  · intro hbad
    rcases hbad with had | hrest
    · simp [had]
    · by_cases had : isAllAsciiDigits name = true
      · simp only [had]
        cases hpp : parsePos10 name with
        | mk pos ok =>
          rw [hpp] at hrest
          dsimp only at hrest ⊢
          have h1 : (1 : I64).toInt = 1 := rfl
          have hcf : (ok && decide (pos ≥ (1 : I64)) && decide (pos.toInt ≤ (names.size : Int))) = false := by
            rcases hrest with rfl | hlt1 | hgt
            · simp
            · have hng : ¬ (pos ≥ (1 : I64)) := fun h => by have := (int64_ge_iff pos 1).mp h; omega
              simp [hng]
            · have hnl : ¬ (pos.toInt ≤ (names.size : Int)) := by omega
              simp [hnl]
          simp [hcf]
      · simp [had]

/-! ## 9. Machine-checked Stage 25 fix-correctness theorems for `rel_sort.odin:find_col_or_pos` -/

private theorem find_eval_concrete (names : OdinSlice OdinString) (name : OdinString)
    (hnsz : (names.size : Int) ≤ i64MaxInt) (hname : (name.size : Int) ≤ i64MaxInt)
    (hnames : ∀ j (hj : j < names.size), ((names[j]'hj).size : Int) ≤ i64MaxInt) :
    find names name = .ok (findSpec names name) :=
  (find_exact_and_bounds names name hnsz hname hnames).1

private theorem find_col_or_pos_eval_concrete (names : OdinSlice OdinString) (name : OdinString)
    (hnsz : (names.size : Int) ≤ i64MaxInt) (hname : (name.size : Int) ≤ i64MaxInt)
    (hnames : ∀ j (hj : j < names.size), ((names[j]'hj).size : Int) ≤ i64MaxInt) :
    find_col_or_pos names name = .ok (findColOrPosSpec names name) :=
  (find_col_or_pos_exact_and_bounds names name hnsz hname hnames).1

private theorem all_sizes_le_i64Max (names : OdinSlice OdinString)
    (h : names.toList.all (fun s => decide ((s.size : Int) ≤ i64MaxInt)) = true) :
    ∀ j (hj : j < names.size), ((names[j]'hj).size : Int) ≤ i64MaxInt := by
  intro j hj
  have hmem : names[j]'hj ∈ names.toList := List.mem_iff_getElem.mpr ⟨j, by simpa using hj, rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp h _ hmem)

/-- Machine-checked Stage 25 fix-correctness theorems for patched `rel_sort.odin:find_col_or_pos`:
1. **Universal pure-digit gate**: ANY `name` containing a non-ASCII-digit byte (`< '0'` or `> '9'`,
   including `+`, `-`, `_`, spaces) is NEVER accepted as a positional SQL column index when not
   matched by column name (`find_col_or_pos names name = .ok (-1)`).
2. **Concrete fix witnesses**: `"+1"`, `"_1"`, and `"1_0"` are now all rejected (`-1`), while
   valid pure decimal 1-based positions (`"1"`, `"10"`) continue to resolve cleanly (`0`, `9`). -/
theorem find_col_or_pos_bugfixes :
    -- Fix 1a (universal): non-digit strings (no column match) are universally rejected
    (∀ (names : OdinSlice OdinString) (name : OdinString),
      (names.size : Int) ≤ i64MaxInt →
      (name.size : Int) ≤ i64MaxInt →
      (∀ j (hj : j < names.size), ((names[j]'hj).size : Int) ≤ i64MaxInt) →
      findSpec names name = (-1 : I64) →
      lastSegmentSpec name = name →
      (∃ (i : Nat) (hi : i < name.size), name[i]'hi < (48 : U8) ∨ name[i]'hi > (57 : U8)) →
      find_col_or_pos names name = .ok (-1 : I64)) ∧
    -- Fix 1b (concrete): Odin int syntax ("+1", "_1", "1_0") now all rejected (-1)
    find_col_or_pos #[wA, wB] wPlus1 = .ok (-1) ∧
    find_col_or_pos #[wA, wB] wUnder1 = .ok (-1) ∧
    find_col_or_pos wTenCols wOneUnderZero = .ok (-1) ∧
    -- Valid pure decimal 1-based positions still resolve cleanly
    find_col_or_pos #[wA, wB] wOne = .ok 0 ∧
    find_col_or_pos wTenCols #[49, 48] = .ok 9 ∧
    -- Remaining lookup behaviors documented for completeness
    find_col_or_pos #[wAge] wAgeUpper = .ok (-1) ∧
    find_col_or_pos #[wAge] wSpaced1 = .ok (-1) ∧
    find #[wId, wId] wId = .ok 0 ∧
    find #[wAId, wBId] wId = .ok (-1) ∧
    find_col_or_pos #[wId, wId] wTId = .ok (-1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro names name hnsz hname hnames hfn hls ⟨i, hi, hbad⟩
    have hnotdig : isAllAsciiDigits name = false := by
      cases had : isAllAsciiDigits name
      · rfl
      · exfalso
        have ⟨_, hall⟩ := (isAllAsciiDigits_iff name).mp had
        have ⟨hlo, hhi⟩ := hall i hi
        have hlo' : 48 ≤ (name[i]'hi).toNat := hlo
        have hhi' : (name[i]'hi).toNat ≤ 57 := hhi
        rcases hbad with hlt | hgt
        · have : (name[i]'hi).toNat < 48 := hlt; omega
        · have : 57 < (name[i]'hi).toNat := hgt; omega
    exact ((find_col_or_pos_exact_and_bounds names name hnsz hname hnames).2.2 hfn hls).2 (Or.inl hnotdig)
  · rw [find_col_or_pos_eval_concrete _ _ (by decide) (by decide) (all_sizes_le_i64Max _ (by decide))]; decide
  · rw [find_col_or_pos_eval_concrete _ _ (by decide) (by decide) (all_sizes_le_i64Max _ (by decide))]; decide
  · rw [find_col_or_pos_eval_concrete _ _ (by decide) (by decide) (all_sizes_le_i64Max _ (by decide))]; decide
  · rw [find_col_or_pos_eval_concrete _ _ (by decide) (by decide) (all_sizes_le_i64Max _ (by decide))]; decide
  · rw [find_col_or_pos_eval_concrete _ _ (by decide) (by decide) (all_sizes_le_i64Max _ (by decide))]; decide
  · rw [find_col_or_pos_eval_concrete _ _ (by decide) (by decide) (all_sizes_le_i64Max _ (by decide))]; decide
  · rw [find_col_or_pos_eval_concrete _ _ (by decide) (by decide) (all_sizes_le_i64Max _ (by decide))]; decide
  · rw [find_eval_concrete _ _ (by decide) (by decide) (all_sizes_le_i64Max _ (by decide))]; decide
  · rw [find_eval_concrete _ _ (by decide) (by decide) (all_sizes_le_i64Max _ (by decide))]; decide
  · rw [find_col_or_pos_eval_concrete _ _ (by decide) (by decide) (all_sizes_le_i64Max _ (by decide))]; decide

end TinyQueryVerified.Stage24RelSortProof
