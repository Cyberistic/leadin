import TinyQueryVerified.Stage3.CMMaxCaptured
import TinyQueryVerified.Stage3.CMMaxSpec
import LeadinTheory

namespace TinyQueryVerified.Stage3.CMMaxProof

open LeadinTrusted
open TinyQueryVerified.Stage3.CMMaxCaptured
open TinyQueryVerified.Stage3.CMMaxSpec

private theorem u64ToI64_bucket_toInt (x : U64) (hx : (x &&& ((4096 : U64) - (1 : U64))).toNat < 4096) :
    (u64ToI64 (x &&& ((4096 : U64) - (1 : U64)))).toInt =
      (x &&& ((4096 : U64) - (1 : U64))).toNat := by
  let y := x &&& ((4096 : U64) - (1 : U64))
  have hy : y.toNat < 4096 := hx
  have hbv : (u64ToI64 y).toBitVec = y.toBitVec := rfl
  have hnat : y.toNat = y.toBitVec.toNat := (UInt64.toNat_toBitVec y).symm
  have hint : (u64ToI64 y).toInt = (u64ToI64 y).toBitVec.toInt := rfl
  rw [hint, hbv, BitVec.toInt_eq_toNat_cond, ← hnat]
  have hsmall : 2 * y.toNat < 2 ^ 64 := by omega
  simp only [hsmall, ↓reduceIte]
  rfl

private theorem u64_and_4095_lt (x : U64) :
    (x &&& ((4096 : U64) - (1 : U64))).toNat < 4096 := by
  have h4095 : ((4096 : U64) - (1 : U64)).toNat = 4095 := by decide
  rw [UInt64.toNat_and, h4095]
  have : x.toNat &&& 4095 ≤ 4095 := Nat.and_le_right
  omega

private def cmNewVal (cur fu : U16) (use_max : Bool) : U16 :=
  if use_max then
    if fu > cur then fu else cur
  else
    let sum := u16ToU32 cur + u16ToU32 fu
    if sum >= u16ToU32 (65535 : U16) then (65535 : U16) else u32ToU16 sum

private def cmRowsStep (rows : Vector (Vector U16 4096) 4)
    (r col : Nat) (hr : r < 4) (hcol : col < 4096) (fu : U16) (use_max : Bool) :
    Vector (Vector U16 4096) 4 :=
  let nv := cmNewVal rows[r][col] fu use_max
  rows.set r (rows[r].set col nv hcol) hr

private theorem cmNewVal_max_ge (cur fu : U16) :
    cmNewVal cur fu true ≥ cur ∧ cmNewVal cur fu true ≥ fu := by
  unfold cmNewVal
  simp only [↓reduceIte]
  by_cases hlt : fu > cur
  · simp only [hlt, ↓reduceIte]
    exact ⟨UInt16.le_of_lt hlt, UInt16.le_refl fu⟩
  · simp only [hlt, ↓reduceIte]
    refine ⟨UInt16.le_refl cur, ?_⟩
    exact UInt16.le_iff_toNat_le.mpr (by
      have hnot : ¬(cur.toNat < fu.toNat) := fun h => hlt (UInt16.lt_iff_toNat_lt.mpr h)
      omega)

private theorem cmNewVal_add_ge (cur fu : U16) :
    cmNewVal cur fu false ≥ cur := by
  unfold cmNewVal
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hcur_lt : cur.toNat < 2 ^ 16 := by rw [← UInt16.toNat_toBitVec]; exact cur.toBitVec.isLt
  have hfu_lt : fu.toNat < 2 ^ 16 := by rw [← UInt16.toNat_toBitVec]; exact fu.toBitVec.isLt
  have hsat : (65535 : U16).toNat = 65535 := by decide
  have hsat32 : (u16ToU32 (65535 : U16)).toNat = 65535 := by decide
  have hcur32 : (u16ToU32 cur).toNat = cur.toNat := by rfl
  have hfu32 : (u16ToU32 fu).toNat = fu.toNat := by rfl
  have hsum_nat : (u16ToU32 cur + u16ToU32 fu).toNat = cur.toNat + fu.toNat := by
    rw [UInt32.toNat_add, hcur32, hfu32, Nat.mod_eq_of_lt (by omega)]
  by_cases hge : (u16ToU32 cur + u16ToU32 fu) ≥ u16ToU32 (65535 : U16)
  · simp only [hge, ↓reduceIte]
    exact UInt16.le_iff_toNat_le.mpr (by rw [hsat]; omega)
  · simp only [hge, ↓reduceIte]
    have hlt_sum : (u16ToU32 cur + u16ToU32 fu).toNat < 65535 := by
      by_cases h : (u16ToU32 cur + u16ToU32 fu).toNat < 65535
      · exact h
      · exfalso
        exact hge (UInt32.le_iff_toNat_le.mpr (by rw [hsat32]; omega))
    have hlt_sat : cur.toNat + fu.toNat < 65535 := by omega
    have hback : (u32ToU16 (u16ToU32 cur + u16ToU32 fu)).toNat = cur.toNat + fu.toNat := by
      have hu : u32ToU16 (u16ToU32 cur + u16ToU32 fu) =
          UInt16.ofNat (cur.toNat + fu.toNat) := by
        apply UInt16.toNat_inj.mp
        show ((u16ToU32 cur + u16ToU32 fu).toNat % 2 ^ 16) = (cur.toNat + fu.toNat) % 2 ^ 16
        rw [hsum_nat]
      rw [hu, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    exact UInt16.le_iff_toNat_le.mpr (by rw [hback]; omega)

private theorem cmRowsStep_get_self (rows : Vector (Vector U16 4096) 4)
    (r col : Nat) (hr : r < 4) (hcol : col < 4096) (fu : U16) (use_max : Bool) :
    (cmRowsStep rows r col hr hcol fu use_max)[r][col] = cmNewVal rows[r][col] fu use_max := by
  unfold cmRowsStep
  simp only [Vector.getElem_set_self]

private theorem cmRowsStep_get_ne_row (rows : Vector (Vector U16 4096) 4)
    (r r' col : Nat) (hr : r < 4) (hr' : r' < 4) (hcol : col < 4096)
    (hne : r ≠ r') (fu : U16) (use_max : Bool) :
    (cmRowsStep rows r col hr hcol fu use_max)[r'] = rows[r'] := by
  unfold cmRowsStep
  exact Vector.getElem_set_ne hr hr' hne

private theorem cmRowsStep_get_ne_col (rows : Vector (Vector U16 4096) 4)
    (r col col' : Nat) (hr : r < 4) (hcol : col < 4096) (hcol' : col' < 4096)
    (hne : col ≠ col') (fu : U16) (use_max : Bool) :
    (cmRowsStep rows r col hr hcol fu use_max)[r][col'] = rows[r][col'] := by
  unfold cmRowsStep
  simp only [Vector.getElem_set_self]
  exact Vector.getElem_set_ne hcol hcol' hne

private theorem cmStep_max_mk_eq (bs : Vector I64 4) (rows : Vector (Vector U16 4096) 4)
    (l1 : Vector (Vector U32 4096) 2) (hl1 : Vector OdinBool 2) (fu : U16)
    (r col : Nat) (hr : r < 4) (hcol : col < 4096) :
    (if fu > rows[r][col] then
      Result.ok (@LoopStep.cont _ (Option CMMax_Sketch)
        (bs, some (CMMax_Sketch.mk (rows.set r (rows[r].set col fu hcol) hr) l1 hl1), fu))
    else Result.ok (@LoopStep.cont _ (Option CMMax_Sketch)
      (bs, some (CMMax_Sketch.mk rows l1 hl1), fu))) =
      Result.ok (@LoopStep.cont _ (Option CMMax_Sketch)
        (bs, some (CMMax_Sketch.mk (cmRowsStep rows r col hr hcol fu true) l1 hl1), fu)) := by
  by_cases h : fu > rows[r][col]
  · simp [h, cmRowsStep, cmNewVal]
  · simp [h, cmRowsStep, cmNewVal, Vector.set_getElem_self]

private theorem cmStep_max_eq (bs : Vector I64 4) (s : CMMax_Sketch) (fu : U16)
    (r col : Nat) (hr : r < 4) (hcol : col < 4096) :
    (if fu > s.rows[r][col] then
      Result.ok (@LoopStep.cont _ (Option CMMax_Sketch)
        (bs, some { s with rows := s.rows.set r (s.rows[r].set col fu hcol) hr }, fu))
    else Result.ok (@LoopStep.cont _ (Option CMMax_Sketch) (bs, some s, fu))) =
      Result.ok (@LoopStep.cont _ (Option CMMax_Sketch)
        (bs, some { s with rows := cmRowsStep s.rows r col hr hcol fu true }, fu)) :=
  cmStep_max_mk_eq bs s.rows s.l1_rows s.has_l1_row fu r col hr hcol

private theorem cmmax_pos_eval (cm : CMMax_Sketch) (h : U64) (freq : I64) (use_max : OdinBool)
    (hpos : ¬(freq ≤ (0 : I64))) :
    let fu := cmSatU16 freq
    let b0 := cmBucket h ⟨0, by decide⟩
    let b1 := cmBucket h ⟨1, by decide⟩
    let b2 := cmBucket h ⟨2, by decide⟩
    let b3 := cmBucket h ⟨3, by decide⟩
    let r1 := cmRowsStep cm.rows 0 b0.1 (by decide) b0.2 fu use_max
    let r2 := cmRowsStep r1 1 b1.1 (by decide) b1.2 fu use_max
    let r3 := cmRowsStep r2 2 b2.1 (by decide) b2.2 fu use_max
    let r4 := cmRowsStep r3 3 b3.1 (by decide) b3.2 fu use_max
    cmmax_insert_val (some cm) h freq use_max = .ok (some { cm with rows := r4 }) := by
  have hb0 : (cmBucket h ⟨0, by decide⟩).1 = (u64ToI64 ((h >>> 48) &&& (4096 - 1))).toInt.toNat := by
    rw [u64ToI64_bucket_toInt _ (u64_and_4095_lt _)]
    unfold cmBucket
    simp only [show (48 - 16 * 0 : Nat) = 48 from rfl, show (48 : Nat).toUInt64 = 48 by decide,
      show (4095 : U64) = (4096 : U64) - 1 from by decide]
    rfl
  have hb1 : (cmBucket h ⟨1, by decide⟩).1 = (u64ToI64 ((h >>> 32) &&& (4096 - 1))).toInt.toNat := by
    rw [u64ToI64_bucket_toInt _ (u64_and_4095_lt _)]
    unfold cmBucket
    simp only [show (48 - 16 * 1 : Nat) = 32 from rfl, show (32 : Nat).toUInt64 = 32 by decide,
      show (4095 : U64) = (4096 : U64) - 1 from by decide]
    rfl
  have hb2 : (cmBucket h ⟨2, by decide⟩).1 = (u64ToI64 ((h >>> 16) &&& (4096 - 1))).toInt.toNat := by
    rw [u64ToI64_bucket_toInt _ (u64_and_4095_lt _)]
    unfold cmBucket
    simp only [show (48 - 16 * 2 : Nat) = 16 from rfl, show (16 : Nat).toUInt64 = 16 by decide,
      show (4095 : U64) = (4096 : U64) - 1 from by decide]
    rfl
  have hb3 : (cmBucket h ⟨3, by decide⟩).1 = (u64ToI64 (h &&& (4096 - 1))).toInt.toNat := by
    rw [u64ToI64_bucket_toInt _ (u64_and_4095_lt _)]
    unfold cmBucket
    have hz : (48 - 16 * 3 : Nat).toUInt64 = 0 := by decide
    have hsh0 : h >>> (0 : U64) = h := by
      apply UInt64.toNat_inj.mp
      have h0 : (0 : U64).toNat = 0 := rfl
      rw [UInt64.toNat_shiftRight, h0, Nat.mod_eq_of_lt (by omega : 0 < 64), Nat.shiftRight_zero]
    simp only [hz, hsh0, show (4095 : U64) = (4096 : U64) - 1 from by decide]
    rfl
  have hb0_nn : 0 ≤ (u64ToI64 ((h >>> 48) &&& (4096 - 1))).toInt := by
    rw [u64ToI64_bucket_toInt _ (u64_and_4095_lt _)]; omega
  have hb1_nn : 0 ≤ (u64ToI64 ((h >>> 32) &&& (4096 - 1))).toInt := by
    rw [u64ToI64_bucket_toInt _ (u64_and_4095_lt _)]; omega
  have hb2_nn : 0 ≤ (u64ToI64 ((h >>> 16) &&& (4096 - 1))).toInt := by
    rw [u64ToI64_bucket_toInt _ (u64_and_4095_lt _)]; omega
  have hb3_nn : 0 ≤ (u64ToI64 (h &&& (4096 - 1))).toInt := by
    rw [u64ToI64_bucket_toInt _ (u64_and_4095_lt _)]; omega
  have hb0_lt : (u64ToI64 ((h >>> 48) &&& (4096 - 1))).toInt.toNat < 4096 :=
    hb0 ▸ (cmBucket h ⟨0, by decide⟩).2
  have hb1_lt : (u64ToI64 ((h >>> 32) &&& (4096 - 1))).toInt.toNat < 4096 :=
    hb1 ▸ (cmBucket h ⟨1, by decide⟩).2
  have hb2_lt : (u64ToI64 ((h >>> 16) &&& (4096 - 1))).toInt.toNat < 4096 :=
    hb2 ▸ (cmBucket h ⟨2, by decide⟩).2
  have hb3_lt : (u64ToI64 (h &&& (4096 - 1))).toInt.toNat < 4096 :=
    hb3 ▸ (cmBucket h ⟨3, by decide⟩).2
  unfold cmmax_insert_val u64Shr
  have hsh48 : ¬((48 : U64).toNat ≥ 64) := by decide
  have hsh32 : ¬((32 : U64).toNat ≥ 64) := by decide
  have hsh16 : ¬((16 : U64).toNat ≥ 64) := by decide
  have hnone : (some cm).isNone = false := rfl
  have hdec : decide (freq ≤ (0 : I64)) = false := decide_eq_false hpos
  simp only [hnone, hdec, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hsh48, hsh32, hsh16,
    LeadinTheory.result_bind_ok]
  unfold rangeLoop
  have hlt04 : (0 : I64).toInt < (4 : I64).toInt := by decide
  have hrem : ((4 : I64).toInt - (0 : I64).toInt).toNat = 4 := by decide
  simp only [hlt04, ↓reduceIte, hrem]
  have h0eq : Int64.ofInt (0 : I64).toInt = (0 : I64) := rfl
  have h1eq : Int64.ofInt ((0 : I64).toInt + 1) = (1 : I64) := rfl
  have h2eq : Int64.ofInt ((0 : I64).toInt + 1 + 1) = (2 : I64) := rfl
  have h3eq : Int64.ofInt ((0 : I64).toInt + 1 + 1 + 1) = (3 : I64) := rfl
  have hfu_eq : (if freq ≥ u16ToI64 (65535 : U16) then (65535 : U16) else i64ToU16 freq) = cmSatU16 freq := rfl
  simp only [hfu_eq]
  have hvs0 : ∀ (a0 a1 a2 a3 : I64), (#v[a0, a1, a2, a3] : Vector I64 4)[0] = a0 := fun _ _ _ _ => rfl
  have hvs1 : ∀ (a0 a1 a2 a3 : I64), (#v[a0, a1, a2, a3] : Vector I64 4)[1] = a1 := fun _ _ _ _ => rfl
  have hvs2 : ∀ (a0 a1 a2 a3 : I64), (#v[a0, a1, a2, a3] : Vector I64 4)[2] = a2 := fun _ _ _ _ => rfl
  have hvs3 : ∀ (a0 a1 a2 a3 : I64), (#v[a0, a1, a2, a3] : Vector I64 4)[3] = a3 := fun _ _ _ _ => rfl
  have hi0 : (0 : I64).toInt.toNat = 0 := rfl
  have hi1 : (1 : I64).toInt.toNat = 1 := rfl
  have hi2 : (2 : I64).toInt.toNat = 2 := rfl
  have hi3 : (3 : I64).toInt.toNat = 3 := rfl
  have h_r0 := @LeadinTheory.fixedGetI64_of_lt (Vector U16 4096) 4
  have h_r0s := @LeadinTheory.fixedSetI64_of_lt (Vector U16 4096) 4
  have h_bs_get := @LeadinTheory.fixedGetI64_of_lt I64 4
  have h_c := @LeadinTheory.fixedGetI64_of_lt U16 4096
  have h_cs := @LeadinTheory.fixedSetI64_of_lt U16 4096
  cases use_max
  · simp only [rangeLoopNat, h0eq, h1eq, h2eq, h3eq, Bool.false_eq_true, ↓reduceIte, derefMut,
      LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
      h_r0 _ (0 : I64) (by decide) (by decide),
      h_r0 _ (1 : I64) (by decide) (by decide),
      h_r0 _ (2 : I64) (by decide) (by decide),
      h_r0 _ (3 : I64) (by decide) (by decide),
      h_bs_get _ (0 : I64) (by decide) (by decide),
      h_bs_get _ (1 : I64) (by decide) (by decide),
      h_bs_get _ (2 : I64) (by decide) (by decide),
      h_bs_get _ (3 : I64) (by decide) (by decide),
      hi0, hi1, hi2, hi3, hvs0, hvs1, hvs2, hvs3,
      h_c _ _ hb0_nn hb0_lt, h_cs _ _ _ hb0_nn hb0_lt,
      h_c _ _ hb1_nn hb1_lt, h_cs _ _ _ hb1_nn hb1_lt,
      h_c _ _ hb2_nn hb2_lt, h_cs _ _ _ hb2_nn hb2_lt,
      h_c _ _ hb3_nn hb3_lt, h_cs _ _ _ hb3_nn hb3_lt,
      h_r0s _ (0 : I64) _ (by decide) (by decide),
      h_r0s _ (1 : I64) _ (by decide) (by decide),
      h_r0s _ (2 : I64) _ (by decide) (by decide),
      h_r0s _ (3 : I64) _ (by decide) (by decide)]
    simp only [hb0, hb1, hb2, hb3, cmRowsStep, cmNewVal, Bool.false_eq_true, ↓reduceIte]
  · simp only [rangeLoopNat, h0eq, h1eq, h2eq, h3eq, ↓reduceIte, derefMut,
      LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
      h_r0 _ (0 : I64) (by decide) (by decide),
      h_r0 _ (1 : I64) (by decide) (by decide),
      h_r0 _ (2 : I64) (by decide) (by decide),
      h_r0 _ (3 : I64) (by decide) (by decide),
      h_bs_get _ (0 : I64) (by decide) (by decide),
      h_bs_get _ (1 : I64) (by decide) (by decide),
      h_bs_get _ (2 : I64) (by decide) (by decide),
      h_bs_get _ (3 : I64) (by decide) (by decide),
      hi0, hi1, hi2, hi3, hvs0, hvs1, hvs2, hvs3,
      h_c _ _ hb0_nn hb0_lt, h_cs _ _ _ hb0_nn hb0_lt,
      h_c _ _ hb1_nn hb1_lt, h_cs _ _ _ hb1_nn hb1_lt,
      h_c _ _ hb2_nn hb2_lt, h_cs _ _ _ hb2_nn hb2_lt,
      h_c _ _ hb3_nn hb3_lt, h_cs _ _ _ hb3_nn hb3_lt,
      h_r0s _ (0 : I64) _ (by decide) (by decide),
      h_r0s _ (1 : I64) _ (by decide) (by decide),
      h_r0s _ (2 : I64) _ (by decide) (by decide),
      h_r0s _ (3 : I64) _ (by decide) (by decide),
      cmStep_max_eq, cmStep_max_mk_eq]
    simp only [hb0, hb1, hb2, hb3]

theorem cmmax_insert_val_nil (h : U64) (freq : I64) (use_max : OdinBool) :
    cmmax_insert_val none h freq use_max = .ok none := by
  unfold cmmax_insert_val
  rfl

theorem cmmax_insert_val_nonpos (cm : CMMax_Sketch) (h : U64) (freq : I64) (use_max : OdinBool)
    (hle : freq ≤ 0) :
    cmmax_insert_val (some cm) h freq use_max = .ok (some cm) := by
  unfold cmmax_insert_val
  simp [hle]

private theorem fin4_cases (r : Fin 4) :
    r = ⟨0, by decide⟩ ∨ r = ⟨1, by decide⟩ ∨ r = ⟨2, by decide⟩ ∨ r = ⟨3, by decide⟩ := by
  rcases r with ⟨rn, hrn⟩
  rcases rn with _ | _ | _ | _ | _
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · omega

theorem cmmax_insert_val_no_ub (cm : Option CMMax_Sketch) (h : U64) (freq : I64) (use_max : OdinBool) :
    ∃ cm' : Option CMMax_Sketch, cmmax_insert_val cm h freq use_max = .ok cm' := by
  cases cm with
  | none => exact ⟨none, cmmax_insert_val_nil h freq use_max⟩
  | some cm0 =>
    by_cases hle : freq ≤ 0
    · exact ⟨some cm0, cmmax_insert_val_nonpos cm0 h freq use_max hle⟩
    · exact ⟨_, cmmax_pos_eval cm0 h freq use_max hle⟩

theorem cmmax_insert_val_max_ge (cm cm' : CMMax_Sketch) (h : U64) (freq : I64)
    (hpos : freq > 0)
    (hins : cmmax_insert_val (some cm) h freq true = .ok (some cm')) :
    ∀ r : Fin 4,
      cmRowGet cm' r (cmBucket h r) ≥ cmRowGet cm r (cmBucket h r) ∧
      cmRowGet cm' r (cmBucket h r) ≥ cmSatU16 freq := by
  have hnot : ¬(freq ≤ (0 : I64)) := fun hle => by
    have h1 := Int64.lt_iff_toInt_lt.mp hpos
    have h2 := Int64.le_iff_toInt_le.mp hle
    omega
  have hev := cmmax_pos_eval cm h freq true hnot
  rw [hins] at hev
  cases hev
  intro r
  unfold cmRowGet
  rcases fin4_cases r with rfl | rfl | rfl | rfl <;> dsimp only
  · rw [cmRowsStep_get_ne_row _ 3 0 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_ne_row _ 2 0 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_ne_row _ 1 0 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_self]
    exact cmNewVal_max_ge _ _
  · rw [cmRowsStep_get_ne_row _ 3 1 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_ne_row _ 2 1 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_self,
      cmRowsStep_get_ne_row _ 0 1 _ (by decide) (by decide) _ (by decide)]
    exact cmNewVal_max_ge _ _
  · rw [cmRowsStep_get_ne_row _ 3 2 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_self,
      cmRowsStep_get_ne_row _ 1 2 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_ne_row _ 0 2 _ (by decide) (by decide) _ (by decide)]
    exact cmNewVal_max_ge _ _
  · rw [cmRowsStep_get_self,
      cmRowsStep_get_ne_row _ 2 3 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_ne_row _ 1 3 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_ne_row _ 0 3 _ (by decide) (by decide) _ (by decide)]
    exact cmNewVal_max_ge _ _

theorem cmmax_insert_val_add_ge (cm cm' : CMMax_Sketch) (h : U64) (freq : I64)
    (hpos : freq > 0)
    (hins : cmmax_insert_val (some cm) h freq false = .ok (some cm')) :
    ∀ r : Fin 4,
      cmRowGet cm' r (cmBucket h r) ≥ cmRowGet cm r (cmBucket h r) := by
  have hnot : ¬(freq ≤ (0 : I64)) := fun hle => by
    have h1 := Int64.lt_iff_toInt_lt.mp hpos
    have h2 := Int64.le_iff_toInt_le.mp hle
    omega
  have hev := cmmax_pos_eval cm h freq false hnot
  rw [hins] at hev
  cases hev
  intro r
  unfold cmRowGet
  rcases fin4_cases r with rfl | rfl | rfl | rfl <;> dsimp only
  · rw [cmRowsStep_get_ne_row _ 3 0 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_ne_row _ 2 0 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_ne_row _ 1 0 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_self]
    exact cmNewVal_add_ge _ _
  · rw [cmRowsStep_get_ne_row _ 3 1 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_ne_row _ 2 1 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_self,
      cmRowsStep_get_ne_row _ 0 1 _ (by decide) (by decide) _ (by decide)]
    exact cmNewVal_add_ge _ _
  · rw [cmRowsStep_get_ne_row _ 3 2 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_self,
      cmRowsStep_get_ne_row _ 1 2 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_ne_row _ 0 2 _ (by decide) (by decide) _ (by decide)]
    exact cmNewVal_add_ge _ _
  · rw [cmRowsStep_get_self,
      cmRowsStep_get_ne_row _ 2 3 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_ne_row _ 1 3 _ (by decide) (by decide) _ (by decide),
      cmRowsStep_get_ne_row _ 0 3 _ (by decide) (by decide) _ (by decide)]
    exact cmNewVal_add_ge _ _

theorem cmmax_insert_val_preserves_other_buckets (cm cm' : CMMax_Sketch) (h : U64)
    (freq : I64) (use_max : OdinBool)
    (hins : cmmax_insert_val (some cm) h freq use_max = .ok (some cm')) :
    ∀ (r : Fin 4) (c : Fin 4096), c ≠ cmBucket h r → cmRowGet cm' r c = cmRowGet cm r c := by
  intro r c hne
  by_cases hle : freq ≤ 0
  · have hev := cmmax_insert_val_nonpos cm h freq use_max hle
    rw [hins] at hev
    cases hev
    rfl
  · have hev := cmmax_pos_eval cm h freq use_max hle
    rw [hins] at hev
    cases hev
    unfold cmRowGet
    rcases c with ⟨cn, hcn⟩
    rcases fin4_cases r with rfl | rfl | rfl | rfl <;> dsimp only
    · have hcne : (cmBucket h ⟨0, by decide⟩).1 ≠ cn := fun he => hne (Fin.ext he.symm)
      rw [cmRowsStep_get_ne_row _ 3 0 _ (by decide) (by decide) _ (by decide),
        cmRowsStep_get_ne_row _ 2 0 _ (by decide) (by decide) _ (by decide),
        cmRowsStep_get_ne_row _ 1 0 _ (by decide) (by decide) _ (by decide),
        cmRowsStep_get_ne_col _ 0 _ cn (by decide) _ hcn hcne]
    · have hcne : (cmBucket h ⟨1, by decide⟩).1 ≠ cn := fun he => hne (Fin.ext he.symm)
      rw [cmRowsStep_get_ne_row _ 3 1 _ (by decide) (by decide) _ (by decide),
        cmRowsStep_get_ne_row _ 2 1 _ (by decide) (by decide) _ (by decide),
        cmRowsStep_get_ne_col _ 1 _ cn (by decide) _ hcn hcne,
        cmRowsStep_get_ne_row _ 0 1 _ (by decide) (by decide) _ (by decide)]
    · have hcne : (cmBucket h ⟨2, by decide⟩).1 ≠ cn := fun he => hne (Fin.ext he.symm)
      rw [cmRowsStep_get_ne_row _ 3 2 _ (by decide) (by decide) _ (by decide),
        cmRowsStep_get_ne_col _ 2 _ cn (by decide) _ hcn hcne,
        cmRowsStep_get_ne_row _ 1 2 _ (by decide) (by decide) _ (by decide),
        cmRowsStep_get_ne_row _ 0 2 _ (by decide) (by decide) _ (by decide)]
    · have hcne : (cmBucket h ⟨3, by decide⟩).1 ≠ cn := fun he => hne (Fin.ext he.symm)
      rw [cmRowsStep_get_ne_col _ 3 _ cn (by decide) _ hcn hcne,
        cmRowsStep_get_ne_row _ 2 3 _ (by decide) (by decide) _ (by decide),
        cmRowsStep_get_ne_row _ 1 3 _ (by decide) (by decide) _ (by decide),
        cmRowsStep_get_ne_row _ 0 3 _ (by decide) (by decide) _ (by decide)]

end TinyQueryVerified.Stage3.CMMaxProof