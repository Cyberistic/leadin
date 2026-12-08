import TinyQueryVerified.Stage2.LikeMatchCaptured
import TinyQueryVerified.Stage2.LikeMatchSpec
import LeadinTheory

namespace TinyQueryVerified.Stage2.LikeMatchProof

open LeadinTrusted
open TinyQueryVerified.Stage2.LikeMatchCaptured
open TinyQueryVerified.Stage2.LikeMatchSpec

private theorem int64_add_one_toInt {x : I64} (hlo : -1 ≤ x.toInt) (hhi : x.toInt ≤ 2 ^ 30) :
    (x + 1).toInt = x.toInt + 1 := by
  have h1 : (1 : I64).toInt = 1 := rfl
  have hadd : x + 1 = Int64.ofInt (x.toInt + 1) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_add, h1]
    have hlo' : -2 ^ 63 ≤ x.toInt + 1 := by omega
    have hhi' : x.toInt + 1 < 2 ^ 63 := by omega
    have hmod : (Int64.ofInt (x.toInt + 1)).toInt = x.toInt + 1 :=
      Int64.toInt_ofInt_of_le hlo' hhi'
    simpa [Int64.toInt_ofInt] using hmod.symm
  rw [hadd, Int64.toInt_ofInt_of_le (by omega) (by omega)]

private theorem sliceGet_of_lt {s : OdinString} {i : I64} (hlo : 0 ≤ i.toInt) (hlt : i.toInt < s.size) :
    sliceGet s i = .ok s[i.toInt.toNat] := by
  unfold sliceGet
  have hnn : ¬(i.toInt < 0) := Int.not_lt.mpr hlo
  have hilt : i.toInt.toNat < s.size := by omega
  simp only [hnn, ↓reduceDIte, hilt]

private theorem ascii_fold_no_ub (c : U8) : ∃ v : U8, ascii_fold c = .ok v := by
  unfold ascii_fold
  by_cases h : (c ≥ 65 && c ≤ 90) = true <;> simp [h]

private def outerPotential (plen slen : Nat) (s_star si pi : I64) : Nat :=
  (slen - s_star.toInt.toNat) * ((slen + 1) * (plen + 1) + 1) +
  (slen - si.toInt.toNat) * (plen + 1) + (plen - pi.toInt.toNat)

private def outerInv (pattern s : OdinString) (plen slen : I64)
    (st : I64 × I64 × I64 × I64 × I64 × I64) (n : Nat) : Prop :=
  let (p_star, pi, plen', s_star, si, slen') := st
  plen' = plen ∧ slen' = slen ∧
  plen.toInt = pattern.size ∧ slen.toInt = s.size ∧
  0 ≤ plen.toInt ∧ plen.toInt ≤ likeMatchMaxLen ∧
  0 ≤ slen.toInt ∧ slen.toInt ≤ likeMatchMaxLen ∧
  0 ≤ pi.toInt ∧ pi.toInt ≤ plen.toInt ∧
  0 ≤ si.toInt ∧ si.toInt ≤ slen.toInt ∧
  -1 ≤ p_star.toInt ∧ p_star.toInt ≤ plen.toInt ∧
  0 ≤ s_star.toInt ∧ s_star.toInt ≤ si.toInt ∧
  (0 ≤ p_star.toInt → p_star.toInt < plen.toInt) ∧
  n = outerPotential pattern.size s.size s_star si pi

private theorem outerPotential_lt_fuel {pattern s : OdinString}
    {plen slen s_star si pi : I64} {fuel : Nat}
    (hfuel : likeMatchFuelBound pattern s ≤ fuel) :
    outerPotential pattern.size s.size s_star si pi + 1 ≤ fuel := by
  unfold outerPotential likeMatchFuelBound at *
  have h1 : s.size - s_star.toInt.toNat ≤ s.size := Nat.sub_le _ _
  have h2 : s.size - si.toInt.toNat ≤ s.size := Nat.sub_le _ _
  have h3 : pattern.size - pi.toInt.toNat ≤ pattern.size := Nat.sub_le _ _
  have hmul : (s.size - s_star.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) ≤
      s.size * ((s.size + 1) * (pattern.size + 1) + 1) :=
    Nat.mul_le_mul_right _ h1
  have hmul2 : (s.size - si.toInt.toNat) * (pattern.size + 1) ≤ s.size * (pattern.size + 1) :=
    Nat.mul_le_mul_right _ h2
  have hle1 : s.size * ((s.size + 1) * (pattern.size + 1) + 1) ≤
      s.size * ((s.size + 1) * (pattern.size + 1) + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hle2 : s.size * (pattern.size + 1) ≤ (s.size + 1) * (pattern.size + 1) + 2 := by
    have : s.size * (pattern.size + 1) ≤ (s.size + 1) * (pattern.size + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega
  have hdist : (s.size + 1) * ((s.size + 1) * (pattern.size + 1) + 2) =
      s.size * ((s.size + 1) * (pattern.size + 1) + 2) + ((s.size + 1) * (pattern.size + 1) + 2) :=
    Nat.succ_mul _ _
  omega

private abbrev PctState := I64 × U8 × I64 × I64 × I64 × I64 × I64
private abbrev SeekState := U8 × U8 × I64 × I64 × I64 × I64 × I64 × I64
private abbrev OuterState := I64 × I64 × I64 × I64 × I64 × I64

private theorem pctLoop_post (pattern : OdinString) (fuel : Nat)
    (p_star : I64) (pc : U8) (pi0 plen s_star si slen : I64)
    (hplen : plen.toInt = pattern.size) (hmaxp : pattern.size ≤ likeMatchMaxLen)
    (hpi0 : 0 ≤ pi0.toInt) (hpi_le : pi0.toInt ≤ plen.toInt)
    (hfuel : pattern.size + 1 ≤ fuel) :
    ∃ out : LoopOut PctState OdinBool,
      whileLoop fuel
        (fun (st : PctState) => do
          let (_, _, st_pi, st_plen, _, _, _) := st
          pure (← (if st_pi < st_plen then do pure ((← sliceGet pattern st_pi) == 37) else pure false)))
        (fun (st : PctState) => do
          let (st_p_star, st_pc, st_pi, st_plen, st_s_star, st_si, st_slen) := st
          return (LoopStep.cont (st_p_star, st_pc, st_pi + 1, st_plen, st_s_star, st_si, st_slen) :
            LoopStep PctState OdinBool))
        (p_star, pc, pi0, plen, s_star, si, slen) = .ok out ∧
      (∀ st', out = .done st' →
        let (p_star', _, pi', plen', s_star', si', slen') := st'
        p_star' = p_star ∧ plen' = plen ∧ s_star' = s_star ∧ si' = si ∧ slen' = slen ∧
        pi0.toInt ≤ pi'.toInt ∧ pi'.toInt ≤ plen.toInt) := by
  let inv1 : PctState → Nat → Prop := fun st n =>
    let (p_star', _, pi', plen', s_star', si', slen') := st
    p_star' = p_star ∧ plen' = plen ∧ s_star' = s_star ∧ si' = si ∧ slen' = slen ∧
    pi0.toInt ≤ pi'.toInt ∧ pi'.toInt ≤ plen.toInt ∧ n = (plen.toInt - pi'.toInt).toNat
  have hinv0 : inv1 (p_star, pc, pi0, plen, s_star, si, slen) (plen.toInt - pi0.toInt).toNat :=
    ⟨rfl, rfl, rfl, rfl, rfl, Int.le_refl _, hpi_le, rfl⟩
  have hbound : (plen.toInt - pi0.toInt).toNat + 1 ≤ fuel := by omega
  obtain ⟨out, hout, hdone⟩ := LeadinTheory.whileLoop_post inv1 fuel
    (p_star, pc, pi0, plen, s_star, si, slen) (plen.toInt - pi0.toInt).toNat
    (fun (st : PctState) => do
      let (_, _, st_pi, st_plen, _, _, _) := st
      pure (← (if st_pi < st_plen then do pure ((← sliceGet pattern st_pi) == 37) else pure false)))
    (fun (st : PctState) => do
      let (st_p_star, st_pc, st_pi, st_plen, st_s_star, st_si, st_slen) := st
      return (LoopStep.cont (st_p_star, st_pc, st_pi + 1, st_plen, st_s_star, st_si, st_slen) :
        LoopStep PctState OdinBool))
    hinv0 hbound
    (fun st n inv_h => by
      rcases st with ⟨p_star', pc', pi', plen', s_star', si', slen'⟩
      obtain ⟨_, hpl, _, _, _, hlo, hhi, _⟩ := inv_h
      subst plen'
      by_cases hlt : pi' < plen
      · have hlti : pi'.toInt < pattern.size := by
          have := Int64.lt_iff_toInt_lt.mp hlt; omega
        have hget := sliceGet_of_lt (s := pattern) (i := pi') (by omega) hlti
        simp only [hlt, ↓reduceIte, hget, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
        exact ⟨_, rfl⟩
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, LeadinTheory.result_pure_eq]
        exact ⟨_, rfl⟩)
    (fun st n inv_h hcond => by
      rcases st with ⟨p_star', pc', pi', plen', s_star', si', slen'⟩
      obtain ⟨hp, hpl, hss, hsi, hsl, hlo, hhi, hn⟩ := inv_h
      subst plen'
      by_cases hlt : pi' < plen
      · have hlti : pi'.toInt < plen.toInt := Int64.lt_iff_toInt_lt.mp hlt
        have hmax : plen.toInt ≤ 2 ^ 30 := by unfold likeMatchMaxLen at hmaxp; omega
        have hadd := int64_add_one_toInt (x := pi') (by omega) (by omega)
        refine ⟨.cont _, rfl, ?_, fun _ h => by cases h⟩
        intro s' hs
        cases hs
        refine ⟨(plen.toInt - (pi' + 1).toInt).toNat, by omega,
          hp, rfl, hss, hsi, hsl, by omega, by omega, rfl⟩
      · simp [hlt] at hcond)
  refine ⟨out, hout, ?_⟩
  intro st' hst'
  obtain ⟨n', ⟨hp, hpl, hss, hsi, hsl, hlo, hhi, _⟩, _⟩ := hdone st' hst'
  exact ⟨hp, hpl, hss, hsi, hsl, hlo, hhi⟩

private theorem seekLoop_post (s : OdinString) (fuel : Nat)
    (fc ff : U8) (p_star pi plen s_star0 si slen : I64)
    (hslen : slen.toInt = s.size) (hmaxs : s.size ≤ likeMatchMaxLen)
    (hss0 : 0 ≤ s_star0.toInt) (hss_le : s_star0.toInt ≤ slen.toInt)
    (hfuel : s.size + 1 ≤ fuel) :
    ∃ out : LoopOut SeekState OdinBool,
      whileLoop fuel
        (fun (st : SeekState) => do
          let (_, st_ff, _, _, _, st_s_star, _, st_slen) := st
          pure (← (if st_s_star < st_slen then do pure ((← ascii_fold (← sliceGet s st_s_star)) != st_ff) else pure false)))
        (fun (st : SeekState) => do
          let (st_fc, st_ff, st_p_star, st_pi, st_plen, st_s_star, st_si, st_slen) := st
          return (LoopStep.cont (st_fc, st_ff, st_p_star, st_pi, st_plen, st_s_star + 1, st_si, st_slen) :
            LoopStep SeekState OdinBool))
        (fc, ff, p_star, pi, plen, s_star0, si, slen) = .ok out ∧
      (∀ st', out = .done st' →
        let (_, _, p_star', pi', plen', s_star', si', slen') := st'
        p_star' = p_star ∧ pi' = pi ∧ plen' = plen ∧ si' = si ∧ slen' = slen ∧
        s_star0.toInt ≤ s_star'.toInt ∧ s_star'.toInt ≤ slen.toInt) := by
  let inv2 : SeekState → Nat → Prop := fun st n =>
    let (_, _, p_star', pi', plen', s_star', si', slen') := st
    p_star' = p_star ∧ pi' = pi ∧ plen' = plen ∧ si' = si ∧ slen' = slen ∧
    s_star0.toInt ≤ s_star'.toInt ∧ s_star'.toInt ≤ slen.toInt ∧ n = (slen.toInt - s_star'.toInt).toNat
  have hinv0 : inv2 (fc, ff, p_star, pi, plen, s_star0, si, slen) (slen.toInt - s_star0.toInt).toNat :=
    ⟨rfl, rfl, rfl, rfl, rfl, Int.le_refl _, hss_le, rfl⟩
  have hbound : (slen.toInt - s_star0.toInt).toNat + 1 ≤ fuel := by omega
  obtain ⟨out, hout, hdone⟩ := LeadinTheory.whileLoop_post inv2 fuel
    (fc, ff, p_star, pi, plen, s_star0, si, slen) (slen.toInt - s_star0.toInt).toNat
    (fun (st : SeekState) => do
      let (_, st_ff, _, _, _, st_s_star, _, st_slen) := st
      pure (← (if st_s_star < st_slen then do pure ((← ascii_fold (← sliceGet s st_s_star)) != st_ff) else pure false)))
    (fun (st : SeekState) => do
      let (st_fc, st_ff, st_p_star, st_pi, st_plen, st_s_star, st_si, st_slen) := st
      return (LoopStep.cont (st_fc, st_ff, st_p_star, st_pi, st_plen, st_s_star + 1, st_si, st_slen) :
        LoopStep SeekState OdinBool))
    hinv0 hbound
    (fun st n inv_h => by
      rcases st with ⟨fc', ff', p_star', pi', plen', s_star', si', slen'⟩
      obtain ⟨_, _, _, _, hsl, hlo, hhi, _⟩ := inv_h
      subst slen'
      by_cases hlt : s_star' < slen
      · have hlti : s_star'.toInt < s.size := by
          have := Int64.lt_iff_toInt_lt.mp hlt; omega
        have hget := sliceGet_of_lt (s := s) (i := s_star') (by omega) hlti
        obtain ⟨fv, hfv⟩ := ascii_fold_no_ub s[s_star'.toInt.toNat]
        simp only [hlt, ↓reduceIte, hget, LeadinTheory.result_bind_ok, hfv, LeadinTheory.result_pure_eq]
        exact ⟨_, rfl⟩
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, LeadinTheory.result_pure_eq]
        exact ⟨_, rfl⟩)
    (fun st n inv_h hcond => by
      rcases st with ⟨fc', ff', p_star', pi', plen', s_star', si', slen'⟩
      obtain ⟨hp, hpi, hpl, hsi, hsl, hlo, hhi, hn⟩ := inv_h
      subst slen'
      by_cases hlt : s_star' < slen
      · have hlti : s_star'.toInt < slen.toInt := Int64.lt_iff_toInt_lt.mp hlt
        have hmax : slen.toInt ≤ 2 ^ 30 := by unfold likeMatchMaxLen at hmaxs; omega
        have hadd := int64_add_one_toInt (x := s_star') (by omega) (by omega)
        refine ⟨.cont _, rfl, ?_, fun _ h => by cases h⟩
        intro s' hs
        cases hs
        refine ⟨(slen.toInt - (s_star' + 1).toInt).toNat, by omega,
          hp, hpi, hpl, hsi, rfl, by omega, by omega, rfl⟩
      · simp [hlt] at hcond)
  refine ⟨out, hout, ?_⟩
  intro st' hst'
  obtain ⟨n', ⟨hp, hpi, hpl, hsi, hsl, hlo, hhi, _⟩, _⟩ := hdone st' hst'
  exact ⟨hp, hpi, hpl, hsi, hsl, hlo, hhi⟩

private theorem trailLoop_post (pattern : OdinString) (fuel : Nat)
    (p0 pi0 plen s_star0 si0 slen : I64)
    (hplen : plen.toInt = pattern.size) (hmaxp : pattern.size ≤ likeMatchMaxLen)
    (hpi0 : 0 ≤ pi0.toInt) (hpi_le : pi0.toInt ≤ plen.toInt)
    (hfuel : pattern.size + 1 ≤ fuel) :
    ∃ out : LoopOut OuterState OdinBool,
      whileLoop fuel
        (fun (st : OuterState) => do
          let (_, st_pi, st_plen, _, _, _) := st
          pure (← (if st_pi < st_plen then do pure ((← sliceGet pattern st_pi) == 37) else pure false)))
        (fun (st : OuterState) => do
          let (st_p_star, st_pi, st_plen, st_s_star, st_si, st_slen) := st
          return (LoopStep.cont (st_p_star, st_pi + 1, st_plen, st_s_star, st_si, st_slen) :
            LoopStep OuterState OdinBool))
        (p0, pi0, plen, s_star0, si0, slen) = .ok out := by
  let inv3 : OuterState → Nat → Prop := fun st n =>
    let (_, pi', plen', _, _, _) := st
    plen' = plen ∧ 0 ≤ pi'.toInt ∧ pi'.toInt ≤ plen.toInt ∧ n = (plen.toInt - pi'.toInt).toNat
  have hinv3 : inv3 (p0, pi0, plen, s_star0, si0, slen) (plen.toInt - pi0.toInt).toNat :=
    ⟨rfl, hpi0, hpi_le, rfl⟩
  have hbound3 : (plen.toInt - pi0.toInt).toNat + 1 ≤ fuel := by omega
  obtain ⟨out, hout, _⟩ := LeadinTheory.whileLoop_post inv3 fuel
    (p0, pi0, plen, s_star0, si0, slen) (plen.toInt - pi0.toInt).toNat
    (fun (st : OuterState) => do
      let (_, st_pi, st_plen, _, _, _) := st
      pure (← (if st_pi < st_plen then do pure ((← sliceGet pattern st_pi) == 37) else pure false)))
    (fun (st : OuterState) => do
      let (st_p_star, st_pi, st_plen, st_s_star, st_si, st_slen) := st
      return (LoopStep.cont (st_p_star, st_pi + 1, st_plen, st_s_star, st_si, st_slen) :
        LoopStep OuterState OdinBool))
    hinv3 hbound3
    (fun st n inv_h => by
      rcases st with ⟨p_star', pi', plen', s_star', si', slen'⟩
      obtain ⟨hpl3, hlo3, hhi3, _⟩ := inv_h
      subst plen'
      by_cases hlt3 : pi' < plen
      · have hlti3 : pi'.toInt < pattern.size := by
          have := Int64.lt_iff_toInt_lt.mp hlt3; omega
        have hget3 := sliceGet_of_lt (s := pattern) (i := pi') hlo3 hlti3
        simp only [hlt3, ↓reduceIte, hget3, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
        exact ⟨_, rfl⟩
      · simp only [hlt3, Bool.false_eq_true, ↓reduceIte, LeadinTheory.result_pure_eq]
        exact ⟨_, rfl⟩)
    (fun st n inv_h hcond3 => by
      rcases st with ⟨p_star', pi', plen', s_star', si', slen'⟩
      obtain ⟨hpl3, hlo3, hhi3, hn3⟩ := inv_h
      subst plen'
      by_cases hlt3 : pi' < plen
      · have hlti3 : pi'.toInt < plen.toInt := Int64.lt_iff_toInt_lt.mp hlt3
        have hmax_p' : plen.toInt ≤ 2 ^ 30 := by unfold likeMatchMaxLen at hmaxp; omega
        have hadd3 := int64_add_one_toInt (x := pi') (by omega) (by omega)
        refine ⟨.cont _, rfl, ?_, fun _ h => by cases h⟩
        intro s' hs'
        cases hs'
        refine ⟨(plen.toInt - (pi' + 1).toInt).toNat, by omega, rfl, by omega, by omega, rfl⟩
      · simp [hlt3] at hcond3)
  exact ⟨out, hout⟩

theorem like_match_no_ub (fuel : Nat) (pattern s : OdinString)
    (hpat : pattern.size ≤ likeMatchMaxLen)
    (hs : s.size ≤ likeMatchMaxLen)
    (hfuel : likeMatchFuelBound pattern s ≤ fuel) :
    ∃ b : OdinBool, like_match fuel pattern s = .ok b := by
  unfold like_match sliceLen
  have hmax : i64MaxInt = 2 ^ 63 - 1 := rfl
  have hmax_p : likeMatchMaxLen = 2 ^ 30 := rfl
  have hnot_p : ¬(i64MaxInt < (pattern.size : Int)) := by omega
  have hnot_s : ¬(i64MaxInt < (s.size : Int)) := by omega
  simp only [hnot_p, hnot_s, ↓reduceIte, LeadinTheory.result_bind_ok]
  let plen := Int64.ofInt pattern.size
  let slen := Int64.ofInt s.size
  have hplen_eq : plen.toInt = pattern.size := Int64.toInt_ofInt_of_le (by omega) (by omega)
  have hslen_eq : slen.toInt = s.size := Int64.toInt_ofInt_of_le (by omega) (by omega)
  have hinv0 : outerInv pattern s plen slen (-1, 0, plen, 0, 0, slen)
      (outerPotential pattern.size s.size 0 0 0) := by
    have hm1 : (-1 : I64).toInt = -1 := rfl
    have h0 : (0 : I64).toInt = 0 := rfl
    refine ⟨rfl, rfl, hplen_eq, hslen_eq, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
      fun h => by omega, ?_⟩
    unfold outerPotential
    simp [h0]
  have hfuel_outer : outerPotential pattern.size s.size 0 0 0 + 1 ≤ fuel :=
    @outerPotential_lt_fuel pattern s plen slen 0 0 0 fuel hfuel
  have hfuel_pct : pattern.size + 1 ≤ fuel := by
    unfold likeMatchFuelBound at hfuel; omega
  have hfuel_seek : s.size + 1 ≤ fuel := by
    unfold likeMatchFuelBound at hfuel
    have hmul : s.size + 1 ≤ (s.size + 1) * ((s.size + 1) * (pattern.size + 1) + 2) :=
      Nat.le_mul_of_pos_right _ (by omega)
    omega
  refine LeadinTheory.whileLoop_bind_post (outerInv pattern s plen slen)
    fuel (-1, 0, plen, 0, 0, slen) (outerPotential pattern.size s.size 0 0 0)
    _ _ _ hinv0 hfuel_outer (fun _ _ _ => ⟨_, rfl⟩) ?_ (fun _ => ⟨_, rfl⟩) ?_
  ·
      intro st n hinv hcond
      rcases st with ⟨p_star, pi, plen', s_star, si, slen'⟩
      obtain ⟨hpl, hsl, hpeq, hseq, hp0, hpmax, hs0, hsmax, hpi0, hpile, hsi0, hsile, hpst0, hpstle, hss0, hsssi, hpstlt, hn⟩ := hinv
      subst plen'; subst slen'
      have hsilt : si.toInt < s.size := by
        have : si < slen := by simpa using hcond
        have := Int64.lt_iff_toInt_lt.mp this
        omega
      have hsi_add := int64_add_one_toInt (x := si) (by omega) (by omega)
      by_cases hpi_lt : pi < plen
      · have hpilt : pi.toInt < pattern.size := by
          have := Int64.lt_iff_toInt_lt.mp hpi_lt; omega
        have hget_p := sliceGet_of_lt (s := pattern) (i := pi) hpi0 hpilt
        simp only [hpi_lt, ↓reduceIte, hget_p, LeadinTheory.result_bind_ok]
        generalize hpc_def : pattern[pi.toInt.toNat] = pc
        by_cases hpc37 : pc == 37
        · simp only [hpc37, ↓reduceIte]
          have hpi_add : (pi + 1).toInt = pi.toInt + 1 := int64_add_one_toInt (by omega) (by omega)
          obtain ⟨pct_out, hpct_eq, hpct_done⟩ := pctLoop_post pattern fuel p_star pc pi plen s_star si slen
            hpeq hpat hpi0 hpile hfuel_pct
          cases pct_out with
          | ret r =>
            simp only [hpct_eq, LeadinTheory.result_bind_ok]
            exact ⟨.ret r, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
          | done st1 =>
            simp only [hpct_eq, LeadinTheory.result_bind_ok]
            rcases st1 with ⟨p1, pc1, pi1, plen1, s_star1, si1, slen1⟩
            obtain ⟨_, hpl1, hss1, hsi1, hsl1, hpi_ge1, hpi_le1⟩ := hpct_done _ rfl
            subst plen1; subst s_star1; subst si1; subst slen1
            have hpi_strict : pi.toInt < pi1.toInt := by
              by_cases hle : pi1.toInt ≤ pi.toInt
              · exfalso
                have heq : pi1 = pi := Int64.toInt_inj.mp (by omega)
                subst pi1
                obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
                have hpct_unfold := hpct_eq
                rw [hf'] at hpct_unfold
                unfold whileLoop at hpct_unfold
                simp only [hpi_lt, ↓reduceIte, hget_p, hpc_def, hpc37, LeadinTheory.result_bind_ok,
                  LeadinTheory.result_pure_eq, Bool.not_true, Bool.false_eq_true] at hpct_unfold
                obtain ⟨pct_out2, hpct2, hpct_done2⟩ := pctLoop_post pattern f' p_star pc (pi + 1) plen s_star si slen
                  hpeq hpat (by omega) (by omega) (by unfold likeMatchFuelBound at hfuel; omega)
                simp only [LeadinTheory.result_pure_eq] at hpct2
                rw [hpct2] at hpct_unfold
                cases pct_out2 with
                | ret r => cases hpct_unfold
                | done st2 =>
                  cases hpct_unfold
                  obtain ⟨_, _, _, _, _, hge2, _⟩ := hpct_done2 _ rfl
                  omega
              · omega
            by_cases hdone_pi : pi1 == plen
            · simp only [hdone_pi, ↓reduceIte]
              exact ⟨.ret true, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
            · simp only [hdone_pi, Bool.false_eq_true, ↓reduceIte]
              have hpi1_lt : pi1.toInt < plen.toInt := by
                have : ¬(pi1 = plen) := fun h => hdone_pi (by simp [h])
                have : pi1.toInt ≠ plen.toInt := fun h => this (Int64.toInt_inj.mp h)
                omega
              refine ⟨.cont (pi1, pi1, plen, si, si, slen), rfl, ?_, fun _ h => by cases h⟩
              intro s' hs'
              cases hs'
              refine ⟨outerPotential pattern.size s.size si si pi1, ?_,
                rfl, rfl, hpeq, hseq, hp0, hpmax, hs0, hsmax, by omega, hpi_le1, hsi0, hsile,
                by omega, hpi_le1, hsi0, Int.le_refl _, fun _ => hpi1_lt, rfl⟩
              rw [hn]
              unfold outerPotential
              have hs_le : s_star.toInt.toNat ≤ si.toInt.toNat := by omega
              by_cases hss_eq : s_star.toInt.toNat = si.toInt.toNat
              · rw [hss_eq]
                have hpi_nat : pi.toInt.toNat < pi1.toInt.toNat := by omega
                have hpi_le_pat : pi1.toInt.toNat ≤ pattern.size := by omega
                omega
              · have hss_lt : s_star.toInt.toNat < si.toInt.toNat := by omega
                have h1 : s.size - si.toInt.toNat + 1 ≤ s.size - s_star.toInt.toNat := by omega
                have h2 : (s.size - si.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) +
                    ((s.size + 1) * (pattern.size + 1) + 1) ≤
                    (s.size - s_star.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) := by
                  calc (s.size - si.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) +
                        ((s.size + 1) * (pattern.size + 1) + 1)
                      = (s.size - si.toInt.toNat + 1) * ((s.size + 1) * (pattern.size + 1) + 1) := (Nat.succ_mul _ _).symm
                    _ ≤ (s.size - s_star.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) := Nat.mul_le_mul_right _ h1
                have h3 : (s.size - si.toInt.toNat) * (pattern.size + 1) + (pattern.size - pi1.toInt.toNat) <
                    (s.size + 1) * (pattern.size + 1) + 1 := by
                  have : (s.size - si.toInt.toNat) * (pattern.size + 1) ≤ s.size * (pattern.size + 1) :=
                    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
                  have : pattern.size - pi1.toInt.toNat ≤ pattern.size := Nat.sub_le _ _
                  have hdist : (s.size + 1) * (pattern.size + 1) = s.size * (pattern.size + 1) + (pattern.size + 1) := Nat.succ_mul _ _
                  omega
                omega
        · -- pc != '%'
          simp only [hpc37, Bool.false_eq_true, ↓reduceIte]
          have hget_s := sliceGet_of_lt (s := s) (i := si) hsi0 hsilt
          obtain ⟨fpc, hfpc⟩ := ascii_fold_no_ub pc
          obtain ⟨fsi, hfsi⟩ := ascii_fold_no_ub s[si.toInt.toNat]
          by_cases hmatch : (pc == 95 || fpc == fsi) = true
          · have hcond_match :
                (if pc == 95 then pure true else do pure ((← ascii_fold pc) == (← ascii_fold (← sliceGet s si)))) =
                  Result.ok true := by
              by_cases h95 : pc == 95
              · simp [h95]
              · have h95f : (pc == 95) = false := Bool.eq_false_iff.mpr h95
                have hf : fpc = fsi := by
                  simp only [h95f, Bool.false_or, beq_iff_eq] at hmatch
                  exact hmatch
                simp only [h95f, Bool.false_eq_true, ↓reduceIte, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
                  hfpc, hget_s, hfsi, hf, beq_self_eq_true]
            simp only [hcond_match, LeadinTheory.result_bind_ok, ↓reduceIte]
            have hpi_add := int64_add_one_toInt (x := pi) (by omega) (by omega)
            refine ⟨.cont (p_star, pi + 1, plen, s_star, si + 1, slen), rfl, ?_, fun _ h => by cases h⟩
            intro s' hs'
            cases hs'
            refine ⟨outerPotential pattern.size s.size s_star (si + 1) (pi + 1), ?_,
              rfl, rfl, hpeq, hseq, hp0, hpmax, hs0, hsmax, by omega, by omega, by omega, by omega,
              hpst0, hpstle, hss0, by omega, hpstlt, rfl⟩
            rw [hn]
            unfold outerPotential
            have hsi1_nat : (si + 1).toInt.toNat = si.toInt.toNat + 1 := by omega
            have hpi1_nat : (pi + 1).toInt.toNat = pi.toInt.toNat + 1 := by omega
            have h1 : s.size - (si + 1).toInt.toNat + 1 = s.size - si.toInt.toNat := by omega
            have h2 : (s.size - si.toInt.toNat) * (pattern.size + 1) =
                (s.size - (si + 1).toInt.toNat) * (pattern.size + 1) + (pattern.size + 1) := by
              rw [← h1, Nat.succ_mul]
            omega
          · have h95 : (pc == 95) = false := by
              by_cases h : (pc == 95) = true
              · exfalso; simp [h] at hmatch
              · exact Bool.eq_false_iff.mpr h
            have hne : fpc ≠ fsi := by
              intro h
              have : (pc == 95 || fpc == fsi) = true := by simp [h]
              exact hmatch this
            have hcond_nomatch :
                (if pc == 95 then pure true else do pure ((← ascii_fold pc) == (← ascii_fold (← sliceGet s si)))) =
                  Result.ok false := by
              simp only [h95, Bool.false_eq_true, ↓reduceIte, LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq,
                hfpc, hget_s, hfsi, show (fpc == fsi) = false from Bool.eq_false_iff.mpr (fun h => hne (beq_iff_eq.mp h))]
            simp only [hcond_nomatch, LeadinTheory.result_bind_ok, Bool.false_eq_true, ↓reduceIte]
            by_cases hpst_neg : p_star < 0
            · simp only [hpst_neg, ↓reduceIte]
              exact ⟨.ret false, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
            · have hpst_nn : 0 ≤ p_star.toInt := by
                have h0 : (0 : I64).toInt = 0 := rfl
                have : ¬(p_star.toInt < (0 : I64).toInt) := fun h => hpst_neg (Int64.lt_iff_toInt_lt.mpr h)
                omega
              have hpst_lt_pat : p_star.toInt < pattern.size := by have := hpstlt hpst_nn; omega
              have hget_pst := sliceGet_of_lt (s := pattern) (i := p_star) hpst_nn hpst_lt_pat
              have hss_add := int64_add_one_toInt (x := s_star) (by omega) (by omega)
              simp only [hpst_neg, Bool.false_eq_true, ↓reduceIte, hget_pst, LeadinTheory.result_bind_ok]
              generalize hfc_def : pattern[p_star.toInt.toNat] = fc
              by_cases hfc95 : fc != 95
              · obtain ⟨ff, hff⟩ := ascii_fold_no_ub fc
                simp only [hfc95, ↓reduceIte, hff, LeadinTheory.result_bind_ok]
                obtain ⟨sk_out, hsk_eq, hsk_done⟩ := seekLoop_post s fuel fc ff p_star pi plen (s_star + 1) si slen
                  hseq hs (by omega) (by omega) hfuel_seek
                cases sk_out with
                | ret r =>
                  simp only [hsk_eq, LeadinTheory.result_bind_ok]
                  exact ⟨.ret r, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
                | done st2 =>
                  simp only [hsk_eq, LeadinTheory.result_bind_ok]
                  rcases st2 with ⟨fc2, ff2, p2, pi2, plen2, s_star2, si2, slen2⟩
                  obtain ⟨hp2, hpi2, hpl2, hsi2, hsl2, hss_ge2, hss_le2⟩ := hsk_done _ rfl
                  subst p2; subst pi2; subst plen2; subst si2; subst slen2
                  refine ⟨.cont (p_star, p_star, plen, s_star2, s_star2, slen), rfl, ?_, fun _ h => by cases h⟩
                  intro s' hs'
                  cases hs'
                  refine ⟨outerPotential pattern.size s.size s_star2 s_star2 p_star, ?_,
                    rfl, rfl, hpeq, hseq, hp0, hpmax, hs0, hsmax, hpst_nn, hpstle, by omega, hss_le2,
                    hpst0, hpstle, by omega, Int.le_refl _, fun _ => by omega, rfl⟩
                  rw [hn]
                  unfold outerPotential
                  have hss_lt2 : s_star.toInt.toNat < s_star2.toInt.toNat := by omega
                  have h1 : s.size - s_star2.toInt.toNat + 1 ≤ s.size - s_star.toInt.toNat := by omega
                  have h2 : (s.size - s_star2.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) +
                      ((s.size + 1) * (pattern.size + 1) + 1) ≤
                      (s.size - s_star.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) := by
                    calc (s.size - s_star2.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) +
                          ((s.size + 1) * (pattern.size + 1) + 1)
                        = (s.size - s_star2.toInt.toNat + 1) * ((s.size + 1) * (pattern.size + 1) + 1) := (Nat.succ_mul _ _).symm
                      _ ≤ (s.size - s_star.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) := Nat.mul_le_mul_right _ h1
                  have h3 : (s.size - s_star2.toInt.toNat) * (pattern.size + 1) + (pattern.size - p_star.toInt.toNat) <
                      (s.size + 1) * (pattern.size + 1) + 1 := by
                    have : (s.size - s_star2.toInt.toNat) * (pattern.size + 1) ≤ s.size * (pattern.size + 1) :=
                      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
                    have : pattern.size - p_star.toInt.toNat ≤ pattern.size := Nat.sub_le _ _
                    have hdist : (s.size + 1) * (pattern.size + 1) = s.size * (pattern.size + 1) + (pattern.size + 1) := Nat.succ_mul _ _
                    omega
                  omega
              · simp only [hfc95, Bool.false_eq_true, ↓reduceIte]
                refine ⟨.cont (p_star, p_star, plen, s_star + 1, s_star + 1, slen), rfl, ?_, fun _ h => by cases h⟩
                intro s' hs'
                cases hs'
                refine ⟨outerPotential pattern.size s.size (s_star + 1) (s_star + 1) p_star, ?_,
                  rfl, rfl, hpeq, hseq, hp0, hpmax, hs0, hsmax, hpst_nn, hpstle, by omega, by omega,
                  hpst0, hpstle, by omega, Int.le_refl _, fun _ => by omega, rfl⟩
                rw [hn]
                unfold outerPotential
                have hss_lt2 : s_star.toInt.toNat < (s_star + 1).toInt.toNat := by omega
                have h1 : s.size - (s_star + 1).toInt.toNat + 1 ≤ s.size - s_star.toInt.toNat := by omega
                have h2 : (s.size - (s_star + 1).toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) +
                    ((s.size + 1) * (pattern.size + 1) + 1) ≤
                    (s.size - s_star.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) := by
                  calc (s.size - (s_star + 1).toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) +
                        ((s.size + 1) * (pattern.size + 1) + 1)
                      = (s.size - (s_star + 1).toInt.toNat + 1) * ((s.size + 1) * (pattern.size + 1) + 1) := (Nat.succ_mul _ _).symm
                    _ ≤ (s.size - s_star.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) := Nat.mul_le_mul_right _ h1
                have h3 : (s.size - (s_star + 1).toInt.toNat) * (pattern.size + 1) + (pattern.size - p_star.toInt.toNat) <
                    (s.size + 1) * (pattern.size + 1) + 1 := by
                  have : (s.size - (s_star + 1).toInt.toNat) * (pattern.size + 1) ≤ s.size * (pattern.size + 1) :=
                    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
                  have : pattern.size - p_star.toInt.toNat ≤ pattern.size := Nat.sub_le _ _
                  have hdist : (s.size + 1) * (pattern.size + 1) = s.size * (pattern.size + 1) + (pattern.size + 1) := Nat.succ_mul _ _
                  omega
                omega
      · -- pi >= plen: skip directly to backtrack!
        simp only [hpi_lt, Bool.false_eq_true, ↓reduceIte]
        by_cases hpst_neg : p_star < 0
        · simp only [hpst_neg, ↓reduceIte]
          exact ⟨.ret false, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
        · have hpst_nn : 0 ≤ p_star.toInt := by
            have h0 : (0 : I64).toInt = 0 := rfl
            have : ¬(p_star.toInt < (0 : I64).toInt) := fun h => hpst_neg (Int64.lt_iff_toInt_lt.mpr h)
            omega
          have hpst_lt_pat : p_star.toInt < pattern.size := by have := hpstlt hpst_nn; omega
          have hget_pst := sliceGet_of_lt (s := pattern) (i := p_star) hpst_nn hpst_lt_pat
          have hss_add := int64_add_one_toInt (x := s_star) (by omega) (by omega)
          simp only [hpst_neg, Bool.false_eq_true, ↓reduceIte, hget_pst, LeadinTheory.result_bind_ok]
          generalize hfc_def : pattern[p_star.toInt.toNat] = fc
          by_cases hfc95 : fc != 95
          · obtain ⟨ff, hff⟩ := ascii_fold_no_ub fc
            simp only [hfc95, ↓reduceIte, hff, LeadinTheory.result_bind_ok]
            obtain ⟨sk_out, hsk_eq, hsk_done⟩ := seekLoop_post s fuel fc ff p_star pi plen (s_star + 1) si slen
              hseq hs (by omega) (by omega) hfuel_seek
            cases sk_out with
            | ret r =>
              simp only [hsk_eq, LeadinTheory.result_bind_ok]
              exact ⟨.ret r, rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩
            | done st2 =>
              simp only [hsk_eq, LeadinTheory.result_bind_ok]
              rcases st2 with ⟨fc2, ff2, p2, pi2, plen2, s_star2, si2, slen2⟩
              obtain ⟨hp2, hpi2, hpl2, hsi2, hsl2, hss_ge2, hss_le2⟩ := hsk_done _ rfl
              subst p2; subst pi2; subst plen2; subst si2; subst slen2
              refine ⟨.cont (p_star, p_star, plen, s_star2, s_star2, slen), rfl, ?_, fun _ h => by cases h⟩
              intro s' hs'
              cases hs'
              refine ⟨outerPotential pattern.size s.size s_star2 s_star2 p_star, ?_,
                rfl, rfl, hpeq, hseq, hp0, hpmax, hs0, hsmax, hpst_nn, hpstle, by omega, hss_le2,
                hpst0, hpstle, by omega, Int.le_refl _, fun _ => by omega, rfl⟩
              rw [hn]
              unfold outerPotential
              have hss_lt2 : s_star.toInt.toNat < s_star2.toInt.toNat := by omega
              have h1 : s.size - s_star2.toInt.toNat + 1 ≤ s.size - s_star.toInt.toNat := by omega
              have h2 : (s.size - s_star2.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) +
                  ((s.size + 1) * (pattern.size + 1) + 1) ≤
                  (s.size - s_star.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) := by
                calc (s.size - s_star2.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) +
                      ((s.size + 1) * (pattern.size + 1) + 1)
                    = (s.size - s_star2.toInt.toNat + 1) * ((s.size + 1) * (pattern.size + 1) + 1) := (Nat.succ_mul _ _).symm
                  _ ≤ (s.size - s_star.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) := Nat.mul_le_mul_right _ h1
              have h3 : (s.size - s_star2.toInt.toNat) * (pattern.size + 1) + (pattern.size - p_star.toInt.toNat) <
                  (s.size + 1) * (pattern.size + 1) + 1 := by
                have : (s.size - s_star2.toInt.toNat) * (pattern.size + 1) ≤ s.size * (pattern.size + 1) :=
                  Nat.mul_le_mul_right _ (Nat.sub_le _ _)
                have : pattern.size - p_star.toInt.toNat ≤ pattern.size := Nat.sub_le _ _
                have hdist : (s.size + 1) * (pattern.size + 1) = s.size * (pattern.size + 1) + (pattern.size + 1) := Nat.succ_mul _ _
                omega
              omega
          · simp only [hfc95, Bool.false_eq_true, ↓reduceIte]
            refine ⟨.cont (p_star, p_star, plen, s_star + 1, s_star + 1, slen), rfl, ?_, fun _ h => by cases h⟩
            intro s' hs'
            cases hs'
            refine ⟨outerPotential pattern.size s.size (s_star + 1) (s_star + 1) p_star, ?_,
              rfl, rfl, hpeq, hseq, hp0, hpmax, hs0, hsmax, hpst_nn, hpstle, by omega, by omega,
              hpst0, hpstle, by omega, Int.le_refl _, fun _ => by omega, rfl⟩
            rw [hn]
            unfold outerPotential
            have hss_lt2 : s_star.toInt.toNat < (s_star + 1).toInt.toNat := by omega
            have h1 : s.size - (s_star + 1).toInt.toNat + 1 ≤ s.size - s_star.toInt.toNat := by omega
            have h2 : (s.size - (s_star + 1).toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) +
                ((s.size + 1) * (pattern.size + 1) + 1) ≤
                (s.size - s_star.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) := by
              calc (s.size - (s_star + 1).toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) +
                    ((s.size + 1) * (pattern.size + 1) + 1)
                  = (s.size - (s_star + 1).toInt.toNat + 1) * ((s.size + 1) * (pattern.size + 1) + 1) := (Nat.succ_mul _ _).symm
                _ ≤ (s.size - s_star.toInt.toNat) * ((s.size + 1) * (pattern.size + 1) + 1) := Nat.mul_le_mul_right _ h1
            have h3 : (s.size - (s_star + 1).toInt.toNat) * (pattern.size + 1) + (pattern.size - p_star.toInt.toNat) <
                (s.size + 1) * (pattern.size + 1) + 1 := by
              have : (s.size - (s_star + 1).toInt.toNat) * (pattern.size + 1) ≤ s.size * (pattern.size + 1) :=
                Nat.mul_le_mul_right _ (Nat.sub_le _ _)
              have : pattern.size - p_star.toInt.toNat ≤ pattern.size := Nat.sub_le _ _
              have hdist : (s.size + 1) * (pattern.size + 1) = s.size * (pattern.size + 1) + (pattern.size + 1) := Nat.succ_mul _ _
              omega
            omega
  · intro st_end _ hinv_e _
    rcases st_end with ⟨p_e, pi_e, plen_e, s_star_e, si_e, slen_e⟩
    obtain ⟨hpl_e, hsl_e, hpeq_e, hseq_e, hp0_e, hpmax_e, hs0_e, hsmax_e, hpi0_e, hpile_e, _⟩ := hinv_e
    subst plen_e; subst slen_e
    obtain ⟨tout, htout⟩ := trailLoop_post pattern fuel p_e pi_e plen s_star_e si_e slen
      hpeq_e hpat hpi0_e hpile_e hfuel_pct
    cases tout with
    | ret r =>
      simp only [htout, LeadinTheory.result_bind_ok]
      exact ⟨r, rfl⟩
    | done st_f =>
      simp only [htout, LeadinTheory.result_bind_ok]
      exact ⟨_, rfl⟩

theorem like_match_empty_empty (fuel : Nat) (hf : fuel ≥ 1) :
    like_match fuel #[] #[] = .ok true := by
  obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
  unfold like_match sliceLen i64MaxInt
  simp [whileLoop]

theorem like_match_empty_pat_nonempty (fuel : Nat) (hf : fuel ≥ 1) (s : OdinString)
    (hs : 0 < s.size) (hs_max : s.size ≤ likeMatchMaxLen) :
    like_match fuel #[] s = .ok false := by
  obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
  have hmax : i64MaxInt = 2 ^ 63 - 1 := rfl
  have hmax_p : likeMatchMaxLen = 2 ^ 30 := rfl
  have hnot_s : ¬(i64MaxInt < (s.size : Int)) := by omega
  have hslen : (Int64.ofInt s.size).toInt = s.size := Int64.toInt_ofInt_of_le (by omega) (by omega)
  have hlt : (0 : I64) < Int64.ofInt s.size := by
    have h0 : (0 : I64).toInt = 0 := rfl
    exact Int64.lt_iff_toInt_lt.mpr (by omega)
  unfold like_match sliceLen
  simp only [Array.size_empty, Int.ofNat_zero, show ¬(i64MaxInt < (0 : Int)) by decide,
    ↓reduceIte, hnot_s, LeadinTheory.result_bind_ok]
  unfold whileLoop
  simp [hlt]

theorem like_match_percent_all (fuel : Nat) (hf : fuel ≥ 2) (s : OdinString)
    (hs_max : s.size ≤ likeMatchMaxLen) :
    like_match fuel percentStr s = .ok true := by
  obtain ⟨f1, hf1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
  obtain ⟨f2, hf2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f1 ≠ 0)
  subst hf1; subst hf2
  have hmax : i64MaxInt = 2 ^ 63 - 1 := rfl
  have hmax_p : likeMatchMaxLen = 2 ^ 30 := rfl
  have hnot_s : ¬(i64MaxInt < (s.size : Int)) := by omega
  have hnot_1 : ¬(i64MaxInt < ((1 : Nat) : Int)) := by omega
  have hslen : (Int64.ofInt s.size).toInt = s.size := Int64.toInt_ofInt_of_le (by omega) (by omega)
  unfold like_match sliceLen percentStr
  simp only [show (#[37] : OdinString).size = 1 from rfl, hnot_s, hnot_1, ↓reduceIte,
    LeadinTheory.result_bind_ok]
  by_cases hs0 : s.size = 0
  · simp only [hs0, Int.ofNat_zero]
    unfold whileLoop
    simp only [show ¬((0 : I64) < 0) by decide,
      ↓reduceIte, LeadinTheory.result_bind_ok]
    unfold whileLoop sliceGet
    simp [show ((0 : I64) < 1) by decide, show ¬((0 : I64) + 1 < 1) by decide]
  · have hlt : (0 : I64) < Int64.ofInt s.size := by
      have h0 : (0 : I64).toInt = 0 := rfl
      exact Int64.lt_iff_toInt_lt.mpr (by omega)
    unfold whileLoop
    simp only [hlt, ↓reduceIte]
    unfold whileLoop sliceGet
    simp [show ((0 : I64) < 1) by decide, show ¬((0 : I64) + 1 < 1) by decide]
    unfold whileLoop
    simp [show ¬((1 : I64) < 1) by decide]

theorem like_match_underscore_empty (fuel : Nat) (hf : fuel ≥ 1) :
    like_match fuel underscoreStr #[] = .ok false := by
  obtain ⟨f', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
  unfold like_match sliceLen underscoreStr i64MaxInt
  simp [whileLoop, sliceGet_of_lt (s := #[95]) (i := 0) (by decide) (by decide)]

theorem like_match_underscore_len1 (fuel : Nat) (hf : fuel ≥ 3) (c : U8) :
    like_match fuel underscoreStr #[c] = .ok true := by
  obtain ⟨f1, hf1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
  obtain ⟨f2, hf2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f1 ≠ 0)
  obtain ⟨f3, hf3⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f2 ≠ 0)
  subst hf1; subst hf2; subst hf3
  unfold like_match sliceLen underscoreStr i64MaxInt
  simp only [show ¬((2 ^ 63 - 1 : Int) < 1) by decide, ↓reduceIte, LeadinTheory.result_bind_ok]
  unfold whileLoop
  simp only [show ((0 : I64) < Int64.ofInt 1) by decide, ↓reduceIte,
    sliceGet_of_lt (s := #[95]) (i := 0) (by decide) (by decide),
    LeadinTheory.result_bind_ok, show ((95 : U8) == 37) = false by decide,
    show ((95 : U8) == 95) = true by decide, LeadinTheory.result_pure_eq]
  unfold whileLoop
  simp only [show ¬((0 : I64) + 1 < Int64.ofInt 1) by decide,
    ↓reduceIte, LeadinTheory.result_bind_ok]
  unfold whileLoop
  simp [show ¬((0 : I64) + 1 < Int64.ofInt 1) by decide]

theorem like_match_underscore_len2 (fuel : Nat) (hf : fuel ≥ 3) (c0 c1 : U8) :
    like_match fuel underscoreStr #[c0, c1] = .ok false := by
  obtain ⟨f1, hf1⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : fuel ≠ 0)
  obtain ⟨f2, hf2⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f1 ≠ 0)
  obtain ⟨f3, hf3⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f2 ≠ 0)
  subst hf1; subst hf2; subst hf3
  unfold like_match sliceLen underscoreStr i64MaxInt
  simp only [show ¬((2 ^ 63 - 1 : Int) < 1) by decide,
    show ¬((2 ^ 63 - 1 : Int) < 2) by decide, ↓reduceIte, LeadinTheory.result_bind_ok]
  unfold whileLoop
  simp only [show ((0 : I64) < Int64.ofInt 2) by decide, ↓reduceIte,
    sliceGet_of_lt (s := #[95]) (i := 0) (by decide) (by decide),
    LeadinTheory.result_bind_ok, show ((95 : U8) == 37) = false by decide,
    show ((95 : U8) == 95) = true by decide, LeadinTheory.result_pure_eq]
  unfold whileLoop
  simp only [show ((0 : I64) + 1 < Int64.ofInt 2) by decide,
    show ¬((0 : I64) + 1 < Int64.ofInt 1) by decide,
    ↓reduceIte, LeadinTheory.result_bind_ok]
  simp [show ((-1 : I64) < 0) by decide]

end TinyQueryVerified.Stage2.LikeMatchProof
