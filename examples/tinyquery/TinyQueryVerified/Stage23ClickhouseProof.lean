import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage23ClickhouseCaptured
import TinyQueryVerified.Stage23ClickhouseSpec

namespace TinyQueryVerified.Stage23ClickhouseProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage23ClickhouseCaptured
open TinyQueryVerified.Stage23ClickhouseSpec

/-! ## Shared `Int64` / ASCII / Array helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : Int64.size = 2 ^ 64 := rfl
  rw [hsz]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem int64_sub_nat {a b : Nat} (hle : b ≤ a) (hmax : (a : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) - Int64.ofInt (b : Int)).toInt = ((a - b : Nat) : Int) := by
  rw [Int64.toInt_sub, int64_toInt_ofInt_nat hmax, int64_toInt_ofInt_nat (by omega)]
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

private theorem int64_ge_iff (a b : Int64) : (a ≥ b) ↔ b.toInt ≤ a.toInt := by
  change b ≤ a ↔ b.toInt ≤ a.toInt
  exact Int64.le_iff_toInt_le

private theorem isAscii_extract {s : OdinString} (h : isAsciiStr s) (lo hi : Nat) :
    isAsciiStr (s.extract lo hi) := by
  intro j hj
  rw [Array.getElem_extract]
  exact h (lo + j) (by simp only [Array.size_extract] at hj; omega)

private theorem isAscii_trimSpace {s : OdinString} (h : isAsciiStr s) :
    isAsciiStr (odinStringTrimSpace s) := by
  unfold odinStringTrimSpace
  exact isAscii_extract h _ _

private theorem trimSpace_size_le (s : OdinString) :
    (odinStringTrimSpace s).size ≤ s.size := by
  unfold odinStringTrimSpace
  rw [Array.size_extract]
  omega

/-! ## `strings_has_prefix` and `strings_has_suffix` exact verification -/

/-- Theorem 1: `core:strings.has_prefix` and `core:strings.has_suffix` (captured with
`#no_bounds_check` verified) match `hasPrefixSpec` and `hasSuffixSpec` on all bounded strings. -/
theorem strings_prefix_suffix_exact :
    (∀ s pfx : OdinString, (s.size : Int) ≤ i64MaxInt → (pfx.size : Int) ≤ i64MaxInt →
      strings_has_prefix s pfx = .ok (hasPrefixSpec s pfx)) ∧
    (∀ s suf : OdinString, (s.size : Int) ≤ i64MaxInt → (suf.size : Int) ≤ i64MaxInt →
      strings_has_suffix s suf = .ok (hasSuffixSpec s suf)) := by
  constructor
  · intro s pfx hs hpfx
    unfold strings_has_prefix hasPrefixSpec
    dsimp only
    rw [sliceLen_ok s hs, result_bind_ok, sliceLen_ok pfx hpfx, result_bind_ok]
    have hge_iff : (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (pfx.size : Int)) ↔ s.size ≥ pfx.size := by
      rw [int64_ge_iff, int64_toInt_ofInt_nat hs, int64_toInt_ofInt_nat hpfx]
      omega
    by_cases hle : s.size ≥ pfx.size
    · have hge : Int64.ofInt (s.size : Int) ≥ Int64.ofInt (pfx.size : Int) := hge_iff.mpr hle
      simp only [hge, hle, ↓reduceIte, result_bind_ok]
      have hsub := sliceSub_ok_toInt s (0 : I64) (Int64.ofInt (pfx.size : Int)) 0 pfx.size
        rfl (int64_toInt_ofInt_nat hpfx) (Nat.zero_le _) hle
      rw [hsub, result_bind_ok, result_pure_eq]
    · have hnge : ¬ (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (pfx.size : Int)) := fun h => hle (hge_iff.mp h)
      simp only [hnge, hle, ↓reduceIte, result_pure_eq]
  · intro s suf hs hsuf
    unfold strings_has_suffix hasSuffixSpec
    dsimp only
    rw [sliceLen_ok s hs, result_bind_ok, sliceLen_ok suf hsuf, result_bind_ok]
    have hge_iff : (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suf.size : Int)) ↔ s.size ≥ suf.size := by
      rw [int64_ge_iff, int64_toInt_ofInt_nat hs, int64_toInt_ofInt_nat hsuf]
      omega
    by_cases hle : s.size ≥ suf.size
    · have hge : Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suf.size : Int) := hge_iff.mpr hle
      simp only [hge, hle, ↓reduceIte, result_bind_ok]
      have hsub := sliceSub_ok_toInt s (Int64.ofInt (s.size : Int) - Int64.ofInt (suf.size : Int))
        (Int64.ofInt (s.size : Int)) (s.size - suf.size) s.size
        (int64_sub_nat hle hs) (int64_toInt_ofInt_nat hs) (by omega) (Nat.le_refl _)
      rw [hsub, result_bind_ok, result_pure_eq]
    · have hnge : ¬ (Int64.ofInt (s.size : Int) ≥ Int64.ofInt (suf.size : Int)) := fun h => hle (hge_iff.mp h)
      simp only [hnge, hle, ↓reduceIte, result_pure_eq]

/-! ## ASCII whitespace trim idempotence (for `unwrap_type` idempotence) -/

private theorem isSpace2_ascii_false {b0 b1 : U8} (h0 : b0 < (128 : U8)) :
    odinIsSpace2 b0 b1 = false := by
  unfold odinIsSpace2
  have hne : b0 ≠ (0xC2 : U8) := fun heq => by subst heq; exact absurd h0 (by decide)
  simp [beq_false_of_ne hne]

private theorem isSpace3_ascii_false {b0 b1 b2 : U8} (h0 : b0 < (128 : U8)) :
    odinIsSpace3 b0 b1 b2 = false := by
  unfold odinIsSpace3
  have h1 : b0 ≠ (0xE1 : U8) := fun heq => by subst heq; exact absurd h0 (by decide)
  have h2 : b0 ≠ (0xE2 : U8) := fun heq => by subst heq; exact absurd h0 (by decide)
  have h3 : b0 ≠ (0xE3 : U8) := fun heq => by subst heq; exact absurd h0 (by decide)
  simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]

private theorem trimLeftSpaceAux_step_stop_ascii (s : OdinString) (hasc : isAsciiStr s)
    (i rem : Nat) (hlt : i < s.size) (hnsp : odinIsAsciiSpace (s[i]'hlt) = false) :
    odinTrimLeftSpaceAux s i (rem + 1) = i := by
  unfold odinTrimLeftSpaceAux
  simp only [hlt, ↓reduceDIte, hnsp, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h1
    rw [isSpace2_ascii_false (hasc i hlt)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i h2
      rw [isSpace3_ascii_false (hasc i hlt)]
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rfl
  · rfl

private theorem trimLeftSpaceAux_bounds_ascii (s : OdinString) (hasc : isAsciiStr s)
    (i rem : Nat) (hi : i ≤ s.size) (hrem : s.size - i ≤ rem) :
    i ≤ odinTrimLeftSpaceAux s i rem ∧
    odinTrimLeftSpaceAux s i rem ≤ s.size ∧
    (∀ hlt : odinTrimLeftSpaceAux s i rem < s.size,
      odinIsAsciiSpace (s[odinTrimLeftSpaceAux s i rem]'hlt) = false) := by
  induction rem generalizing i with
  | zero =>
    unfold odinTrimLeftSpaceAux
    refine ⟨Nat.le_refl _, hi, fun hlt => by omega⟩
  | succ rem ih =>
    by_cases hlt : i < s.size
    · by_cases hsp : odinIsAsciiSpace (s[i]'hlt) = true
      · have hstep : odinTrimLeftSpaceAux s i (rem + 1) = odinTrimLeftSpaceAux s (i + 1) rem := by
          conv => lhs; unfold odinTrimLeftSpaceAux
          simp only [hlt, ↓reduceDIte, hsp, ↓reduceIte]
        rw [hstep]
        obtain ⟨h1, h2, h3⟩ := ih (i + 1) (by omega) (by omega)
        exact ⟨by omega, h2, h3⟩
      · have hspf : odinIsAsciiSpace (s[i]'hlt) = false := Bool.eq_false_iff.mpr hsp
        have hstep := trimLeftSpaceAux_step_stop_ascii s hasc i rem hlt hspf
        rw [hstep]
        exact ⟨Nat.le_refl _, hi, fun _ => hspf⟩
    · have hstep : odinTrimLeftSpaceAux s i (rem + 1) = i := by
        unfold odinTrimLeftSpaceAux
        simp only [hlt, ↓reduceDIte]
      rw [hstep]
      exact ⟨Nat.le_refl _, hi, fun hlt' => absurd hlt' hlt⟩

private theorem trimRightSpaceAux_step_stop_ascii (s : OdinString) (hasc : isAsciiStr s)
    (lo hi rem : Nat) (h0 : lo < hi ∧ hi ≤ s.size)
    (hnsp : odinIsAsciiSpace (s[hi - 1]'(by omega)) = false) :
    odinTrimRightSpaceAux s lo hi (rem + 1) = hi := by
  unfold odinTrimRightSpaceAux
  simp only [h0.1, h0.2, and_self, ↓reduceDIte, hnsp, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h1
    rw [isSpace2_ascii_false (hasc (hi - 2) (by omega))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i h2
      rw [isSpace3_ascii_false (hasc (hi - 3) (by omega))]
      simp only [Bool.false_eq_true, ↓reduceIte]
    · rfl
  · rfl

private theorem trimRightSpaceAux_bounds_ascii (s : OdinString) (hasc : isAsciiStr s)
    (lo hi rem : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ s.size) (hrem : hi - lo ≤ rem) :
    lo ≤ odinTrimRightSpaceAux s lo hi rem ∧
    odinTrimRightSpaceAux s lo hi rem ≤ hi ∧
    (∀ (hlt : lo < odinTrimRightSpaceAux s lo hi rem) (hle : odinTrimRightSpaceAux s lo hi rem ≤ s.size),
      odinIsAsciiSpace (s[odinTrimRightSpaceAux s lo hi rem - 1]'(by omega)) = false) := by
  induction rem generalizing hi with
  | zero =>
    unfold odinTrimRightSpaceAux
    refine ⟨hlo, Nat.le_refl _, fun hlt _ => by omega⟩
  | succ rem ih =>
    by_cases hlt : lo < hi
    · have h0 : lo < hi ∧ hi ≤ s.size := ⟨hlt, hhi⟩
      by_cases hsp : odinIsAsciiSpace (s[hi - 1]'(by omega)) = true
      · have hstep : odinTrimRightSpaceAux s lo hi (rem + 1) = odinTrimRightSpaceAux s lo (hi - 1) rem := by
          conv => lhs; unfold odinTrimRightSpaceAux
          simp only [h0.1, h0.2, and_self, ↓reduceDIte, hsp, ↓reduceIte]
        obtain ⟨h1, h2, h3⟩ := ih (hi - 1) (by omega) (by omega) (by omega)
        refine ⟨by rw [hstep]; exact h1, by rw [hstep]; omega, ?_⟩
        intro hlt' hle'
        have hlt'' : lo < odinTrimRightSpaceAux s lo (hi - 1) rem := by rw [← hstep]; exact hlt'
        have hle'' : odinTrimRightSpaceAux s lo (hi - 1) rem ≤ s.size := by rw [← hstep]; exact hle'
        have hres := h3 hlt'' hle''
        simpa [hstep] using hres
      · have hspf : odinIsAsciiSpace (s[hi - 1]'(by omega)) = false := Bool.eq_false_iff.mpr hsp
        have hstep := trimRightSpaceAux_step_stop_ascii s hasc lo hi rem h0 hspf
        refine ⟨by rw [hstep]; exact hlo, by rw [hstep]; exact Nat.le_refl _, ?_⟩
        intro _ _
        simpa [hstep] using hspf
    · have hn0 : ¬ (lo < hi ∧ hi ≤ s.size) := fun h => hlt h.1
      have hstep : odinTrimRightSpaceAux s lo hi (rem + 1) = hi := by
        conv => lhs; unfold odinTrimRightSpaceAux
        simp only [hn0, ↓reduceDIte]
      refine ⟨by rw [hstep]; exact hlo, by rw [hstep]; exact Nat.le_refl _,
              fun hlt' _ => by rw [hstep] at hlt'; omega⟩

private theorem trimSpace_idem_ascii (s : OdinString) (hasc : isAsciiStr s) :
    odinStringTrimSpace (odinStringTrimSpace s) = odinStringTrimSpace s := by
  have hL := trimLeftSpaceAux_bounds_ascii s hasc 0 s.size (Nat.zero_le _) (by omega)
  generalize hlo_def : odinTrimLeftSpaceAux s 0 s.size = lo at hL
  obtain ⟨_, hlo_le, hlo_nsp⟩ := hL
  let hi := odinTrimRightSpaceAux s lo s.size (s.size - lo)
  obtain ⟨hhi_ge, hhi_le, hhi_nsp⟩ :=
    trimRightSpaceAux_bounds_ascii s hasc lo s.size (s.size - lo) hlo_le (Nat.le_refl _) (by omega)
  have htr : odinStringTrimSpace s = s.extract lo hi := by
    dsimp only [odinStringTrimSpace]
    rw [hlo_def]
  rw [htr]
  generalize hs'_def : s.extract lo hi = s'
  have hs'_asc : isAsciiStr s' := by rw [← hs'_def]; exact isAscii_extract hasc lo hi
  have hs'_sz : s'.size = hi - lo := by
    rw [← hs'_def, Array.size_extract]; omega
  by_cases h0 : s'.size = 0
  · have hemp : s' = #[] := Array.eq_empty_of_size_eq_zero h0
    rw [hemp]; decide +kernel
  · have hpos : 0 < s'.size := by omega
    have hlt_lo_hi : lo < hi := by omega
    have hlt_lo : lo < s.size := by omega
    have hfirst_nsp : odinIsAsciiSpace (s'[0]'hpos) = false := by
      have hget : s'[0]'hpos = s[lo]'hlt_lo := by
        have h1 : (s.extract lo hi)[0]'(by rw [hs'_def]; exact hpos) = s[lo + 0]'(by omega) :=
          Array.getElem_extract ..
        simpa [hs'_def] using h1
      rw [hget]
      exact hlo_nsp hlt_lo
    have hlast_nsp : odinIsAsciiSpace (s'[s'.size - 1]'(by omega)) = false := by
      have hget : s'[s'.size - 1]'(by omega) = s[hi - 1]'(by omega) := by
        have h1 : (s.extract lo hi)[s'.size - 1]'(by rw [hs'_def]; omega) = s[lo + (s'.size - 1)]'(by omega) :=
          Array.getElem_extract ..
        have hidx : lo + (s'.size - 1) = hi - 1 := by omega
        simpa [hs'_def, hidx] using h1
      rw [hget]
      exact hhi_nsp hlt_lo_hi hhi_le
    have hlo' : odinTrimLeftSpaceAux s' 0 s'.size = 0 := by
      cases hsz : s'.size with
      | zero => omega
      | succ m =>
        exact trimLeftSpaceAux_step_stop_ascii s' hs'_asc 0 m (by omega) hfirst_nsp
    have hhi' : odinTrimRightSpaceAux s' 0 s'.size s'.size = s'.size := by
      cases hsz : s'.size with
      | zero => omega
      | succ m =>
        have hr := trimRightSpaceAux_step_stop_ascii s' hs'_asc 0 s'.size m ⟨by omega, Nat.le_refl _⟩ hlast_nsp
        simpa [hsz] using hr
    dsimp only [odinStringTrimSpace]
    rw [hlo', Nat.sub_zero, hhi']
    exact Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)

/-! ## `unwrap_type` exactness, strict termination bound, fixed-point, and idempotence -/

private theorem hasPrefixSpec_size_ge {s pfx : OdinString} (h : hasPrefixSpec s pfx = true) :
    pfx.size ≤ s.size := by
  unfold hasPrefixSpec at h
  split at h
  · omega
  · cases h

private theorem hasPrefix_hasSuffix_min_size {b p s : OdinString}
    (hp : hasPrefixSpec b p = true) (hs : hasSuffixSpec b s = true)
    (hp_pos : 1 ≤ p.size) (hs_one : s.size = 1)
    (hne : p[p.size - 1]'(by omega) ≠ s[0]'(by omega)) :
    p.size + 1 ≤ b.size := by
  have hge := hasPrefixSpec_size_ge hp
  by_cases heq : b.size = p.size
  · unfold hasPrefixSpec at hp
    unfold hasSuffixSpec at hs
    have h1 : b.size ≥ p.size := by omega
    have h2 : b.size ≥ s.size := by omega
    simp only [h1, ↓reduceIte, beq_iff_eq] at hp
    simp only [h2, ↓reduceIte, beq_iff_eq] at hs
    have hbp : b[p.size - 1]'(by omega) = p[p.size - 1]'(by omega) := by
      have hg : (b.extract 0 p.size)[p.size - 1]'(by rw [Array.size_extract]; omega) =
                p[p.size - 1]'(by omega) := by
        simp only [hp]
      rw [Array.getElem_extract] at hg
      simpa using hg
    have hbs : b[p.size - 1]'(by omega) = s[0]'(by omega) := by
      have hg : (b.extract (b.size - s.size) b.size)[0]'(by rw [Array.size_extract]; omega) =
                s[0]'(by omega) := by
        simp only [hs]
      rw [Array.getElem_extract] at hg
      have hidx : b.size - s.size + 0 = p.size - 1 := by omega
      simpa [hidx] using hg
    exact absurd (hbp.symm.trans hbs) hne
  · omega

private theorem int64_add_nat {a b : Nat} (hmax : ((a + b : Nat) : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) + Int64.ofInt (b : Int)) = Int64.ofInt ((a + b : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  rw [Int64.toInt_add, int64_toInt_ofInt_nat (by omega), int64_toInt_ofInt_nat (by omega),
      int64_toInt_ofInt_nat hmax]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]
  omega

private theorem int64_sub_nat_eq {a b : Nat} (hle : b ≤ a) (hmax : (a : Int) ≤ i64MaxInt) :
    (Int64.ofInt (a : Int) - Int64.ofInt (b : Int)) = Int64.ofInt ((a - b : Nat) : Int) := by
  apply Int64.toInt_inj.mp
  rw [int64_sub_nat hle hmax, int64_toInt_ofInt_nat (by omega)]

private theorem sliceGet_of_nat {α : Type} (s : Array α) {i : Nat} (hi : i < s.size)
    (hmax : (s.size : Int) ≤ i64MaxInt) :
    sliceGet s (Int64.ofInt (i : Int)) = .ok (s[i]'hi) := by
  unfold sliceGet
  rw [int64_toInt_ofInt_nat (by omega)]
  have h1 : ¬ ((i : Int) < 0) := by omega
  simp only [h1, hi, Int.toNat_natCast, ↓reduceDIte]

/-! ## `strip_wrapper` exact verification -/

private theorem parenScanAux_bounds (b : OdinString) (cur rem depth d : Nat)
    (hd1 : 1 ≤ depth) (h : parenScanAux b cur rem depth = some d) :
    1 ≤ d ∧ d ≤ depth + rem := by
  induction rem generalizing cur depth with
  | zero =>
    unfold parenScanAux at h; cases h; exact ⟨hd1, by omega⟩
  | succ k ih =>
    unfold parenScanAux at h
    split at h
    · split at h
      · obtain ⟨h1, h2⟩ := ih (cur + 1) (depth + 1) (by omega) h
        exact ⟨h1, by omega⟩
      · split at h
        · split at h
          · cases h
          · obtain ⟨h1, h2⟩ := ih (cur + 1) (depth - 1) (by omega) h
            exact ⟨h1, by omega⟩
        · obtain ⟨h1, h2⟩ := ih (cur + 1) depth hd1 h
          exact ⟨h1, by omega⟩
    · cases h; exact ⟨hd1, by omega⟩

private theorem strip_wrapper_loop_eq (b : OdinString) (hb : (b.size : Int) ≤ i64MaxInt)
    (cur rem depth : Nat)
    (hcur : cur + rem ≤ b.size) (hd1 : 1 ≤ depth) (hdmax : depth + rem ≤ b.size) :
    rangeLoopNat (cur : Int) rem (Int64.ofInt (depth : Int))
      (fun (i : I64) (__bst_3 : I64) => do
        let __do_lift ← sliceGet b i
        if (__do_lift == (40 : U8)) = true then pure (LoopStep.cont (__bst_3 + (1 : I64)))
        else do
          let __do_lift ← sliceGet b i
          if (__do_lift == (41 : U8)) = true then
            if (__bst_3 - (1 : I64) == (0 : I64)) = true then pure (LoopStep.ret (b, false))
            else pure (LoopStep.cont (__bst_3 - (1 : I64)))
          else pure (LoopStep.cont __bst_3)) =
    .ok (match parenScanAux b cur rem depth with
      | none => (LoopOut.ret (b, false) : LoopOut I64 (OdinString × OdinBool))
      | some d => LoopOut.done (Int64.ofInt (d : Int))) := by
  induction rem generalizing cur depth with
  | zero =>
    rfl
  | succ k ih =>
    have hlt : cur < b.size := by omega
    have hstep : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
    have h1_i64 : (1 : I64) = Int64.ofInt ((1 : Nat) : Int) := rfl
    have h0_i64 : (0 : I64) = Int64.ofInt ((0 : Nat) : Int) := rfl
    unfold rangeLoopNat parenScanAux
    simp only [hlt, ↓reduceDIte]
    rw [sliceGet_of_nat b hlt hb, result_bind_ok]
    by_cases h40 : b[cur]'hlt = (40 : U8)
    · have h40t : (b[cur]'hlt == (40 : U8)) = true := beq_iff_eq.mpr h40
      simp only [h40t, ↓reduceIte]
      rw [h1_i64, int64_add_nat (by omega), result_pure_eq, result_bind_ok, hstep]
      dsimp only
      exact ih (cur + 1) (depth + 1) (by omega) (by omega) (by omega)
    · have h40f : (b[cur]'hlt == (40 : U8)) = false := beq_false_of_ne h40
      simp only [h40f, Bool.false_eq_true, ↓reduceIte]
      rw [result_bind_ok]
      by_cases h41 : b[cur]'hlt = (41 : U8)
      · have h41t : (b[cur]'hlt == (41 : U8)) = true := beq_iff_eq.mpr h41
        simp only [h41t, ↓reduceIte]
        rw [h1_i64, int64_sub_nat_eq hd1 (by omega)]
        by_cases hle1 : depth ≤ 1
        · have hd_eq : depth - 1 = 0 := by omega
          have heq0 : (Int64.ofInt ((depth - 1 : Nat) : Int) == (0 : I64)) = true := by
            rw [hd_eq, h0_i64]; rfl
          simp only [hle1, ↓reduceIte, heq0]
          rw [result_pure_eq, result_bind_ok]
        · have hne0 : (Int64.ofInt ((depth - 1 : Nat) : Int) == (0 : I64)) = false := by
            apply beq_false_of_ne
            intro heq
            have hti := congrArg Int64.toInt heq
            rw [int64_toInt_ofInt_nat (by omega)] at hti
            have h0t : (0 : I64).toInt = 0 := rfl
            omega
          simp only [hle1, ↓reduceIte, hne0, Bool.false_eq_true]
          rw [result_pure_eq, result_bind_ok, hstep]
          dsimp only
          exact ih (cur + 1) (depth - 1) (by omega) (by omega) (by omega)
      · have h41f : (b[cur]'hlt == (41 : U8)) = false := beq_false_of_ne h41
        simp only [h41f, Bool.false_eq_true, ↓reduceIte]
        rw [result_pure_eq, result_bind_ok, hstep]
        dsimp only
        exact ih (cur + 1) depth (by omega) hd1 (by omega)

private theorem strip_wrapper_exact (b pfx : OdinString)
    (hb : (b.size : Int) ≤ i64MaxInt) (hp : (pfx.size : Int) ≤ i64MaxInt)
    (hp_pos : 1 ≤ pfx.size) (hp_ne : pfx[pfx.size - 1]'(by omega) ≠ (41 : U8)) :
    strip_wrapper b pfx = .ok (stripWrapperSpec b pfx) := by
  have hcp : (sCloseParen.size : Int) ≤ i64MaxInt := by unfold sCloseParen i64MaxInt; decide
  unfold strip_wrapper stripWrapperSpec
  change (do
    if (← (if (!(← strings_has_prefix b pfx)) then pure true else (do pure (!(← strings_has_suffix b sCloseParen))))) then do
      return (b, false)
    let __init_1 : I64 := (1 : I64)
    let mut depth : I64 := __init_1
    match ← rangeLoop (← sliceLen pfx) ((← sliceLen b) - (1 : I64)) depth
      (fun (i : I64) (__bst_3 : I64) => do
        let mut depth : I64 := __bst_3
        if ((← sliceGet b i) == (40 : U8)) then do
          let __asgn_4 : I64 := (1 : I64)
          let __upd_5 : I64 := (depth + __asgn_4)
          depth := __upd_5
        else do
          if ((← sliceGet b i) == (41 : U8)) then do
            let __asgn_6 : I64 := (1 : I64)
            let __upd_7 : I64 := (depth - __asgn_6)
            depth := __upd_7
            if (depth == (0 : I64)) then do
              return LoopStep.ret (b, false)
        return LoopStep.cont depth) with
    | .ret __lret_8 => return __lret_8
    | .done __ldone_9 => do
      depth := __ldone_9
    if (depth != (1 : I64)) then do
      return (b, false)
    let inner : OdinString := odinStringTrimSpace (← sliceSub b (← sliceLen pfx) ((← sliceLen b) - (1 : I64)))
    if ((← sliceLen inner) == (0 : I64)) then do
      return (b, false)
    return (inner, true)) = _
  rw [strings_prefix_suffix_exact.1 b pfx hb hp, result_bind_ok]
  cases hpfx : hasPrefixSpec b pfx with
  | false =>
    simp only [Bool.not_false, Bool.true_or, ↓reduceIte, result_pure_eq, result_bind_ok]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, Bool.false_or, ↓reduceIte]
    rw [strings_prefix_suffix_exact.2 b sCloseParen hb hcp, result_bind_ok]
    cases hsuf : hasSuffixSpec b sCloseParen with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, result_pure_eq, result_bind_ok]
    | true =>
      rw [Bool.not_true, result_pure_eq, result_bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hmin : pfx.size + 1 ≤ b.size :=
        hasPrefix_hasSuffix_min_size hpfx hsuf hp_pos rfl hp_ne
      rw [sliceLen_ok pfx hp, result_bind_ok, sliceLen_ok b hb, result_bind_ok]
      have h1_i64 : (1 : I64) = Int64.ofInt ((1 : Nat) : Int) := rfl
      have h0_i64 : (0 : I64) = Int64.ofInt ((0 : Nat) : Int) := rfl
      have hlo : (Int64.ofInt (pfx.size : Int)).toInt = (pfx.size : Int) := int64_toInt_ofInt_nat hp
      have hhi : (Int64.ofInt (b.size : Int) - (1 : I64)).toInt = ((b.size - 1 : Nat) : Int) := by
        rw [h1_i64]; exact int64_sub_nat (by omega) hb
      unfold rangeLoop
      rw [hlo, hhi]
      have hsub_nat : (((b.size - 1 : Nat) : Int) - (pfx.size : Int)).toNat = b.size - 1 - pfx.size := by omega
      have hloop_res :
          (if (pfx.size : Int) < ((b.size - 1 : Nat) : Int) then
            rangeLoopNat (pfx.size : Int) (((b.size - 1 : Nat) : Int) - (pfx.size : Int)).toNat (1 : I64)
              (fun (i : I64) (__bst_3 : I64) => do
                let __do_lift ← sliceGet b i
                if (__do_lift == (40 : U8)) = true then pure (LoopStep.cont (__bst_3 + (1 : I64)))
                else do
                  let __do_lift ← sliceGet b i
                  if (__do_lift == (41 : U8)) = true then
                    if (__bst_3 - (1 : I64) == (0 : I64)) = true then pure (LoopStep.ret (b, false))
                    else pure (LoopStep.cont (__bst_3 - (1 : I64)))
                  else pure (LoopStep.cont __bst_3))
          else Result.ok (LoopOut.done (1 : I64))) =
          .ok (match parenScanAux b pfx.size (b.size - 1 - pfx.size) 1 with
            | none => (LoopOut.ret (b, false) : LoopOut I64 (OdinString × OdinBool))
            | some d => LoopOut.done (Int64.ofInt (d : Int))) := by
        by_cases hlt : pfx.size < b.size - 1
        · have hlti : (pfx.size : Int) < ((b.size - 1 : Nat) : Int) := by omega
          simp only [hlti, ↓reduceIte, hsub_nat]
          rw [h1_i64]
          exact strip_wrapper_loop_eq b hb pfx.size (b.size - 1 - pfx.size) 1 (by omega) (by omega) (by omega)
        · have hnlti : ¬ ((pfx.size : Int) < ((b.size - 1 : Nat) : Int)) := by omega
          have hrem0 : b.size - 1 - pfx.size = 0 := by omega
          simp only [hnlti, ↓reduceIte, hrem0, parenScanAux, h1_i64]
      rw [hloop_res, result_bind_ok]
      cases hscan : parenScanAux b pfx.size (b.size - 1 - pfx.size) 1 with
      | none =>
        dsimp only; rw [result_pure_eq]
      | some d =>
        dsimp only
        obtain ⟨hd1, hdle⟩ := parenScanAux_bounds b pfx.size (b.size - 1 - pfx.size) 1 d (by omega) hscan
        cases hd : d with
        | zero => omega
        | succ d' =>
          cases d' with
          | zero =>
            -- d = 1
            have hne1 : (Int64.ofInt ((1 : Nat) : Int) != (1 : I64)) = false := by rw [h1_i64]; decide
            simp only [hne1, Bool.false_eq_true, ↓reduceIte]
            rw [result_bind_ok, result_bind_ok]
            have hsub := sliceSub_ok_toInt b (Int64.ofInt (pfx.size : Int))
              (Int64.ofInt (b.size : Int) - (1 : I64)) pfx.size (b.size - 1) hlo hhi (by omega) (by omega)
            rw [hsub, result_bind_ok]
            have hinner_sz : (odinStringTrimSpace (b.extract pfx.size (b.size - 1))).size ≤ b.size := by
              have h1 := trimSpace_size_le (b.extract pfx.size (b.size - 1))
              rw [Array.size_extract] at h1
              omega
            generalize odinStringTrimSpace (b.extract pfx.size (b.size - 1)) = inner at hinner_sz ⊢
            rw [sliceLen_ok inner (by omega), result_bind_ok]
            by_cases h0 : inner.size = 0
            · have h0t : (inner.size == 0) = true := beq_iff_eq.mpr h0
              have hi0 : (Int64.ofInt (inner.size : Int) == (0 : I64)) = true := by rw [h0, h0_i64]; rfl
              simp only [h0t, hi0, ↓reduceIte, result_pure_eq]
            · have h0f : (inner.size == 0) = false := beq_false_of_ne h0
              have hi0 : (Int64.ofInt (inner.size : Int) == (0 : I64)) = false := by
                apply beq_false_of_ne
                intro heq
                have hti := congrArg Int64.toInt heq
                rw [int64_toInt_ofInt_nat (by omega)] at hti
                have h0t : (0 : I64).toInt = 0 := rfl
                omega
              simp only [h0f, hi0, Bool.false_eq_true, ↓reduceIte, result_pure_eq]
          | succ d'' =>
            have hneq : Int64.ofInt ((d'' + 1 + 1 : Nat) : Int) ≠ (1 : I64) := by
              intro heq
              have hti := congrArg Int64.toInt heq
              rw [int64_toInt_ofInt_nat (by omega)] at hti
              have h1t : (1 : I64).toInt = 1 := rfl
              omega
            have hne1 : (Int64.ofInt ((d'' + 1 + 1 : Nat) : Int) != (1 : I64)) = true := by
              rw [bne, beq_false_of_ne hneq]; rfl
            simp only [hne1, ↓reduceIte, result_pure_eq]

private theorem stripWrapperSpec_true_inv {b pfx : OdinString}
    (hp_pos : 1 ≤ pfx.size) (hp_ne : pfx[pfx.size - 1]'(by omega) ≠ (41 : U8))
    (h : (stripWrapperSpec b pfx).2 = true) :
    (stripWrapperSpec b pfx).1 = odinStringTrimSpace (b.extract pfx.size (b.size - 1)) ∧
    (stripWrapperSpec b pfx).1.size + pfx.size + 1 ≤ b.size := by
  unfold stripWrapperSpec at h ⊢
  cases hcond : (!(hasPrefixSpec b pfx) || !(hasSuffixSpec b sCloseParen)) with
  | true => simp only [hcond, ↓reduceIte] at h; cases h
  | false =>
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h ⊢
    have h1 : hasPrefixSpec b pfx = true := by
      cases hp : hasPrefixSpec b pfx <;> simp [hp] at hcond; rfl
    have h2 : hasSuffixSpec b sCloseParen = true := by
      cases hs : hasSuffixSpec b sCloseParen <;> simp [h1, hs] at hcond; rfl
    have hmin : pfx.size + 1 ≤ b.size := hasPrefix_hasSuffix_min_size h1 h2 hp_pos rfl hp_ne
    cases hsc : parenScanAux b pfx.size (b.size - 1 - pfx.size) 1 with
    | none => rw [hsc] at h; cases h
    | some d =>
      rw [hsc] at h
      cases d with
      | zero => cases h
      | succ d' =>
        cases d' with
        | zero =>
          cases h0 : ((odinStringTrimSpace (b.extract pfx.size (b.size - 1))).size == 0) with
          | true => simp only [h0, ↓reduceIte] at h; cases h
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨trivial, ?_⟩
            have htr := trimSpace_size_le (b.extract pfx.size (b.size - 1))
            rw [Array.size_extract] at htr
            omega
        | succ _ => cases h

private theorem unwrapStep_shrink (b b' : OdinString) (h : unwrapStep b = some b') :
    b'.size + 10 ≤ b.size := by
  unfold unwrapStep at h
  cases h1 : (stripWrapperSpec b sNullableOpen).2 with
  | true =>
    simp only [h1, ↓reduceIte, Option.some.injEq] at h
    subst h
    have hinv := (stripWrapperSpec_true_inv (by decide) (by decide) h1).2
    have hsz : sNullableOpen.size = 9 := rfl
    omega
  | false =>
    simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : (stripWrapperSpec b sLowCardOpen).2 with
    | true =>
      simp only [h2, ↓reduceIte, Option.some.injEq] at h
      subst h
      have hinv := (stripWrapperSpec_true_inv (by decide) (by decide) h2).2
      have hsz : sLowCardOpen.size = 15 := rfl
      omega
    | false => simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h

private def unwrapBodyStep (b : OdinString) : Result (LoopStep OdinString OdinString) := do
  let __tup_14 := (← strip_wrapper b sNullableOpen)
  if __tup_14.2 then
    return LoopStep.cont __tup_14.1
  let __tup_16 := (← strip_wrapper b sLowCardOpen)
  if __tup_16.2 then
    return LoopStep.cont __tup_16.1
  return LoopStep.brk b

private theorem unwrapBodyStep_eq (b : OdinString) (hb : (b.size : Int) ≤ i64MaxInt) :
    unwrapBodyStep b =
      .ok (match unwrapStep b with
        | some b' => LoopStep.cont b'
        | none => LoopStep.brk b) := by
  have hnp : (sNullableOpen.size : Int) ≤ i64MaxInt := by unfold sNullableOpen i64MaxInt; decide
  have hlp : (sLowCardOpen.size : Int) ≤ i64MaxInt := by unfold sLowCardOpen i64MaxInt; decide
  have hnp_ne : sNullableOpen[sNullableOpen.size - 1]'(by unfold sNullableOpen; decide) ≠ (41 : U8) := by
    unfold sNullableOpen; decide
  have hlp_ne : sLowCardOpen[sLowCardOpen.size - 1]'(by unfold sLowCardOpen; decide) ≠ (41 : U8) := by
    unfold sLowCardOpen; decide
  unfold unwrapBodyStep unwrapStep
  dsimp only
  rw [strip_wrapper_exact b sNullableOpen hb hnp (by unfold sNullableOpen; decide) hnp_ne, result_bind_ok]
  cases h1 : (stripWrapperSpec b sNullableOpen).2 with
  | true => simp only [↓reduceIte, result_pure_eq]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [strip_wrapper_exact b sLowCardOpen hb hlp (by unfold sLowCardOpen; decide) hlp_ne, result_bind_ok]
    cases h2 : (stripWrapperSpec b sLowCardOpen).2 with
    | true => simp only [↓reduceIte, result_pure_eq]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, result_pure_eq]

private theorem unwrapLoopSpec_fuel_indep (b : OdinString) (n m : Nat)
    (hn : b.size / 10 + 1 ≤ n) (hm : b.size / 10 + 1 ≤ m) :
    unwrapLoopSpec n b = unwrapLoopSpec m b := by
  induction n generalizing b m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      unfold unwrapLoopSpec
      cases hst : unwrapStep b with
      | none => rfl
      | some b' =>
        have hsh := unwrapStep_shrink b b' hst
        exact ih b' m (by omega) (by omega)

private theorem unwrapLoopSpec_fixed_and_size (b : OdinString) (n : Nat)
    (hn : b.size / 10 + 1 ≤ n) :
    unwrapStep (unwrapLoopSpec n b) = none ∧ (unwrapLoopSpec n b).size ≤ b.size := by
  induction n generalizing b with
  | zero => omega
  | succ n ih =>
    unfold unwrapLoopSpec
    cases hst : unwrapStep b with
    | none => exact ⟨hst, Nat.le_refl _⟩
    | some b' =>
      have hsh := unwrapStep_shrink b b' hst
      obtain ⟨hfx, hsz⟩ := ih b' (by omega)
      exact ⟨hfx, by dsimp only; omega⟩

private theorem unwrapLoopSpec_preserves_ascii_trimmed (b : OdinString) (n : Nat)
    (hasc : isAsciiStr b) (htrim : odinStringTrimSpace b = b) :
    isAsciiStr (unwrapLoopSpec n b) ∧ odinStringTrimSpace (unwrapLoopSpec n b) = unwrapLoopSpec n b := by
  induction n generalizing b with
  | zero => exact ⟨hasc, htrim⟩
  | succ n ih =>
    unfold unwrapLoopSpec
    cases hst : unwrapStep b with
    | none => exact ⟨hasc, htrim⟩
    | some b' =>
      have hb'_inv : isAsciiStr b' ∧ odinStringTrimSpace b' = b' := by
        unfold unwrapStep at hst
        cases h1 : (stripWrapperSpec b sNullableOpen).2 with
        | true =>
          simp only [h1, ↓reduceIte, Option.some.injEq] at hst
          subst hst
          rw [(stripWrapperSpec_true_inv (by decide) (by decide) h1).1]
          exact ⟨isAscii_trimSpace (isAscii_extract hasc _ _), trimSpace_idem_ascii _ (isAscii_extract hasc _ _)⟩
        | false =>
          simp only [h1, Bool.false_eq_true, ↓reduceIte] at hst
          cases h2 : (stripWrapperSpec b sLowCardOpen).2 with
          | true =>
            simp only [h2, ↓reduceIte, Option.some.injEq] at hst
            subst hst
            rw [(stripWrapperSpec_true_inv (by decide) (by decide) h2).1]
            exact ⟨isAscii_trimSpace (isAscii_extract hasc _ _), trimSpace_idem_ascii _ (isAscii_extract hasc _ _)⟩
          | false => simp only [h2, Bool.false_eq_true, ↓reduceIte] at hst; cases hst
      exact ih b' hb'_inv.1 hb'_inv.2

private theorem unwrap_whileLoop_eq (fuel : Nat) (b : OdinString)
    (hb : (b.size : Int) ≤ i64MaxInt) (hfuel : b.size / 10 + 1 ≤ fuel) :
    whileLoop fuel (fun (_ : OdinString) => pure true) unwrapBodyStep b =
      .ok (LoopOut.done (unwrapLoopSpec fuel b)) := by
  induction fuel generalizing b with
  | zero => omega
  | succ fuel ih =>
    unfold whileLoop
    simp only [result_pure_eq, result_bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [unwrapBodyStep_eq b hb, result_bind_ok]
    unfold unwrapLoopSpec
    cases hst : unwrapStep b with
    | none => rfl
    | some b' =>
      have hsh := unwrapStep_shrink b b' hst
      exact ih b' (by omega) (by omega)

/-- Theorem 2: `clickhouse.odin:unwrap_type` matches `unwrapTypeSpec` for all bounded inputs and
all `fuel ≥ t.size / 10 + 1` (proving strict termination in `≤ t.size / 10 + 1` iterations),
never increases length, reaches a wrapper-free fixed point, is idempotent on all ASCII strings
(terminating in 1 step on any already-unwrapped ASCII result!), and handles nested wrappers. -/
theorem unwrap_type_exact_termination_and_idempotence :
    (∀ (fuel : Nat) (t : OdinString),
      (t.size : Int) ≤ i64MaxInt → t.size / 10 + 1 ≤ fuel →
      unwrap_type fuel t = .ok (unwrapTypeSpec t) ∧
      (unwrapTypeSpec t).size ≤ t.size ∧
      unwrapStep (unwrapTypeSpec t) = none) ∧
    (∀ (fuel' : Nat) (t : OdinString),
      isAsciiStr t → (t.size : Int) ≤ i64MaxInt → 1 ≤ fuel' →
      unwrap_type fuel' (unwrapTypeSpec t) = .ok (unwrapTypeSpec t)) ∧
    -- Golden nested wrapper witnesses
    unwrap_type 4 sNullInt32 = .ok sInt32 ∧
    unwrap_type 4 wLowCardStr = .ok sString ∧
    unwrap_type 4 wLowCardNullInt64 = .ok sInt64 ∧
    unwrap_type 4 wNullLowCardFloat64 = .ok sFloat64 ∧
    unwrap_type 5 wSpacedNestedUInt32 = .ok sUInt32 := by
  have hmain : ∀ (fuel : Nat) (t : OdinString),
      (t.size : Int) ≤ i64MaxInt → t.size / 10 + 1 ≤ fuel →
      unwrap_type fuel t = .ok (unwrapTypeSpec t) ∧
      (unwrapTypeSpec t).size ≤ t.size ∧
      unwrapStep (unwrapTypeSpec t) = none := by
    intro fuel t hmax hfuel
    have htr_sz := trimSpace_size_le t
    have htr_max : ((odinStringTrimSpace t).size : Int) ≤ i64MaxInt := by omega
    have htr_fuel : (odinStringTrimSpace t).size / 10 + 1 ≤ fuel := by omega
    have hwl := unwrap_whileLoop_eq fuel (odinStringTrimSpace t) htr_max htr_fuel
    have hind : unwrapLoopSpec fuel (odinStringTrimSpace t) = unwrapTypeSpec t := by
      unfold unwrapTypeSpec
      exact unwrapLoopSpec_fuel_indep (odinStringTrimSpace t) fuel (t.size / 10 + 1) htr_fuel (by omega)
    obtain ⟨hfx, hsz⟩ := unwrapLoopSpec_fixed_and_size (odinStringTrimSpace t) (t.size / 10 + 1) (by omega)
    refine ⟨?_, by unfold unwrapTypeSpec; omega, hfx⟩
    unfold unwrap_type
    change (do
      match ← whileLoop fuel (fun (_ : OdinString) => pure true) unwrapBodyStep (odinStringTrimSpace t) with
      | .ret r => return r
      | .done b => return b) = .ok (unwrapTypeSpec t)
    rw [hwl, result_bind_ok]
    dsimp only
    rw [result_pure_eq, hind]
  have hidem : ∀ (fuel' : Nat) (t : OdinString),
      isAsciiStr t → (t.size : Int) ≤ i64MaxInt → 1 ≤ fuel' →
      unwrap_type fuel' (unwrapTypeSpec t) = .ok (unwrapTypeSpec t) := by
    intro fuel' t hasc hmax hfuel'
    obtain ⟨_, hsz, hfx⟩ := hmain (t.size / 10 + 1) t hmax (Nat.le_refl _)
    have htr_asc := isAscii_trimSpace hasc
    have htr_idem := trimSpace_idem_ascii t hasc
    have hres_trim := (unwrapLoopSpec_preserves_ascii_trimmed (odinStringTrimSpace t) (t.size / 10 + 1) htr_asc htr_idem).2
    have hres_max : ((unwrapTypeSpec t).size : Int) ≤ i64MaxInt := by omega
    unfold unwrap_type
    change (do
      match ← whileLoop fuel' (fun (_ : OdinString) => pure true) unwrapBodyStep (odinStringTrimSpace (unwrapTypeSpec t)) with
      | .ret r => return r
      | .done b => return b) = .ok (unwrapTypeSpec t)
    rw [show odinStringTrimSpace (unwrapTypeSpec t) = unwrapTypeSpec t from hres_trim]
    cases fuel' with
    | zero => omega
    | succ k =>
      unfold whileLoop
      simp only [result_pure_eq, result_bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [unwrapBodyStep_eq (unwrapTypeSpec t) hres_max, hfx, result_bind_ok]
      dsimp only
      rw [result_bind_ok]
  refine ⟨hmain, hidem, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [(hmain _ _ (by unfold i64MaxInt; decide) (by decide)).1]
    decide +kernel

/-! ## Type classifiers (`is_int_type`, `is_float_type`, `is_timestamp_type`, `ch_type`) -/

/-- Theorem 3: `is_int_type`, `is_float_type`, `is_timestamp_type`, and `ch_type` match their
exact reference specs, and the three ClickHouse primitive classifiers (`int`, `float`, `timestamp`)
are universally pairwise disjoint. -/
theorem clickhouse_type_classifiers_exact_and_disjoint :
    (∀ t : OdinString, is_int_type t = .ok (isIntTypeSpec t)) ∧
    (∀ t : OdinString, is_float_type t = .ok (isFloatTypeSpec t)) ∧
    (∀ t : OdinString, (t.size : Int) ≤ i64MaxInt → is_timestamp_type t = .ok (isTimestampTypeSpec t)) ∧
    (∀ t : OdinString, ¬ (is_int_type t = .ok true ∧ is_float_type t = .ok true)) ∧
    (∀ t : OdinString, (t.size : Int) ≤ i64MaxInt →
      ¬ (is_int_type t = .ok true ∧ is_timestamp_type t = .ok true)) ∧
    (∀ t : OdinString, (t.size : Int) ≤ i64MaxInt →
      ¬ (is_float_type t = .ok true ∧ is_timestamp_type t = .ok true)) ∧
    (∀ (fuel : Nat) (t : OdinString), (t.size : Int) ≤ i64MaxInt → t.size / 10 + 1 ≤ fuel →
      ch_type fuel t = .ok (chTypeSpec t)) := by
  have hint : ∀ t : OdinString, is_int_type t = .ok (isIntTypeSpec t) := by
    intro t
    unfold is_int_type isIntTypeSpec
    change (if (t == sInt8 || t == sInt16 || t == sInt32 || t == sInt64 || t == sInt128 || t == sInt256 ||
                t == sUInt8 || t == sUInt16 || t == sUInt32 || t == sUInt64 || t == sUInt128 || t == sUInt256) = true
            then Result.ok true else Result.ok false) = _
    cases (t == sInt8 || t == sInt16 || t == sInt32 || t == sInt64 || t == sInt128 || t == sInt256 ||
           t == sUInt8 || t == sUInt16 || t == sUInt32 || t == sUInt64 || t == sUInt128 || t == sUInt256) <;> rfl
  have hflt : ∀ t : OdinString, is_float_type t = .ok (isFloatTypeSpec t) := by
    intro t
    unfold is_float_type isFloatTypeSpec
    change (if (t == sFloat32 || t == sFloat64) = true then Result.ok true else Result.ok false) = _
    cases (t == sFloat32 || t == sFloat64) <;> rfl
  have hts : ∀ t : OdinString, (t.size : Int) ≤ i64MaxInt → is_timestamp_type t = .ok (isTimestampTypeSpec t) := by
    intro t ht
    have hdt : (sDateTimeOpen.size : Int) ≤ i64MaxInt := by unfold sDateTimeOpen i64MaxInt; decide
    have hdt64 : (sDateTime64Open.size : Int) ≤ i64MaxInt := by unfold sDateTime64Open i64MaxInt; decide
    unfold is_timestamp_type isTimestampTypeSpec
    change (((if (t == sDateTime) = true then pure true else strings_has_prefix t sDateTimeOpen) >>= fun __do_lift =>
      if (__do_lift || t == sDateTime64) = true then pure true else strings_has_prefix t sDateTime64Open)) = _
    cases h1 : (t == sDateTime) with
    | true =>
      simp only [↓reduceIte, Bool.true_or, result_pure_eq, result_bind_ok]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
      rw [strings_prefix_suffix_exact.1 t sDateTimeOpen ht hdt, result_bind_ok]
      cases h2 : hasPrefixSpec t sDateTimeOpen with
      | true =>
        simp only [Bool.true_or, ↓reduceIte, result_pure_eq]
      | false =>
        simp only [Bool.false_or]
        cases h3 : (t == sDateTime64) with
        | true => simp only [↓reduceIte, Bool.true_or, result_pure_eq]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          exact strings_prefix_suffix_exact.1 t sDateTime64Open ht hdt64
  have hdisj_if : ∀ t : OdinString, ¬ (is_int_type t = .ok true ∧ is_float_type t = .ok true) := by
    intro t ⟨hi, hf⟩
    rw [hint t] at hi; rw [hflt t] at hf
    have hi' := Result.ok.inj hi; have hf' := Result.ok.inj hf
    unfold isIntTypeSpec at hi'; unfold isFloatTypeSpec at hf'
    simp only [Bool.or_eq_true, beq_iff_eq] at hi' hf'
    rcases hf' with rfl | rfl
    all_goals
      rcases hi' with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
        exact absurd h (by decide)
  have hdisj_it : ∀ t : OdinString, (t.size : Int) ≤ i64MaxInt →
      ¬ (is_int_type t = .ok true ∧ is_timestamp_type t = .ok true) := by
    intro t ht ⟨hi, hts_ok⟩
    rw [hint t] at hi; rw [hts t ht] at hts_ok
    have hi' := Result.ok.inj hi; have hts' := Result.ok.inj hts_ok
    unfold isIntTypeSpec at hi'
    simp only [Bool.or_eq_true, beq_iff_eq] at hi'
    rcases hi' with (((((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) <;>
      exact absurd hts' (by decide +kernel)
  have hdisj_ft : ∀ t : OdinString, (t.size : Int) ≤ i64MaxInt →
      ¬ (is_float_type t = .ok true ∧ is_timestamp_type t = .ok true) := by
    intro t ht ⟨hf, hts_ok⟩
    rw [hflt t] at hf; rw [hts t ht] at hts_ok
    have hf' := Result.ok.inj hf; have hts' := Result.ok.inj hts_ok
    unfold isFloatTypeSpec at hf'
    simp only [Bool.or_eq_true, beq_iff_eq] at hf'
    rcases hf' with rfl | rfl <;> exact absurd hts' (by decide +kernel)
  have hch : ∀ (fuel : Nat) (t : OdinString), (t.size : Int) ≤ i64MaxInt → t.size / 10 + 1 ≤ fuel →
      ch_type fuel t = .ok (chTypeSpec t) := by
    intro fuel t ht hfuel
    unfold ch_type chTypeSpec
    rw [(unwrap_type_exact_termination_and_idempotence.1 fuel t ht hfuel).1, result_bind_ok,
        hint (unwrapTypeSpec t), result_bind_ok, result_pure_eq]
    rfl
  exact ⟨hint, hflt, hts, hdisj_if, hdisj_it, hdisj_ft, hch⟩

/-! ## `column_from_catalog` exact verification -/

private theorem schema_normalize_INTEGER : schema_normalize sINTEGER = .ok .INT := by
  unfold schema_normalize
  have hup : odinStringToUpper (odinStringTrimSpace sINTEGER) = .ok sINTEGER := by decide +kernel
  rw [hup, result_bind_ok]
  have hib : odinStringIndexByte sINTEGER (40 : U8) = .ok (-1 : I64) := by
    unfold odinStringIndexByte
    have hgt : ¬ ((sINTEGER.size : Int) > i64MaxInt) := by unfold sINTEGER i64MaxInt; decide
    simp only [hgt, ↓reduceIte]
    have haux : odinStringIndexByteAux sINTEGER (40 : U8) 0 = (-1 : I64) := by
      unfold odinStringIndexByteAux; simp [sINTEGER]
      unfold odinStringIndexByteAux; simp
      unfold odinStringIndexByteAux; simp
      unfold odinStringIndexByteAux; simp
      unfold odinStringIndexByteAux; simp
      unfold odinStringIndexByteAux; simp
      unfold odinStringIndexByteAux; simp
      unfold odinStringIndexByteAux; simp
    rw [haux]
  dsimp only
  rw [hib, result_bind_ok]
  decide +kernel

private theorem schema_normalize_TEXT : schema_normalize sTEXT = .ok .TEXT := by
  unfold schema_normalize
  have hup : odinStringToUpper (odinStringTrimSpace sTEXT) = .ok sTEXT := by decide +kernel
  rw [hup, result_bind_ok]
  have hib : odinStringIndexByte sTEXT (40 : U8) = .ok (-1 : I64) := by
    unfold odinStringIndexByte
    have hgt : ¬ ((sTEXT.size : Int) > i64MaxInt) := by unfold sTEXT i64MaxInt; decide
    simp only [hgt, ↓reduceIte]
    have haux : odinStringIndexByteAux sTEXT (40 : U8) 0 = (-1 : I64) := by
      unfold odinStringIndexByteAux; simp [sTEXT]
      unfold odinStringIndexByteAux; simp
      unfold odinStringIndexByteAux; simp
      unfold odinStringIndexByteAux; simp
      unfold odinStringIndexByteAux; simp
    rw [haux]
  dsimp only
  rw [hib, result_bind_ok]
  decide +kernel

/-! ## `is_nullable_type` exact verification -/

private def isNullableBodyStep (b : OdinString) : Result (LoopStep OdinString OdinBool) := do
  let __tup_25 := (← strip_wrapper b sNullableOpen)
  if __tup_25.2 then
    return LoopStep.ret true
  let __tup_26 := (← strip_wrapper b sLowCardOpen)
  if __tup_26.2 then
    return LoopStep.cont __tup_26.1
  return LoopStep.brk b

private theorem isNullableBodyStep_eq (b : OdinString) (hb : (b.size : Int) ≤ i64MaxInt) :
    isNullableBodyStep b =
      .ok (if (stripWrapperSpec b sNullableOpen).2 then LoopStep.ret true
           else if (stripWrapperSpec b sLowCardOpen).2 then LoopStep.cont (stripWrapperSpec b sLowCardOpen).1
           else LoopStep.brk b) := by
  have hnp : (sNullableOpen.size : Int) ≤ i64MaxInt := by unfold sNullableOpen i64MaxInt; decide
  have hlp : (sLowCardOpen.size : Int) ≤ i64MaxInt := by unfold sLowCardOpen i64MaxInt; decide
  have hnp_ne : sNullableOpen[sNullableOpen.size - 1]'(by unfold sNullableOpen; decide) ≠ (41 : U8) := by
    unfold sNullableOpen; decide
  have hlp_ne : sLowCardOpen[sLowCardOpen.size - 1]'(by unfold sLowCardOpen; decide) ≠ (41 : U8) := by
    unfold sLowCardOpen; decide
  unfold isNullableBodyStep
  dsimp only
  rw [strip_wrapper_exact b sNullableOpen hb hnp (by unfold sNullableOpen; decide) hnp_ne, result_bind_ok]
  cases h1 : (stripWrapperSpec b sNullableOpen).2 with
  | true => simp only [↓reduceIte, result_pure_eq]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [strip_wrapper_exact b sLowCardOpen hb hlp (by unfold sLowCardOpen; decide) hlp_ne, result_bind_ok]
    cases h2 : (stripWrapperSpec b sLowCardOpen).2 with
    | true => simp only [↓reduceIte, result_pure_eq]
    | false => simp only [Bool.false_eq_true, ↓reduceIte, result_pure_eq]

private theorem isNullableLoopSpec_fuel_indep (b : OdinString) (n m : Nat)
    (hn : b.size / 16 + 1 ≤ n) (hm : b.size / 16 + 1 ≤ m) :
    isNullableLoopSpec n b = isNullableLoopSpec m b := by
  induction n generalizing b m with
  | zero => omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      unfold isNullableLoopSpec
      cases h1 : (stripWrapperSpec b sNullableOpen).2 with
      | true => simp only [↓reduceIte]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases h2 : (stripWrapperSpec b sLowCardOpen).2 with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true =>
          simp only [↓reduceIte]
          have hsh := (stripWrapperSpec_true_inv (by decide) (by decide) h2).2
          have hsz : sLowCardOpen.size = 15 := rfl
          exact ih _ m (by omega) (by omega)

private theorem is_nullable_whileLoop_eq (fuel : Nat) (b : OdinString)
    (hb : (b.size : Int) ≤ i64MaxInt) (hfuel : b.size / 16 + 1 ≤ fuel) :
    (do
      match ← whileLoop fuel (fun (_ : OdinString) => pure true) isNullableBodyStep b with
      | .ret r => return r
      | .done _ => return false) =
    .ok (isNullableLoopSpec fuel b) := by
  induction fuel generalizing b with
  | zero => omega
  | succ fuel ih =>
    unfold whileLoop isNullableLoopSpec
    simp only [result_pure_eq, result_bind_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [isNullableBodyStep_eq b hb, result_bind_ok]
    cases h1 : (stripWrapperSpec b sNullableOpen).2 with
    | true =>
      simp only [↓reduceIte, result_bind_ok]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases h2 : (stripWrapperSpec b sLowCardOpen).2 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok]
      | true =>
        simp only [↓reduceIte]
        have hsh := (stripWrapperSpec_true_inv (by decide) (by decide) h2).2
        have hsz : sLowCardOpen.size = 15 := rfl
        exact ih _ (by omega) (by omega)

private theorem is_nullable_type_exact (fuel : Nat) (t : OdinString)
    (hmax : (t.size : Int) ≤ i64MaxInt) (hfuel : t.size / 16 + 1 ≤ fuel) :
    is_nullable_type fuel t = .ok (isNullableTypeSpec t) := by
  have htr_sz := trimSpace_size_le t
  have htr_max : ((odinStringTrimSpace t).size : Int) ≤ i64MaxInt := by omega
  have htr_fuel : (odinStringTrimSpace t).size / 16 + 1 ≤ fuel := by omega
  have hwl := is_nullable_whileLoop_eq fuel (odinStringTrimSpace t) htr_max htr_fuel
  have hind : isNullableLoopSpec fuel (odinStringTrimSpace t) = isNullableTypeSpec t := by
    unfold isNullableTypeSpec
    exact isNullableLoopSpec_fuel_indep (odinStringTrimSpace t) fuel (t.size / 16 + 1) htr_fuel (by omega)
  unfold is_nullable_type
  change (do
    match ← whileLoop fuel (fun (_ : OdinString) => pure true) isNullableBodyStep (odinStringTrimSpace t) with
    | .ret r => return r
    | .done _ => return false) = .ok (isNullableTypeSpec t)
  rw [hwl, hind]

/-- Theorem 4: `clickhouse.odin:column_from_catalog` (patched) matches `columnFromCatalogSpec`
unconditionally for all bounded `data_type` strings (even non-ASCII!) when `fuel ≥ data_type.size / 10 + 1`. -/
theorem column_from_catalog_exact (fuel : Nat) (name data_type unused : OdinString)
    (hmax : (data_type.size : Int) ≤ i64MaxInt) (hfuel : data_type.size / 10 + 1 ≤ fuel) :
    column_from_catalog fuel name data_type unused = .ok (columnFromCatalogSpec name data_type) := by
  unfold column_from_catalog columnFromCatalogSpec
  rw [clickhouse_type_classifiers_exact_and_disjoint.2.2.2.2.2.2 fuel data_type hmax hfuel, result_bind_ok]
  unfold chTypeSpec
  have hfuel16 : data_type.size / 16 + 1 ≤ fuel := by omega
  cases h : isIntTypeSpec (unwrapTypeSpec data_type) with
  | true =>
    simp only [↓reduceIte, schema_normalize_INTEGER, result_bind_ok]
    rw [is_nullable_type_exact fuel data_type hmax hfuel16, result_bind_ok, result_pure_eq]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, schema_normalize_TEXT, result_bind_ok]
    rw [is_nullable_type_exact fuel data_type hmax hfuel16, result_bind_ok, result_pure_eq]

/-! ## `translate` exact verification & size bound -/

private theorem replaceAllLoop_size_le (s old new_ : Array UInt8) (k : Nat)
    (hk : 1 ≤ k) (hnew : new_.size ≤ k * old.size)
    (i : Nat) (acc : Array UInt8) (ch : Bool) (rem : Nat) :
    (odinStringReplaceAllLoop s old new_ i acc ch rem).1.size ≤ acc.size + k * (s.size - i) := by
  induction rem generalizing i acc ch with
  | zero =>
    simp [odinStringReplaceAllLoop]
  | succ rem ih =>
    unfold odinStringReplaceAllLoop
    split
    · rename_i hi
      split
      · rename_i hm
        have hle : i + old.size ≤ s.size := of_decide_eq_true (Bool.and_eq_true_iff.mp hm).1
        have hrec := ih (i + old.size) (acc ++ new_) true
        rw [Array.size_append] at hrec
        have hmul : k * old.size + k * (s.size - (i + old.size)) = k * (s.size - i) := by
          rw [← Nat.mul_add]
          congr 1; omega
        omega
      · have hrec := ih (i + 1) (acc.push (s[i]'hi)) ch
        rw [Array.size_push] at hrec
        have hmul : k * 1 + k * (s.size - (i + 1)) = k * (s.size - i) := by
          rw [← Nat.mul_add]
          congr 1; omega
        omega
    · simp

private theorem odinStringReplaceAll_spec (s old new_ : OdinString) (k : Nat)
    (hk : 1 ≤ k) (hold : 1 ≤ old.size) (hne : old ≠ new_) (hnew : new_.size ≤ k * old.size)
    (hs : (s.size : Int) ≤ i64MaxInt) (ho : (old.size : Int) ≤ i64MaxInt)
    (hn : (new_.size : Int) ≤ i64MaxInt) (hout : ((k * s.size : Nat) : Int) ≤ i64MaxInt) :
    ∃ ch : Bool, odinStringReplaceAll s old new_ = .ok (replaceAllSpec s old new_, ch) ∧
      (replaceAllSpec s old new_).size ≤ k * s.size := by
  unfold odinStringReplaceAll replaceAllSpec
  have h1 : (old.size == 0) = false := beq_false_of_ne (by omega)
  have h2 : (((s.size : Int) > i64MaxInt) || ((old.size : Int) > i64MaxInt) ||
             ((new_.size : Int) > i64MaxInt)) = false := by
    have ha : ¬ ((s.size : Int) > i64MaxInt) := by omega
    have hb : ¬ ((old.size : Int) > i64MaxInt) := by omega
    have hc : ¬ ((new_.size : Int) > i64MaxInt) := by omega
    simp only [decide_eq_false ha, decide_eq_false hb, decide_eq_false hc, Bool.or_false]
  have h3 : (old == new_) = false := beq_false_of_ne hne
  simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  have hsz_le := replaceAllLoop_size_le s old new_ k hk hnew 0 #[] false s.size
  simp only [Array.size_empty, Nat.zero_add, Nat.sub_zero] at hsz_le
  have h4 : ¬ (((odinStringReplaceAllLoop s old new_ 0 #[] false s.size).1.size : Int) > i64MaxInt) := by omega
  simp only [h4, ↓reduceIte]
  exact ⟨(odinStringReplaceAllLoop s old new_ 0 #[] false s.size).2, rfl, hsz_le⟩

private theorem wSeedSql_pass1 : replaceAllSpec wSeedSql sIntPK sInt32 = wSeedSqlS1 := by decide +kernel
private theorem wSeedSql_pass2 : replaceAllSpec wSeedSqlS1 sINTEGER sNullInt32 = wSeedSqlS2 := by decide +kernel
private theorem wSeedSql_pass3 : replaceAllSpec wSeedSqlS2 sTEXT sString = wSeedSqlS3 := by decide +kernel
private theorem wSeedSql_pass4 : replaceAllSpec wSeedSqlS3 sNlParen sNlParenMem = wSeedSqlOut := by decide +kernel

/-- Theorem 5: `clickhouse.odin:translate` matches `translateSpec` on all SQL scripts with
`54 * sql.size ≤ i64MaxInt`, bounds output growth by `54 * sql.size`, and translates SQLite seed
DDL cleanly onto ClickHouse `Memory` engine DDL. -/
theorem translate_exact_and_golden :
    (∀ sql : OdinString, ((54 * sql.size : Nat) : Int) ≤ i64MaxInt →
      translate sql = .ok (translateSpec sql) ∧ (translateSpec sql).size ≤ 54 * sql.size) ∧
    translate wSeedSql = .ok wSeedSqlOut := by
  have hmain : ∀ sql : OdinString, ((54 * sql.size : Nat) : Int) ≤ i64MaxInt →
      translate sql = .ok (translateSpec sql) ∧ (translateSpec sql).size ≤ 54 * sql.size := by
    intro sql hmax
    obtain ⟨c1, hr1, hs1⟩ := odinStringReplaceAll_spec sql sIntPK sInt32 1
      (by omega) (by decide) (by decide) (by decide) (by omega)
      (by unfold sIntPK i64MaxInt; decide) (by unfold sInt32 i64MaxInt; decide) (by omega)
    obtain ⟨c2, hr2, hs2⟩ := odinStringReplaceAll_spec (replaceAllSpec sql sIntPK sInt32) sINTEGER sNullInt32 3
      (by omega) (by decide) (by decide) (by decide) (by omega)
      (by unfold sINTEGER i64MaxInt; decide) (by unfold sNullInt32 i64MaxInt; decide) (by omega)
    obtain ⟨c3, hr3, hs3⟩ := odinStringReplaceAll_spec (replaceAllSpec (replaceAllSpec sql sIntPK sInt32) sINTEGER sNullInt32) sTEXT sString 2
      (by omega) (by decide) (by decide) (by decide) (by omega)
      (by unfold sTEXT i64MaxInt; decide) (by unfold sString i64MaxInt; decide) (by omega)
    obtain ⟨c4, hr4, hs4⟩ := odinStringReplaceAll_spec
      (replaceAllSpec (replaceAllSpec (replaceAllSpec sql sIntPK sInt32) sINTEGER sNullInt32) sTEXT sString)
      sNlParen sNlParenMem 9
      (by omega) (by decide) (by decide) (by decide) (by omega)
      (by unfold sNlParen i64MaxInt; decide) (by unfold sNlParenMem i64MaxInt; decide) (by omega)
    refine ⟨?_, by unfold translateSpec; dsimp only; omega⟩
    unfold translate translateSpec
    change (do
      let t1 ← odinStringReplaceAll sql sIntPK sInt32
      let t2 ← odinStringReplaceAll t1.1 sINTEGER sNullInt32
      let t3 ← odinStringReplaceAll t2.1 sTEXT sString
      let t4 ← odinStringReplaceAll t3.1 sNlParen sNlParenMem
      pure t4.1) = _
    rw [hr1, result_bind_ok, hr2, result_bind_ok, hr3, result_bind_ok, hr4, result_bind_ok, result_pure_eq]
  refine ⟨hmain, ?_⟩
  rw [(hmain wSeedSql (by unfold wSeedSql i64MaxInt; decide)).1]
  unfold translateSpec
  dsimp only
  rw [wSeedSql_pass1, wSeedSql_pass2, wSeedSql_pass3, wSeedSql_pass4]

/-! ## Machine-checked fix-correctness theorems for patched `clickhouse.odin` -/

/-- Theorem 6: Machine-checked fix-correctness proofs verifying all Stage 23 ClickHouse wrapper,
nullability, and timestamp bugs are eliminated in patched `clickhouse.odin`:
1. **`unwrap_type` validates balanced parentheses & non-empty inner body**:
   - `"Nullable(Int32), Nullable(Int64)"` is left untouched (no corruption!).
   - `"Nullable(Int32))"` is left untouched (unbalanced extra closing paren rejected!).
   - `"Nullable()"` is left untouched (empty wrapper rejected!).
2. **`column_from_catalog` detects `Nullable(...)` accurately through `is_nullable_type`**:
   - `LowCardinality(Nullable(Int32))` → `typ = .INT, nullable = true`!
   - `" Nullable(Int32)"` → `typ = .INT, nullable = true`!
   - Malformed unclosed `"Nullable(Int32"` → `typ = .TEXT, nullable = false`!
3. **`is_timestamp_type` strictly matches `DateTime`/`DateTime(...)`/`DateTime64`/`DateTime64(...)`**:
   - `"DateTimeBogus"` → `false` (false positive eliminated!).
   - `"DateTime"`, `"DateTime64(3)"` → `true`. -/
theorem clickhouse_bugfixes :
    -- Fix 1: `unwrap_type` rejects multi-paren / unbalanced / empty wrappers without corrupting them
    unwrap_type 5 wMultiNullable = .ok wMultiNullable ∧
    unwrap_type 4 wExtraCloseParen = .ok wExtraCloseParen ∧
    unwrap_type 4 wEmptyNullable = .ok wEmptyNullable ∧
    -- Fix 2: `column_from_catalog` accurate nullability on `LowCardinality(Nullable(...))`, whitespace, unclosed paren
    column_from_catalog 5 wCol wLowCardNullInt32 #[] = .ok { name := wCol, typ := .INT, nullable := true } ∧
    column_from_catalog 4 wCol wSpacedNullInt32 #[] = .ok { name := wCol, typ := .INT, nullable := true } ∧
    column_from_catalog 4 wCol wUnclosedNullInt32 #[] = .ok { name := wCol, typ := .TEXT, nullable := false } ∧
    -- Fix 3: `is_timestamp_type` rejects `"DateTimeBogus"` and accepts valid `DateTime` / `DateTime64(3)`
    is_timestamp_type wDateTimeBogus = .ok false ∧
    is_timestamp_type sDateTime = .ok true ∧
    is_timestamp_type wDateTime64_3 = .ok true := by
  have hu := unwrap_type_exact_termination_and_idempotence.1
  have hts := clickhouse_type_classifiers_exact_and_disjoint.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(hu 5 wMultiNullable (by unfold i64MaxInt; decide) (by decide)).1]; decide +kernel
  · rw [(hu 4 wExtraCloseParen (by unfold i64MaxInt; decide) (by decide)).1]; decide +kernel
  · rw [(hu 4 wEmptyNullable (by unfold i64MaxInt; decide) (by decide)).1]; decide +kernel
  · rw [column_from_catalog_exact 5 wCol wLowCardNullInt32 #[] (by unfold i64MaxInt; decide) (by decide)]; decide +kernel
  · rw [column_from_catalog_exact 4 wCol wSpacedNullInt32 #[] (by unfold i64MaxInt; decide) (by decide)]; decide +kernel
  · rw [column_from_catalog_exact 4 wCol wUnclosedNullInt32 #[] (by unfold i64MaxInt; decide) (by decide)]; decide +kernel
  · rw [hts wDateTimeBogus (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hts sDateTime (by unfold i64MaxInt; decide)]; decide +kernel
  · rw [hts wDateTime64_3 (by unfold i64MaxInt; decide)]; decide +kernel

end TinyQueryVerified.Stage23ClickhouseProof
