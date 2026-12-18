import LeadinTrusted.Semantics
import TinyQueryVerified.Stage28ArrowCCaptured
import TinyQueryVerified.Stage28ArrowCSpec

open LeadinTrusted
open TinyQueryVerified.Stage28ArrowCCaptured
open TinyQueryVerified.Stage28ArrowCSpec

namespace TinyQueryVerified.Stage28ArrowCProof

private theorem result_pure_eq {α : Type} (x : α) :
    (pure x : Result α) = Result.ok x := rfl

private theorem result_bind_ok {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := rfl

private theorem cstringToString_size_le (bs : OdinString) :
    (odinCStringToString (some bs)).size ≤ bs.size := by
  unfold odinCStringToString
  simp only [Array.size_extract]
  omega

private theorem cstringLenAux_no_nul (bs : OdinString) (hno : noNulBytes bs) :
    ∀ rem i, i + rem = bs.size → odinCStringLenAux bs i rem = bs.size := by
  intro rem
  induction rem with
  | zero => intro i h; unfold odinCStringLenAux; omega
  | succ rem ih =>
    intro i h
    unfold odinCStringLenAux
    have hlt : i < bs.size := by omega
    have hne : (bs[i]'hlt == (0 : U8)) = false := beq_eq_false_iff_ne.mpr (hno i hlt)
    simp only [hlt, ↓reduceDIte, hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (i + 1) (by omega)

private theorem cstringToString_no_nul (bs : OdinString) (hno : noNulBytes bs) :
    odinCStringToString (some bs) = bs := by
  unfold odinCStringToString
  dsimp only
  rw [cstringLenAux_no_nul bs hno bs.size 0 (Nat.zero_add _)]
  exact Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)

private theorem cstringLenAux_append_nul (pfx junk : OdinString) (hno : noNulBytes pfx) :
    ∀ rem i, i ≤ pfx.size → i + rem = (pfx ++ #[(0 : U8)] ++ junk).size →
      odinCStringLenAux (pfx ++ #[(0 : U8)] ++ junk) i rem = pfx.size := by
  intro rem
  induction rem with
  | zero =>
    intro i hi hsz
    have hsz2 : (pfx ++ #[(0 : U8)] ++ junk).size = pfx.size + 1 + junk.size := by simp
    omega
  | succ rem ih =>
    intro i hi hsz
    unfold odinCStringLenAux
    have hsz2 : (pfx ++ #[(0 : U8)] ++ junk).size = pfx.size + 1 + junk.size := by simp
    have hlt : i < (pfx ++ #[(0 : U8)] ++ junk).size := by omega
    simp only [hlt, ↓reduceDIte]
    by_cases hltp : i < pfx.size
    · have hget : (pfx ++ #[(0 : U8)] ++ junk)[i]'hlt = pfx[i]'hltp := by
        have h1 : i < (pfx ++ #[(0 : U8)]).size := by simp; omega
        rw [Array.getElem_append_left h1, Array.getElem_append_left hltp]
      have hne : ((pfx ++ #[(0 : U8)] ++ junk)[i]'hlt == (0 : U8)) = false := by
        rw [hget]; exact beq_eq_false_iff_ne.mpr (hno i hltp)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact ih (i + 1) (by omega) (by omega)
    · have heqi : i = pfx.size := by omega
      subst heqi
      have hget : (pfx ++ #[(0 : U8)] ++ junk)[pfx.size]'hlt = (0 : U8) := by
        have h1 : pfx.size < (pfx ++ #[(0 : U8)]).size := by simp
        rw [Array.getElem_append_left h1, Array.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self]; rfl
      simp only [hget, beq_self_eq_true, ↓reduceIte]

private theorem cstringToString_append_nul (pfx junk : OdinString) (hno : noNulBytes pfx) :
    odinCStringToString (some (pfx ++ #[(0 : U8)] ++ junk)) = pfx := by
  unfold odinCStringToString
  dsimp only
  rw [cstringLenAux_append_nul pfx junk hno (pfx ++ #[(0 : U8)] ++ junk).size 0 (Nat.zero_le _) (Nat.zero_add _)]
  apply Array.ext
  · simp only [Array.size_extract, Array.size_append, List.size_toArray, List.length_cons, List.length_nil]
    omega
  · intro i h1 h2
    rw [Array.getElem_extract]
    simp only [Nat.zero_add]
    have h1' : i < (pfx ++ #[(0 : U8)]).size := by simp; omega
    rw [Array.getElem_append_left h1', Array.getElem_append_left h2]

private theorem concat_unsupported_ok (f : OdinString) (hf : (f.size : Int) + 28 ≤ i64MaxInt) :
    odinStringConcatenate (#[errUnsupportedPrefix, f, errUnsupportedSuffix] : OdinSlice OdinString) =
      .ok (errUnsupportedPrefix ++ f ++ errUnsupportedSuffix) := by
  unfold odinStringConcatenate odinStringJoin
  have hmax : i64MaxInt = 9223372036854775807 := by decide
  have ha3 : (#[errUnsupportedPrefix, f, errUnsupportedSuffix] : OdinSlice OdinString).size = 3 := rfl
  have h1 : ¬(((#[errUnsupportedPrefix, f, errUnsupportedSuffix] : OdinSlice OdinString).size : Int) > i64MaxInt) := by
    rw [ha3, hmax]; omega
  have h2 : ¬(((#[] : OdinString).size : Int) > i64MaxInt) := by simp [hmax]
  have h3 : (#[errUnsupportedPrefix, f, errUnsupportedSuffix] : OdinSlice OdinString).size ≠ 0 := by
    rw [ha3]; omega
  simp only [h1, h2, h3, Bool.or_self, ↓reduceDIte]
  have hloop : odinStringJoinLoop (#[errUnsupportedPrefix, f, errUnsupportedSuffix] : OdinSlice OdinString)
      #[] 1 errUnsupportedPrefix = errUnsupportedPrefix ++ f ++ errUnsupportedSuffix := by
    unfold odinStringJoinLoop
    simp only [ha3, show (1 : Nat) < 3 by decide, ↓reduceDIte]
    unfold odinStringJoinLoop
    simp only [ha3, show (2 : Nat) < 3 by decide, ↓reduceDIte]
    unfold odinStringJoinLoop
    simp only [ha3, show ¬((3 : Nat) < 3) by decide, ↓reduceDIte]
    simp [Array.append_empty]
  have h0 : (#[errUnsupportedPrefix, f, errUnsupportedSuffix] : OdinSlice OdinString)[0]'(by rw [ha3]; decide) =
      errUnsupportedPrefix := rfl
  rw [h0, hloop]
  have hsz : ((errUnsupportedPrefix ++ f ++ errUnsupportedSuffix).size : Int) ≤ i64MaxInt := by
    have hp : errUnsupportedPrefix.size = 27 := by decide
    have hs : errUnsupportedSuffix.size = 1 := by decide
    simp only [Array.size_append, hp, hs]; omega
  have hng : ¬(((errUnsupportedPrefix ++ f ++ errUnsupportedSuffix).size : Int) > i64MaxInt) := by omega
  simp only [hng, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem hasPrefix_ts_iff (f : OdinString) :
    odinStringHasPrefix f wFmtTsPrefix = true ↔
      (∃ h : 2 ≤ f.size, f[0]'(Nat.lt_of_lt_of_le (by decide) h) = (116 : U8) ∧
                         f[1]'(Nat.lt_of_lt_of_le (by decide) h) = (115 : U8)) := by
  unfold odinStringHasPrefix wFmtTsPrefix
  have hsz : (#[(116 : U8), 115] : OdinString).size = 2 := rfl
  rw [hsz]
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨hge, hext⟩
    refine ⟨hge, ?_, ?_⟩
    · have h0 : (f.extract 0 2)[0]'(by simp [Array.size_extract]; omega) =
          (#[(116 : U8), 115] : OdinString)[0]'(by decide) := by
        simp only [hext]
      rw [Array.getElem_extract] at h0; exact h0
    · have h1 : (f.extract 0 2)[1]'(by simp [Array.size_extract]; omega) =
          (#[(116 : U8), 115] : OdinString)[1]'(by decide) := by
        simp only [hext]
      rw [Array.getElem_extract] at h1; exact h1
  · intro ⟨hge, h0, h1⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨hge, ?_⟩
    apply Array.ext
    · simp; omega
    · intro i hi1 hi2
      rw [Array.getElem_extract]
      simp only [Nat.zero_add]
      have hi2' : i < 2 := hi2
      match i with
      | 0 => exact h0
      | 1 => exact h1

/-! ## Section 1: `format_kind` exact specification, depth termination, and fuel boundary -/

/-- Exact fuel-indexed specification and termination boundary of `arrow_c.odin:format_kind`:
    1. Whenever `dictChainDepth s < fuel` and the reached leaf format has length `+ 28 ≤ i64MaxInt`,
       `format_kind fuel s = .ok (formatKindTotalSpec s)`.
    2. Whenever `fuel ≤ dictChainDepth s`, `format_kind fuel s = .ub "recursion fuel exhausted"`. -/
theorem format_kind_exact_and_termination :
    (∀ (s : Option Arrow_Schema) (fuel : Nat),
      dictChainDepth s < fuel →
      (formatKindLeafLen s : Int) + 28 ≤ i64MaxInt →
      format_kind fuel s = .ok (formatKindTotalSpec s)) ∧
    (∀ (s : Option Arrow_Schema) (fuel : Nat),
      fuel ≤ dictChainDepth s →
      format_kind fuel s = .ub "recursion fuel exhausted") := by
  have hokAux : ∀ (fuel : Nat) (a : Arrow_Schema),
      dictChainDepthAux a < fuel →
      (formatKindLeafLenAux a : Int) + 28 ≤ i64MaxInt →
      format_kind fuel (some a) = .ok (formatKindTotalSpecAux a) := by
    intro fuel
    induction fuel with
    | zero => intro a hfuel; omega
    | succ fuel ih =>
      intro a hfuel hlen
      cases a with
      | mk_none fmt name meta_ flags nch ch rel priv =>
        cases fmt with
        | none =>
          unfold format_kind formatKindTotalSpecAux
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut,
            result_bind_ok, Arrow_Schema.format, Option.isNone_none, result_pure_eq]
        | some bs =>
          unfold format_kind formatKindTotalSpecAux classifyFormatStr
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut,
            result_bind_ok, Arrow_Schema.format, result_pure_eq, Arrow_Schema.dictionary,
            Option.isSome_none]
          unfold formatKindLeafLenAux at hlen
          have hf_le : (odinCStringToString (some bs)).size ≤ bs.size := cstringToString_size_le bs
          have hf_bound : ((odinCStringToString (some bs)).size : Int) + 28 ≤ i64MaxInt := by omega
          have hleaf : ∀ (f : OdinString), (f.size : Int) + 28 ≤ i64MaxInt →
              (if (f == wFmtInt64 || f == wFmtInt32 || f == wFmtInt16 || f == wFmtInt8 ||
                  f == wFmtUint64 || f == wFmtUint32 || f == wFmtUint16 || f == wFmtUint8 ||
                  f == wFmtDate32 || f == wFmtDate64) = true then Result.ok (eval_Kind.INT, #[])
              else if (f == wFmtFloat64 || f == wFmtFloat32) = true then Result.ok (eval_Kind.FLOAT, #[])
              else if (f == wFmtBool) = true then Result.ok (eval_Kind.BOOL, #[])
              else if (f == wFmtUtf8 || f == wFmtLargeUtf8 || f == wFmtBinary ||
                  f == wFmtLargeBinary || f == wFmtUtf8View || f == wFmtBinView) = true then Result.ok (eval_Kind.STRING, #[])
              else if (f == wFmtNull) = true then Result.ok (eval_Kind.NULL, #[])
              else if odinStringHasPrefix f wFmtTsPrefix = true then Result.ok (eval_Kind.INT, #[])
              else do
                let err ← odinStringConcatenate (#[errUnsupportedPrefix, f, errUnsupportedSuffix] : OdinSlice OdinString)
                Result.ok (eval_Kind.NULL, err)) =
              Result.ok (classifyFormatStr f) := by
            intro f hf_b
            unfold classifyFormatStr
            by_cases hInt : (f == wFmtInt64 || f == wFmtInt32 || f == wFmtInt16 || f == wFmtInt8 ||
                f == wFmtUint64 || f == wFmtUint32 || f == wFmtUint16 || f == wFmtUint8 ||
                f == wFmtDate32 || f == wFmtDate64) = true
            · simp only [hInt, ↓reduceIte]
            · simp only [hInt, Bool.false_eq_true, ↓reduceIte]
              by_cases hFlt : (f == wFmtFloat64 || f == wFmtFloat32) = true
              · simp only [hFlt, ↓reduceIte]
              · simp only [hFlt, Bool.false_eq_true, ↓reduceIte]
                by_cases hBool : (f == wFmtBool) = true
                · simp only [hBool, ↓reduceIte]
                · simp only [hBool, Bool.false_eq_true, ↓reduceIte]
                  by_cases hStr : (f == wFmtUtf8 || f == wFmtLargeUtf8 || f == wFmtBinary ||
                      f == wFmtLargeBinary || f == wFmtUtf8View || f == wFmtBinView) = true
                  · simp only [hStr, ↓reduceIte]
                  · simp only [hStr, Bool.false_eq_true, ↓reduceIte]
                    by_cases hNull : (f == wFmtNull) = true
                    · simp only [hNull, ↓reduceIte]
                    · simp only [hNull, Bool.false_eq_true, ↓reduceIte]
                      by_cases hTs : odinStringHasPrefix f wFmtTsPrefix = true
                      · simp only [hTs, ↓reduceIte]
                      · simp only [hTs, Bool.false_eq_true, ↓reduceIte]
                        rw [concat_unsupported_ok f hf_b, result_bind_ok]
          exact hleaf (odinCStringToString (some bs)) hf_bound
      | mk_some fmt name meta_ flags nch ch d rel priv =>
        cases fmt with
        | none =>
          unfold format_kind formatKindTotalSpecAux
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut,
            result_bind_ok, Arrow_Schema.format, Option.isNone_none, result_pure_eq]
        | some bs =>
          unfold format_kind
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut,
            result_bind_ok, Arrow_Schema.format, result_pure_eq, Arrow_Schema.dictionary,
            Option.isSome_some]
          unfold dictChainDepthAux at hfuel
          unfold formatKindLeafLenAux at hlen
          unfold formatKindTotalSpecAux
          have hrec := ih d (by omega) hlen
          rw [hrec]
  have hubAux : ∀ (fuel : Nat) (a : Arrow_Schema),
      fuel ≤ dictChainDepthAux a →
      format_kind fuel (some a) = .ub "recursion fuel exhausted" := by
    intro fuel
    induction fuel with
    | zero => intro a _; rfl
    | succ fuel ih =>
      intro a hfuel
      cases a with
      | mk_none fmt name meta_ flags nch ch rel priv =>
        unfold dictChainDepthAux at hfuel; omega
      | mk_some fmt name meta_ flags nch ch d rel priv =>
        cases fmt with
        | none => unfold dictChainDepthAux at hfuel; omega
        | some bs =>
          unfold format_kind
          simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut,
            result_bind_ok, Arrow_Schema.format, result_pure_eq, Arrow_Schema.dictionary,
            Option.isSome_some]
          unfold dictChainDepthAux at hfuel
          have hrec := ih d (by omega)
          rw [hrec]
  constructor
  · intro s fuel hfuel hlen
    cases s with
    | none =>
      cases fuel with
      | zero => have : dictChainDepth none = 0 := rfl; omega
      | succ fuel =>
        unfold format_kind formatKindTotalSpec
        simp only [Option.isNone_none, ↓reduceIte, result_pure_eq, result_bind_ok]
    | some a =>
      exact hokAux fuel a hfuel hlen
  · intro s fuel hfuel
    cases s with
    | none =>
      cases fuel with
      | zero => rfl
      | succ fuel => have : dictChainDepth none = 0 := rfl; omega
    | some a =>
      exact hubAux fuel a hfuel

/-- Complete Arrow C Data Interface format classification for all 20 exact codes, `"ts*"` timestamps,
    and unsupported formats (plus exact biconditional characterizing error-free acceptance). -/
theorem format_kind_complete_classification :
    (format_kind 1 (some (mkLeafSchema (some wFmtInt8))) = .ok (.INT, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtInt16))) = .ok (.INT, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtInt32))) = .ok (.INT, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtInt64))) = .ok (.INT, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtUint8))) = .ok (.INT, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtUint16))) = .ok (.INT, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtUint32))) = .ok (.INT, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtUint64))) = .ok (.INT, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtDate32))) = .ok (.INT, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtDate64))) = .ok (.INT, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtFloat32))) = .ok (.FLOAT, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtFloat64))) = .ok (.FLOAT, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtBool))) = .ok (.BOOL, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtUtf8))) = .ok (.STRING, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtLargeUtf8))) = .ok (.STRING, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtBinary))) = .ok (.STRING, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtLargeBinary))) = .ok (.STRING, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtUtf8View))) = .ok (.STRING, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtBinView))) = .ok (.STRING, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtNull))) = .ok (.NULL, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtTsValid))) = .ok (.INT, #[])) ∧
    (∀ (f : OdinString) (fuel : Nat),
      1 ≤ fuel → noNulBytes f → (f.size : Int) + 28 ≤ i64MaxInt →
      ((∃ k : eval_Kind, format_kind fuel (some (mkLeafSchema (some f))) = .ok (k, #[])) ↔
        isAcceptedFormatStr f)) := by
  refine ⟨by repeat first | constructor | decide +kernel, ?_⟩
  intro f fuel hfuel hno hlen
  have hdepth : dictChainDepth (some (mkLeafSchema (some f))) = 0 := rfl
  have hl : formatKindLeafLen (some (mkLeafSchema (some f))) = f.size := rfl
  have hex := format_kind_exact_and_termination.1 (some (mkLeafSchema (some f))) fuel
    (by rw [hdepth]; omega) (by rw [hl]; exact hlen)
  rw [hex]
  have htot : formatKindTotalSpec (some (mkLeafSchema (some f))) =
      classifyFormatStr (odinCStringToString (some f)) := rfl
  rw [htot, cstringToString_no_nul f hno]
  unfold classifyFormatStr isAcceptedFormatStr
  constructor
  · intro ⟨k, hk⟩
    have hpair : (if (f == wFmtInt64 || f == wFmtInt32 || f == wFmtInt16 || f == wFmtInt8 ||
        f == wFmtUint64 || f == wFmtUint32 || f == wFmtUint16 || f == wFmtUint8 ||
        f == wFmtDate32 || f == wFmtDate64) = true then (eval_Kind.INT, #[])
      else if (f == wFmtFloat64 || f == wFmtFloat32) = true then (eval_Kind.FLOAT, #[])
      else if (f == wFmtBool) = true then (eval_Kind.BOOL, #[])
      else if (f == wFmtUtf8 || f == wFmtLargeUtf8 || f == wFmtBinary ||
        f == wFmtLargeBinary || f == wFmtUtf8View || f == wFmtBinView) = true then (eval_Kind.STRING, #[])
      else if (f == wFmtNull) = true then (eval_Kind.NULL, #[])
      else if odinStringHasPrefix f wFmtTsPrefix = true then (eval_Kind.INT, #[])
      else (eval_Kind.NULL, errUnsupportedPrefix ++ f ++ errUnsupportedSuffix)) = (k, #[]) :=
      Result.ok.inj hk
    by_cases hInt : (f == wFmtInt64 || f == wFmtInt32 || f == wFmtInt16 || f == wFmtInt8 ||
        f == wFmtUint64 || f == wFmtUint32 || f == wFmtUint16 || f == wFmtUint8 ||
        f == wFmtDate32 || f == wFmtDate64) = true
    · simp only [Bool.or_eq_true, beq_iff_eq] at hInt
      rcases hInt with (((((((((h|h)|h)|h)|h)|h)|h)|h)|h)|h) <;> simp [h]
    · simp only [hInt] at hpair
      by_cases hFlt : (f == wFmtFloat64 || f == wFmtFloat32) = true
      · simp only [Bool.or_eq_true, beq_iff_eq] at hFlt
        rcases hFlt with h | h <;> simp [h]
      · simp only [hFlt] at hpair
        by_cases hBool : (f == wFmtBool) = true
        · simp only [beq_iff_eq] at hBool; simp [hBool]
        · simp only [hBool] at hpair
          by_cases hStr : (f == wFmtUtf8 || f == wFmtLargeUtf8 || f == wFmtBinary ||
              f == wFmtLargeBinary || f == wFmtUtf8View || f == wFmtBinView) = true
          · simp only [Bool.or_eq_true, beq_iff_eq] at hStr
            rcases hStr with (((((h|h)|h)|h)|h)|h) <;> simp [h]
          · simp only [hStr] at hpair
            by_cases hNull : (f == wFmtNull) = true
            · simp only [beq_iff_eq] at hNull; simp [hNull]
            · simp only [hNull] at hpair
              by_cases hTs : odinStringHasPrefix f wFmtTsPrefix = true
              · have ⟨hge, h0, h1⟩ := (hasPrefix_ts_iff f).mp hTs
                repeat right
                exact ⟨hge, h0, h1⟩
              · simp only [hTs] at hpair
                have herr : errUnsupportedPrefix ++ f ++ errUnsupportedSuffix = #[] :=
                  (Prod.mk.inj hpair).2
                have hsz := congrArg Array.size herr
                have hp : errUnsupportedPrefix.size = 27 := by decide
                simp only [Array.size_append, hp, List.size_toArray, List.length_nil] at hsz
                omega
  · intro hacc
    rcases hacc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|⟨hge, h0, h1⟩
    · exact ⟨.INT, by subst h; decide⟩
    · exact ⟨.INT, by subst h; decide⟩
    · exact ⟨.INT, by subst h; decide⟩
    · exact ⟨.INT, by subst h; decide⟩
    · exact ⟨.INT, by subst h; decide⟩
    · exact ⟨.INT, by subst h; decide⟩
    · exact ⟨.INT, by subst h; decide⟩
    · exact ⟨.INT, by subst h; decide⟩
    · exact ⟨.INT, by subst h; decide⟩
    · exact ⟨.INT, by subst h; decide⟩
    · exact ⟨.FLOAT, by subst h; decide⟩
    · exact ⟨.FLOAT, by subst h; decide⟩
    · exact ⟨.BOOL, by subst h; decide⟩
    · exact ⟨.STRING, by subst h; decide⟩
    · exact ⟨.STRING, by subst h; decide⟩
    · exact ⟨.STRING, by subst h; decide⟩
    · exact ⟨.STRING, by subst h; decide⟩
    · exact ⟨.STRING, by subst h; decide⟩
    · exact ⟨.STRING, by subst h; decide⟩
    · exact ⟨.NULL, by subst h; decide⟩
    · have hTs : odinStringHasPrefix f wFmtTsPrefix = true :=
        (hasPrefix_ts_iff f).mpr ⟨hge, h0, h1⟩
      by_cases hInt : (f == wFmtInt64 || f == wFmtInt32 || f == wFmtInt16 || f == wFmtInt8 ||
          f == wFmtUint64 || f == wFmtUint32 || f == wFmtUint16 || f == wFmtUint8 ||
          f == wFmtDate32 || f == wFmtDate64) = true
      · exact ⟨.INT, by simp [hInt]⟩
      · by_cases hFlt : (f == wFmtFloat64 || f == wFmtFloat32) = true
        · exact ⟨.FLOAT, by simp [hInt, hFlt]⟩
        · by_cases hBool : (f == wFmtBool) = true
          · exact ⟨.BOOL, by simp [hInt, hFlt, hBool]⟩
          · by_cases hStr : (f == wFmtUtf8 || f == wFmtLargeUtf8 || f == wFmtBinary ||
                f == wFmtLargeBinary || f == wFmtUtf8View || f == wFmtBinView) = true
            · exact ⟨.STRING, by simp [hInt, hFlt, hBool, hStr]⟩
            · by_cases hNull : (f == wFmtNull) = true
              · exact ⟨.NULL, by simp [hInt, hFlt, hBool, hStr, hNull]⟩
              · exact ⟨.INT, by simp [hInt, hFlt, hBool, hStr, hNull, hTs]⟩

/-- Nil schema, nil format (even with non-nil dictionary), and C-string NUL-termination semantics. -/
theorem format_kind_nil_and_nul_termination :
    (∀ fuel : Nat, 1 ≤ fuel → format_kind fuel none = .ok (.NULL, errMissingFormat)) ∧
    (∀ (dict : Option Arrow_Schema) (fuel : Nat), 1 ≤ fuel →
      format_kind fuel (some (mkDictSchema none dict)) = .ok (.NULL, errMissingFormat)) ∧
    (∀ (pfx junk : OdinString) (fuel : Nat),
      1 ≤ fuel → noNulBytes pfx → ((pfx ++ #[(0 : U8)] ++ junk).size : Int) + 28 ≤ i64MaxInt →
      format_kind fuel (some (mkLeafSchema (some (pfx ++ #[(0 : U8)] ++ junk)))) =
        .ok (classifyFormatStr pfx)) ∧
    format_kind 1 (some (mkLeafSchema (some wFmtInt64NulJunk))) = .ok (.INT, #[]) := by
  refine ⟨?_, ?_, ?_, by decide +kernel⟩
  · intro fuel hfuel
    exact format_kind_exact_and_termination.1 none fuel
      (show 0 < fuel by omega) (show (0 : Int) + 28 ≤ i64MaxInt by decide)
  · intro dict fuel hfuel
    cases dict with
    | none =>
      exact format_kind_exact_and_termination.1 (some (mkDictSchema none none)) fuel
        (show 0 < fuel by omega) (show (0 : Int) + 28 ≤ i64MaxInt by decide)
    | some d =>
      exact format_kind_exact_and_termination.1 (some (mkDictSchema none (some d))) fuel
        (show 0 < fuel by omega) (show (0 : Int) + 28 ≤ i64MaxInt by decide)
  · intro pfx junk fuel hfuel hno hlen
    have hdepth : dictChainDepth (some (mkLeafSchema (some (pfx ++ #[(0 : U8)] ++ junk)))) = 0 := rfl
    have hl : formatKindLeafLen (some (mkLeafSchema (some (pfx ++ #[(0 : U8)] ++ junk)))) =
        (pfx ++ #[(0 : U8)] ++ junk).size := rfl
    have hex := format_kind_exact_and_termination.1
      (some (mkLeafSchema (some (pfx ++ #[(0 : U8)] ++ junk)))) fuel
      (by rw [hdepth]; omega) (by rw [hl]; exact hlen)
    rw [hex]
    have htot : formatKindTotalSpec (some (mkLeafSchema (some (pfx ++ #[(0 : U8)] ++ junk)))) =
        classifyFormatStr (odinCStringToString (some (pfx ++ #[(0 : U8)] ++ junk))) := rfl
    rw [htot, cstringToString_append_nul pfx junk hno]

/-! ## Section 2: `kind_arrow_format` exact spec, injectivity, and export ↔ import round-trip -/

/-- Exact mapping of `arrow_c.odin:kind_arrow_format`, injectivity across all 5 `eval_Kind` values,
    and full export → import round-trip (`format_kind (leafSchema (kind_arrow_format k)) = .ok (k, #[])`). -/
theorem kind_arrow_format_exact_and_roundtrip :
    (∀ k : eval_Kind, kind_arrow_format k = .ok (kindArrowFormatSpec k)) ∧
    (∀ k1 k2 : eval_Kind, kind_arrow_format k1 = kind_arrow_format k2 → k1 = k2) ∧
    (∀ (k : eval_Kind) (fuel : Nat), 1 ≤ fuel →
      (kind_arrow_format k >>= fun fmt => format_kind fuel (some (mkLeafSchema fmt))) = .ok (k, #[])) := by
  have hex : ∀ k : eval_Kind, kind_arrow_format k = .ok (kindArrowFormatSpec k) := by
    intro k; cases k <;> decide
  refine ⟨hex, ?_, ?_⟩
  · intro k1 k2 heq
    rw [hex k1, hex k2] at heq
    cases k1 <;> cases k2 <;> first | rfl | (exfalso; revert heq; decide)
  · intro k fuel hfuel
    rw [hex k, result_bind_ok]
    cases k with
    | INT =>
      dsimp only [kindArrowFormatSpec]
      rw [format_kind_exact_and_termination.1 (some (mkLeafSchema (some wFmtInt64))) fuel
        (show 0 < fuel by omega) (by decide)]
      decide
    | FLOAT =>
      dsimp only [kindArrowFormatSpec]
      rw [format_kind_exact_and_termination.1 (some (mkLeafSchema (some wFmtFloat64))) fuel
        (show 0 < fuel by omega) (by decide)]
      decide
    | BOOL =>
      dsimp only [kindArrowFormatSpec]
      rw [format_kind_exact_and_termination.1 (some (mkLeafSchema (some wFmtBool))) fuel
        (show 0 < fuel by omega) (by decide)]
      decide
    | STRING =>
      dsimp only [kindArrowFormatSpec]
      rw [format_kind_exact_and_termination.1 (some (mkLeafSchema (some wFmtUtf8))) fuel
        (show 0 < fuel by omega) (by decide)]
      decide
    | NULL =>
      dsimp only [kindArrowFormatSpec]
      rw [format_kind_exact_and_termination.1 (some (mkLeafSchema (some wFmtNull))) fuel
        (show 0 < fuel by omega) (by decide)]
      decide

/-! ## Section 3: Real live bugs & Arrow C Data Interface gaps in `arrow_c.odin:format_kind` -/

/-- REAL LIVE BUGS & EDGE CASES in unmodified `arrow_c.odin:143-161` (`format_kind`):
    1. **Overly permissive `"ts"` prefix (`arrow_c.odin:159`)**: malformed timestamps `"ts"`,
       `"tsX"`, `"ts_bogus"`, and `"ts:"` are all silently accepted as `.INT` with empty error.
    2. **Unchecked outer index format on dictionary schemas (`arrow_c.odin:145`)**: when
       `s.dictionary != nil`, `s.format` is never validated — invalid `"bogus"` and empty `""`
       index formats are silently accepted!
    3. **Missing standard Arrow C Data Interface formats**: `"d:10,2"` (decimal128), `"e"`
       (float16), `"tts"` (time32), `"tDs"` (duration), `"tiM"` (interval), `"w:16"`
       (fixed-size binary), and `""` (empty) are rejected with `"arrow: unsupported format '...'"`.
    4. **Case sensitivity**: `"G"`, `"B"`, `"N"`, `"TSs:"` are rejected as unsupported.
    5. **Unbounded dictionary recursion**: a 2-level dictionary chain exhausts `fuel = 2`
       (`.ub "recursion fuel exhausted"`), modeling the absence of any depth bound in `arrow_c.odin:145`. -/
theorem format_kind_real_bugs :
    (format_kind 1 (some (mkLeafSchema (some wFmtTsBare))) = .ok (.INT, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtTsBadUnit))) = .ok (.INT, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtTsBogus))) = .ok (.INT, #[]) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtTsNoUnit))) = .ok (.INT, #[])) ∧
    (format_kind 2 (some (mkDictSchema (some wFmtBogus) (some (mkLeafSchema (some wFmtInt64))))) = .ok (.INT, #[]) ∧
     format_kind 2 (some (mkDictSchema (some wFmtEmpty) (some (mkLeafSchema (some wFmtUtf8))))) = .ok (.STRING, #[])) ∧
    (format_kind 1 (some (mkLeafSchema (some wFmtDecimal))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtDecimal ++ errUnsupportedSuffix) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtFloat16))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtFloat16 ++ errUnsupportedSuffix) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtTime32s))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtTime32s ++ errUnsupportedSuffix) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtDurationS))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtDurationS ++ errUnsupportedSuffix) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtIntervalM))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtIntervalM ++ errUnsupportedSuffix) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtFixedBin16))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtFixedBin16 ++ errUnsupportedSuffix) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtEmpty))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtEmpty ++ errUnsupportedSuffix)) ∧
    (format_kind 1 (some (mkLeafSchema (some wFmtUpperG))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtUpperG ++ errUnsupportedSuffix) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtUpperB))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtUpperB ++ errUnsupportedSuffix) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtUpperN))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtUpperN ++ errUnsupportedSuffix) ∧
     format_kind 1 (some (mkLeafSchema (some wFmtUpperTs))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtUpperTs ++ errUnsupportedSuffix)) ∧
    (format_kind 2 (some (mkDictSchema (some wFmtInt8) (some (mkDictSchema (some wFmtInt8) (some (mkLeafSchema (some wFmtInt64))))))) =
      .ub "recursion fuel exhausted") := by
  repeat first | constructor | decide +kernel

/-! ## Section 4: `set_bit` (`#no_bounds_check` certification, bit invariants, commutativity, UB witnesses) -/

private theorem i64_shr_three_toInt (x : I64) :
    (x >>> (3 : I64)).toInt = x.toInt / 8 := by
  have hbv : (x >>> (3 : I64)).toBitVec = BitVec.sshiftRight x.toBitVec 3 := by
    rw [Int64.toBitVec_shiftRight]; rfl
  rw [Int64.toInt, hbv, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
  rfl

private theorem i64Shr_three_ok (x : I64) :
    i64Shr x (3 : I64) = .ok (x >>> (3 : I64)) := by
  unfold i64Shr
  have h3 : (3 : I64).toInt = 3 := rfl
  simp only [h3]
  rfl

private theorem i64_and7_toU8 (idx : I64) (hnn : 0 ≤ idx.toInt) :
    i64ToU8 (idx &&& (7 : I64)) = UInt8.ofNat (idx.toInt.toNat % 8) := by
  have hbv_nat : idx.toBitVec.toNat = idx.toInt.toNat := by
    have hlt64 : idx.toBitVec.toNat < 2 ^ 64 := idx.toBitVec.isLt
    have hti : idx.toInt = idx.toBitVec.toInt := rfl
    rw [BitVec.toInt_eq_toNat_cond] at hti
    by_cases h : 2 * idx.toBitVec.toNat < 2 ^ 64
    · simp only [h, ↓reduceIte] at hti; omega
    · simp only [h, ↓reduceIte] at hti; omega
  apply UInt8.toNat_inj.mp
  unfold i64ToU8
  rw [UInt64.toNat_toUInt8]
  have h1 : (idx &&& (7 : I64)).toUInt64.toNat = (idx.toBitVec &&& 7#64).toNat := rfl
  rw [h1]
  have h2 : (idx.toBitVec &&& 7#64).toNat = idx.toBitVec.toNat &&& 7 := by
    rw [BitVec.toNat_and]; rfl
  rw [h2, show (7 : Nat) = 2 ^ 3 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 3 = 8 by decide, hbv_nat]
  have hlt8 : idx.toInt.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have hof : (UInt8.ofNat (idx.toInt.toNat % 8)).toNat = (idx.toInt.toNat % 8) % 2 ^ 8 := by
    simp [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]
  rw [hof]

private theorem u8Shl_mod8_ok (k : Nat) :
    u8Shl (1 : U8) (UInt8.ofNat (k % 8)) = .ok ((1 : U8) <<< UInt8.ofNat (k % 8)) := by
  unfold u8Shl
  have hlt8 : k % 8 < 8 := Nat.mod_lt k (by decide)
  have htn : (UInt8.ofNat (k % 8)).toNat = k % 8 := by
    have hof : (UInt8.ofNat (k % 8)).toNat = (k % 8) % 2 ^ 8 := by
      simp [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]
    omega
  have hnge : ¬((UInt8.ofNat (k % 8)).toNat ≥ 8) := by omega
  simp only [hnge, ↓reduceIte]

private theorem u8_or_and_self (x y : U8) : (x ||| y) &&& y = y := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;> rfl

private theorem u8_and_or_self (x y : U8) : x &&& (x ||| y) = x := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;> rfl

private theorem u8_or_idem_right (x y : U8) : (x ||| y) ||| y = x ||| y := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [UInt8.toBitVec_or, BitVec.getLsbD_or]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;> rfl

private theorem u8_or_right_comm (x y z : U8) : (x ||| y) ||| z = (x ||| z) ||| y := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [UInt8.toBitVec_or, BitVec.getLsbD_or]
  cases x.toBitVec.getLsbD i <;> cases y.toBitVec.getLsbD i <;> cases z.toBitVec.getLsbD i <;> rfl

private theorem u8_mask_ne_zero (k : Nat) (hk : k < 8) :
    ((1 : U8) <<< UInt8.ofNat k) ≠ (0 : U8) := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | _ + 8 => omega

private theorem setBitSpec_size (bytes : OdinSlice U8) (idx : Nat) (h : idx / 8 < bytes.size) :
    (setBitSpec bytes idx h).size = bytes.size := by
  unfold setBitSpec; exact Array.size_set h

private theorem setBitSpec_get_self (bytes : OdinSlice U8) (idx : Nat) (h : idx / 8 < bytes.size)
    (h' : idx / 8 < (setBitSpec bytes idx h).size) :
    (setBitSpec bytes idx h)[idx / 8]'h' =
      bytes[idx / 8]'h ||| ((1 : U8) <<< UInt8.ofNat (idx % 8)) := by
  unfold setBitSpec
  exact Array.getElem_set_self h

private theorem setBitSpec_get_ne (bytes : OdinSlice U8) (idx j : Nat) (h : idx / 8 < bytes.size)
    (hj : j < bytes.size) (hj' : j < (setBitSpec bytes idx h).size) (hne : j ≠ idx / 8) :
    (setBitSpec bytes idx h)[j]'hj' = bytes[j]'hj := by
  unfold setBitSpec
  exact Array.getElem_set_ne h hj (Ne.symm hne)

/-- `#no_bounds_check` certification and full bit-level semantics of `arrow_c.odin:108` (`set_bit`):
    For any `bytes : OdinSlice U8` and `idx : I64` with `0 ≤ idx.toInt` and `idx.toInt / 8 < bytes.size`:
    1. UB-free and equals `.ok (setBitSpec bytes idx.toInt.toNat _)`.
    2. Preserves slice length (`out.size = bytes.size`).
    3. Sets the target bit `idx % 8` in byte `idx / 8` to `1` and clears no existing bits.
    4. Frame preservation: every other byte `j ≠ idx / 8` is untouched.
    5. Idempotent (`set_bit out idx = .ok out`).
    6. Commutative across any two valid bit indices `idx1, idx2`. -/
theorem set_bit_exact_and_no_bounds_check_safe :
    (∀ (bytes : OdinSlice U8) (idx : I64)
        (_hnn : 0 ≤ idx.toInt) (hlt : idx.toInt.toNat / 8 < bytes.size),
      let out := setBitSpec bytes idx.toInt.toNat hlt
      set_bit bytes idx = .ok out ∧
      out.size = bytes.size ∧
      (∀ (hlt' : idx.toInt.toNat / 8 < out.size),
        ((out[idx.toInt.toNat / 8]'hlt') &&&
          ((1 : U8) <<< UInt8.ofNat (idx.toInt.toNat % 8))) ≠ (0 : U8)) ∧
      (∀ (hlt' : idx.toInt.toNat / 8 < out.size),
        ((bytes[idx.toInt.toNat / 8]'hlt) &&&
          (out[idx.toInt.toNat / 8]'hlt')) = bytes[idx.toInt.toNat / 8]'hlt) ∧
      (∀ j (hj : j < bytes.size) (hj' : j < out.size), j ≠ idx.toInt.toNat / 8 →
        out[j]'hj' = bytes[j]'hj) ∧
      set_bit out idx = .ok out) ∧
    (∀ (bytes : OdinSlice U8) (idx1 idx2 : I64),
      0 ≤ idx1.toInt → idx1.toInt.toNat / 8 < bytes.size →
      0 ≤ idx2.toInt → idx2.toInt.toNat / 8 < bytes.size →
      (set_bit bytes idx1 >>= fun b => set_bit b idx2) =
      (set_bit bytes idx2 >>= fun b => set_bit b idx1)) := by
  have hexact : ∀ (bytes : OdinSlice U8) (idx : I64)
      (hnn : 0 ≤ idx.toInt) (hlt : idx.toInt.toNat / 8 < bytes.size),
      set_bit bytes idx = .ok (setBitSpec bytes idx.toInt.toNat hlt) := by
    intro bytes idx hnn hlt
    unfold set_bit setBitSpec
    rw [i64_and7_toU8 idx hnn, u8Shl_mod8_ok, result_bind_ok, i64Shr_three_ok, result_bind_ok]
    have hshr : (idx >>> (3 : I64)).toInt = (idx.toInt.toNat / 8 : Int) := by
      rw [i64_shr_three_toInt]; omega
    have hnn_shr : ¬((idx >>> (3 : I64)).toInt < 0) := by omega
    have htn_shr : (idx >>> (3 : I64)).toInt.toNat = idx.toInt.toNat / 8 := by omega
    have hget : sliceGet bytes (idx >>> (3 : I64)) = .ok (bytes[idx.toInt.toNat / 8]'hlt) := by
      unfold sliceGet
      simp only [hnn_shr, ↓reduceDIte, htn_shr, hlt]
    dsimp only
    rw [hget, result_bind_ok]
    have hset : sliceSet bytes (idx >>> (3 : I64))
        (bytes[idx.toInt.toNat / 8]'hlt ||| ((1 : U8) <<< UInt8.ofNat (idx.toInt.toNat % 8))) =
        .ok (bytes.set (idx.toInt.toNat / 8)
          (bytes[idx.toInt.toNat / 8]'hlt ||| ((1 : U8) <<< UInt8.ofNat (idx.toInt.toNat % 8))) hlt) := by
      unfold sliceSet
      simp only [hnn_shr, ↓reduceIte, htn_shr, hlt, ↓reduceDIte]
    rw [hset, result_bind_ok, result_pure_eq]
  refine ⟨?_, ?_⟩
  · intro bytes idx hnn hlt
    dsimp only
    have h1 := hexact bytes idx hnn hlt
    have hsz := setBitSpec_size bytes idx.toInt.toNat hlt
    refine ⟨h1, hsz, ?_, ?_, ?_, ?_⟩
    · intro hlt'
      rw [setBitSpec_get_self bytes idx.toInt.toNat hlt hlt', u8_or_and_self]
      exact u8_mask_ne_zero (idx.toInt.toNat % 8) (Nat.mod_lt _ (by decide))
    · intro hlt'
      rw [setBitSpec_get_self bytes idx.toInt.toNat hlt hlt', u8_and_or_self]
    · intro j hj hj' hne
      exact setBitSpec_get_ne bytes idx.toInt.toNat j hlt hj hj' hne
    · have hlt' : idx.toInt.toNat / 8 < (setBitSpec bytes idx.toInt.toNat hlt).size := by rw [hsz]; exact hlt
      rw [hexact (setBitSpec bytes idx.toInt.toNat hlt) idx hnn hlt']
      apply congrArg Result.ok
      apply Array.ext
      · rw [setBitSpec_size]
      · intro j hj1 hj2
        have hj0 : j < bytes.size := by rw [hsz] at hj2; exact hj2
        by_cases hjeq : j = idx.toInt.toNat / 8
        · subst hjeq
          rw [setBitSpec_get_self _ _ hlt' hj1, setBitSpec_get_self bytes _ hlt hj2, u8_or_idem_right]
        · rw [setBitSpec_get_ne _ _ j hlt' hj2 hj1 hjeq]
  · intro bytes idx1 idx2 hnn1 hlt1 hnn2 hlt2
    have hsz1 := setBitSpec_size bytes idx1.toInt.toNat hlt1
    have hsz2 := setBitSpec_size bytes idx2.toInt.toNat hlt2
    have hlt2' : idx2.toInt.toNat / 8 < (setBitSpec bytes idx1.toInt.toNat hlt1).size := by rw [hsz1]; exact hlt2
    have hlt1' : idx1.toInt.toNat / 8 < (setBitSpec bytes idx2.toInt.toNat hlt2).size := by rw [hsz2]; exact hlt1
    rw [hexact bytes idx1 hnn1 hlt1, result_bind_ok,
        hexact _ idx2 hnn2 hlt2',
        hexact bytes idx2 hnn2 hlt2, result_bind_ok,
        hexact _ idx1 hnn1 hlt1']
    apply congrArg Result.ok
    apply Array.ext
    · simp only [setBitSpec_size]
    · intro j hj1 hj2
      have hj0 : j < bytes.size := by rw [setBitSpec_size, hsz1] at hj1; exact hj1
      have hj_s1 : j < (setBitSpec bytes idx1.toInt.toNat hlt1).size := by rw [hsz1]; exact hj0
      have hj_s2 : j < (setBitSpec bytes idx2.toInt.toNat hlt2).size := by rw [hsz2]; exact hj0
      by_cases h12 : idx1.toInt.toNat / 8 = idx2.toInt.toNat / 8
      · by_cases hjeq : j = idx1.toInt.toNat / 8
        · subst hjeq
          have h12' : idx1.toInt.toNat / 8 = idx2.toInt.toNat / 8 := h12
          have hlhs : (setBitSpec (setBitSpec bytes idx1.toInt.toNat hlt1) idx2.toInt.toNat hlt2')[idx1.toInt.toNat / 8]'hj1 =
              (bytes[idx1.toInt.toNat / 8]'hlt1 ||| ((1 : U8) <<< UInt8.ofNat (idx1.toInt.toNat % 8))) |||
              ((1 : U8) <<< UInt8.ofNat (idx2.toInt.toNat % 8)) := by
            have hstep1 : (setBitSpec (setBitSpec bytes idx1.toInt.toNat hlt1) idx2.toInt.toNat hlt2')[idx2.toInt.toNat / 8]'(by rw [← h12']; exact hj1) =
                (setBitSpec bytes idx1.toInt.toNat hlt1)[idx2.toInt.toNat / 8]'hlt2' |||
                ((1 : U8) <<< UInt8.ofNat (idx2.toInt.toNat % 8)) := setBitSpec_get_self _ _ hlt2' _
            have hget1 : (setBitSpec bytes idx1.toInt.toNat hlt1)[idx2.toInt.toNat / 8]'hlt2' =
                (setBitSpec bytes idx1.toInt.toNat hlt1)[idx1.toInt.toNat / 8]'hj_s1 := by
              congr 1; exact h12'.symm
            have hl : (setBitSpec (setBitSpec bytes idx1.toInt.toNat hlt1) idx2.toInt.toNat hlt2')[idx1.toInt.toNat / 8]'hj1 =
                (setBitSpec (setBitSpec bytes idx1.toInt.toNat hlt1) idx2.toInt.toNat hlt2')[idx2.toInt.toNat / 8]'(by rw [← h12']; exact hj1) := by
              congr 1
            rw [hl, hstep1, hget1, setBitSpec_get_self bytes _ hlt1 hj_s1]
          have hrhs : (setBitSpec (setBitSpec bytes idx2.toInt.toNat hlt2) idx1.toInt.toNat hlt1')[idx1.toInt.toNat / 8]'hj2 =
              (bytes[idx1.toInt.toNat / 8]'hlt1 ||| ((1 : U8) <<< UInt8.ofNat (idx2.toInt.toNat % 8))) |||
              ((1 : U8) <<< UInt8.ofNat (idx1.toInt.toNat % 8)) := by
            rw [setBitSpec_get_self _ _ hlt1' hj2]
            have hget2 : (setBitSpec bytes idx2.toInt.toNat hlt2)[idx1.toInt.toNat / 8]'hlt1' =
                (setBitSpec bytes idx2.toInt.toNat hlt2)[idx2.toInt.toNat / 8]'(by rw [← h12']; exact hlt1') := by
              congr 1
            rw [hget2, setBitSpec_get_self bytes _ hlt2 _]
            have hb : bytes[idx2.toInt.toNat / 8]'hlt2 = bytes[idx1.toInt.toNat / 8]'hlt1 := by
              congr 1; exact h12'.symm
            rw [hb]
          rw [hlhs, hrhs, u8_or_right_comm]
        · have hne2 : j ≠ idx2.toInt.toNat / 8 := by omega
          rw [setBitSpec_get_ne _ _ j hlt2' hj_s1 hj1 hne2,
              setBitSpec_get_ne bytes _ j hlt1 hj0 hj_s1 hjeq,
              setBitSpec_get_ne _ _ j hlt1' hj_s2 hj2 hjeq,
              setBitSpec_get_ne bytes _ j hlt2 hj0 hj_s2 hne2]
      · by_cases hj1eq : j = idx1.toInt.toNat / 8
        · subst hj1eq
          rw [setBitSpec_get_ne _ _ _ hlt2' hj_s1 hj1 h12,
              setBitSpec_get_self bytes _ hlt1 hj_s1,
              setBitSpec_get_self _ _ hlt1' hj2,
              setBitSpec_get_ne bytes _ _ hlt2 hj0 hlt1' h12]
        · by_cases hj2eq : j = idx2.toInt.toNat / 8
          · subst hj2eq
            rw [setBitSpec_get_self _ _ hlt2' hj1,
                setBitSpec_get_ne bytes _ _ hlt1 hj0 hlt2' (Ne.symm h12),
                setBitSpec_get_ne _ _ _ hlt1' hj_s2 hj2 (Ne.symm h12),
                setBitSpec_get_self bytes _ hlt2 hj_s2]
          · rw [setBitSpec_get_ne _ _ j hlt2' hj_s1 hj1 hj2eq,
                setBitSpec_get_ne bytes _ j hlt1 hj0 hj_s1 hj1eq,
                setBitSpec_get_ne _ _ j hlt1' hj_s2 hj2 hj1eq,
                setBitSpec_get_ne bytes _ j hlt2 hj0 hj_s2 hj2eq]

/-- Tightness of `#no_bounds_check` preconditions on `set_bit` (negative index & OOB UB witnesses)
    plus concrete LSB-first Arrow validity bitmap golden vectors. -/
theorem set_bit_ub_witnesses_and_golden_vectors :
    set_bit wBitmap2 (-1 : I64) = .ub "slice index negative" ∧
    set_bit wBitmap1 (8 : I64) = .ub "slice index out of bounds" ∧
    set_bit wBitmap2 (0 : I64) = .ok #[(1 : U8), (0 : U8)] ∧
    set_bit wBitmap2 (7 : I64) = .ok #[(128 : U8), (0 : U8)] ∧
    set_bit wBitmap2 (8 : I64) = .ok #[(0 : U8), (1 : U8)] ∧
    set_bit wBitmap2 (15 : I64) = .ok #[(0 : U8), (128 : U8)] := by
  repeat first | constructor | decide +kernel

end TinyQueryVerified.Stage28ArrowCProof
