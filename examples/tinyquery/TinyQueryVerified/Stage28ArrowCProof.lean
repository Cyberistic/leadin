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

private theorem concat_with_prefix_ok (pfx f : OdinString) (hp : pfx.size ≤ 44)
    (hf : (f.size : Int) + 45 ≤ i64MaxInt) :
    odinStringConcatenate (#[pfx, f, errUnsupportedSuffix] : OdinSlice OdinString) =
      .ok (pfx ++ f ++ errUnsupportedSuffix) := by
  unfold odinStringConcatenate odinStringJoin
  have hmax : i64MaxInt = 9223372036854775807 := by decide
  have ha3 : (#[pfx, f, errUnsupportedSuffix] : OdinSlice OdinString).size = 3 := rfl
  have h1 : ¬(((#[pfx, f, errUnsupportedSuffix] : OdinSlice OdinString).size : Int) > i64MaxInt) := by
    rw [ha3, hmax]; omega
  have h2 : ¬(((#[] : OdinString).size : Int) > i64MaxInt) := by simp [hmax]
  have h3 : (#[pfx, f, errUnsupportedSuffix] : OdinSlice OdinString).size ≠ 0 := by
    rw [ha3]; omega
  simp only [h1, h2, h3, Bool.or_self, ↓reduceDIte]
  have hloop : odinStringJoinLoop (#[pfx, f, errUnsupportedSuffix] : OdinSlice OdinString)
      #[] 1 pfx = pfx ++ f ++ errUnsupportedSuffix := by
    unfold odinStringJoinLoop
    simp only [ha3, show (1 : Nat) < 3 by decide, ↓reduceDIte]
    unfold odinStringJoinLoop
    simp only [ha3, show (2 : Nat) < 3 by decide, ↓reduceDIte]
    unfold odinStringJoinLoop
    simp only [ha3, show ¬((3 : Nat) < 3) by decide, ↓reduceDIte]
    simp [Array.append_empty]
  have h0 : (#[pfx, f, errUnsupportedSuffix] : OdinSlice OdinString)[0]'(by rw [ha3]; decide) = pfx := rfl
  rw [h0, hloop]
  have hsz : ((pfx ++ f ++ errUnsupportedSuffix).size : Int) ≤ i64MaxInt := by
    have hs : errUnsupportedSuffix.size = 1 := by decide
    simp only [Array.size_append, hs]; omega
  have hng : ¬(((pfx ++ f ++ errUnsupportedSuffix).size : Int) > i64MaxInt) := by omega
  simp only [hng, decide_false, Bool.false_eq_true, ↓reduceIte]

private theorem sliceLen_ok {α : Type} (s : Array α) (hs : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hng : ¬((s.size : Int) > i64MaxInt) := by omega
  simp only [hng, ↓reduceIte]

private theorem int64_toInt_ofInt_nat {n : Nat} (hmax : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  rw [Int64.toInt_ofInt]
  have hsz : Int64.size = 2 ^ 64 := rfl
  rw [hsz]
  unfold i64MaxInt at hmax
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

private theorem sliceGet_const_ok (s : OdinString) (k : Nat) (hlt : k < s.size)
    (hk : (k : Int) ≤ i64MaxInt) :
    sliceGet s (Int64.ofInt (k : Int)) = .ok (s[k]'hlt) := by
  unfold sliceGet
  rw [int64_toInt_ofInt_nat hk]
  have hnn : ¬((k : Int) < 0) := by omega
  simp only [hnn, ↓reduceDIte, Int.toNat_natCast, hlt]

/-- Exact specification of `arrow_c.odin:is_timestamp_format` (`tss:*`, `tsm:*`, `tsu:*`, `tsn:*`). -/
theorem is_timestamp_format_exact (f : OdinString) (hf : (f.size : Int) ≤ i64MaxInt) :
    is_timestamp_format f = .ok (isTimestampFormatSpec f) ∧
    (isTimestampFormatSpec f = true ↔
      ∃ h : 4 ≤ f.size,
        f[0]'(Nat.lt_of_lt_of_le (Nat.zero_lt_succ 3) h) = (116 : U8) ∧
        f[1]'(Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.zero_lt_succ 2)) h) = (115 : U8) ∧
        f[3]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self 3) h) = (58 : U8) ∧
        (f[2]'(Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) h) = (115 : U8) ∨
         f[2]'(Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) h) = (109 : U8) ∨
         f[2]'(Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) h) = (117 : U8) ∨
         f[2]'(Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))) h) = (110 : U8))) := by
  constructor
  · unfold is_timestamp_format isTimestampFormatSpec
    rw [sliceLen_ok f hf, result_bind_ok]
    have hge_iff : (Int64.ofInt (f.size : Int) ≥ (4 : I64)) ↔ 4 ≤ f.size := by
      change (4 : I64) ≤ Int64.ofInt (f.size : Int) ↔ 4 ≤ f.size
      rw [Int64.le_iff_toInt_le, int64_toInt_ofInt_nat hf]
      have h4 : (4 : I64).toInt = 4 := rfl
      omega
    by_cases h4 : 4 ≤ f.size
    · have hge : Int64.ofInt (f.size : Int) ≥ (4 : I64) := hge_iff.mpr h4
      simp only [hge, h4, ↓reduceIte, ↓reduceDIte]
      have hg0 : sliceGet f (0 : I64) = .ok (f[0]'(by omega)) :=
        sliceGet_const_ok f 0 (by omega) (by decide)
      have hg1 : sliceGet f (1 : I64) = .ok (f[1]'(by omega)) :=
        sliceGet_const_ok f 1 (by omega) (by decide)
      have hg2 : sliceGet f (2 : I64) = .ok (f[2]'(by omega)) :=
        sliceGet_const_ok f 2 (by omega) (by decide)
      have hg3 : sliceGet f (3 : I64) = .ok (f[3]'(by omega)) :=
        sliceGet_const_ok f 3 (by omega) (by decide)
      rw [hg0, result_bind_ok]
      cases h0 : (f[0]'(by omega) == (116 : U8)) <;> simp only [Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok, Bool.false_and, Bool.true_and]
      rw [hg1, result_bind_ok]
      cases h1 : (f[1]'(by omega) == (115 : U8)) <;> simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok, Bool.false_and, Bool.true_and]
      rw [hg3, result_bind_ok]
      cases h3 : (f[3]'(by omega) == (58 : U8)) <;> simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok, Bool.false_and, Bool.true_and]
      rw [hg2, result_bind_ok]
      cases h2s : (f[2]'(by omega) == (115 : U8)) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok, Bool.true_or, Bool.false_or]
      cases h2m : (f[2]'(by omega) == (109 : U8)) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, result_bind_ok, Bool.true_or, Bool.false_or]
      cases h2u : (f[2]'(by omega) == (117 : U8)) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.false_or]
    · have hnge : ¬(Int64.ofInt (f.size : Int) ≥ (4 : I64)) := fun h => h4 (hge_iff.mp h)
      simp only [hnge, h4, ↓reduceIte, ↓reduceDIte, result_pure_eq, result_bind_ok]
      rfl
  · unfold isTimestampFormatSpec
    constructor
    · intro h
      by_cases h4 : 4 ≤ f.size
      · simp only [h4, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨⟨h0, h1⟩, h3⟩, h2⟩
        refine ⟨h4, h0, h1, h3, ?_⟩
        rcases h2 with ((h2 | h2) | h2) | h2 <;> simp [h2]
      · simp only [h4, ↓reduceDIte] at h; cases h
    · intro ⟨h4, h0, h1, h3, h2⟩
      simp only [h4, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      refine ⟨⟨⟨h0, h1⟩, h3⟩, ?_⟩
      rcases h2 with h2 | h2 | h2 | h2 <;> simp [h2]

/-! ## Section 1: `format_kind` exact fuel-free total specification -/

private theorem format_kind_leaf_classify (f : OdinString) (hf : (f.size : Int) + 45 ≤ i64MaxInt) :
    (do
      let __sw_5 : OdinString := f
      if ((__sw_5 == wFmtInt64) || (__sw_5 == wFmtInt32) || (__sw_5 == wFmtInt16) || (__sw_5 == wFmtInt8) ||
          (__sw_5 == wFmtUint64) || (__sw_5 == wFmtUint32) || (__sw_5 == wFmtUint16) || (__sw_5 == wFmtUint8) ||
          (__sw_5 == wFmtDate32) || (__sw_5 == wFmtDate64)) then do
        return (eval_Kind.INT, (#[] : OdinString))
      else if ((__sw_5 == wFmtFloat64) || (__sw_5 == wFmtFloat32)) then do
        return (eval_Kind.FLOAT, (#[] : OdinString))
      else if ((__sw_5 == wFmtBool)) then do
        return (eval_Kind.BOOL, (#[] : OdinString))
      else if ((__sw_5 == wFmtUtf8) || (__sw_5 == wFmtLargeUtf8) || (__sw_5 == wFmtBinary) ||
          (__sw_5 == wFmtLargeBinary) || (__sw_5 == wFmtUtf8View) || (__sw_5 == wFmtBinView)) then do
        return (eval_Kind.STRING, (#[] : OdinString))
      else if ((__sw_5 == wFmtNull)) then do
        return (eval_Kind.NULL, (#[] : OdinString))
      else pure ()
      if (← is_timestamp_format f) then do
        return (eval_Kind.INT, (#[] : OdinString))
      return (eval_Kind.NULL, (← odinStringConcatenate (#[errUnsupportedPrefix, f, errUnsupportedSuffix] : OdinSlice OdinString)))) =
    .ok (classifyFormatStr f) := by
  unfold classifyFormatStr
  by_cases hInt : (f == wFmtInt64 || f == wFmtInt32 || f == wFmtInt16 || f == wFmtInt8 ||
      f == wFmtUint64 || f == wFmtUint32 || f == wFmtUint16 || f == wFmtUint8 ||
      f == wFmtDate32 || f == wFmtDate64) = true
  · simp only [hInt, ↓reduceIte, result_pure_eq]
  · simp only [hInt, Bool.false_eq_true, ↓reduceIte]
    by_cases hFlt : (f == wFmtFloat64 || f == wFmtFloat32) = true
    · simp only [hFlt, ↓reduceIte, result_pure_eq]
    · simp only [hFlt, Bool.false_eq_true, ↓reduceIte]
      by_cases hBool : (f == wFmtBool) = true
      · simp only [hBool, ↓reduceIte, result_pure_eq]
      · simp only [hBool, Bool.false_eq_true, ↓reduceIte]
        by_cases hStr : (f == wFmtUtf8 || f == wFmtLargeUtf8 || f == wFmtBinary ||
            f == wFmtLargeBinary || f == wFmtUtf8View || f == wFmtBinView) = true
        · simp only [hStr, ↓reduceIte, result_pure_eq]
        · simp only [hStr, Bool.false_eq_true, ↓reduceIte]
          by_cases hNull : (f == wFmtNull) = true
          · simp only [hNull, ↓reduceIte, result_pure_eq]
          · simp only [hNull, Bool.false_eq_true, ↓reduceIte, result_pure_eq, result_bind_ok]
            rw [(is_timestamp_format_exact f (by omega)).1, result_bind_ok]
            by_cases hTs : isTimestampFormatSpec f = true
            · simp only [hTs, ↓reduceIte]
            · simp only [hTs, Bool.false_eq_true, ↓reduceIte]
              rw [concat_with_prefix_ok errUnsupportedPrefix f (by decide) hf]
              rfl

/-- Exact fuel-free total specification of `arrow_c.odin:format_kind`:
    for EVERY `s : Option Arrow_Schema` with bounded format length (`+ 45 ≤ i64MaxInt`),
    `format_kind s` terminates unconditionally without fuel and equals `.ok (formatKindTotalSpec s)`. -/
theorem format_kind_exact_and_total (s : Option Arrow_Schema)
    (hlen : (formatKindActiveLen s : Int) + 45 ≤ i64MaxInt) :
    format_kind s = .ok (formatKindTotalSpec s) := by
  cases s with
  | none =>
    unfold format_kind formatKindTotalSpec
    simp only [Option.isNone_none, ↓reduceIte, result_pure_eq, result_bind_ok]
  | some a =>
    cases a with
    | mk_none fmt name meta_ flags nch ch rel priv =>
      cases fmt with
      | none =>
        unfold format_kind formatKindTotalSpec formatKindTotalSpecAux
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut,
          result_bind_ok, Arrow_Schema.format, Option.isNone_none, result_pure_eq]
      | some bs =>
        unfold format_kind formatKindTotalSpec formatKindTotalSpecAux
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut,
          result_bind_ok, Arrow_Schema.format, result_pure_eq, Arrow_Schema.dictionary,
          Option.isSome_none]
        simp only [formatKindActiveLen, formatKindActiveLenAux] at hlen
        have hf_le := cstringToString_size_le bs
        exact format_kind_leaf_classify (odinCStringToString (some bs)) (by omega)
    | mk_some fmt name meta_ flags nch ch d rel priv =>
      cases fmt with
      | none =>
        unfold format_kind formatKindTotalSpec formatKindTotalSpecAux
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut,
          result_bind_ok, Arrow_Schema.format, Option.isNone_none, result_pure_eq]
      | some bs =>
        unfold format_kind formatKindTotalSpec formatKindTotalSpecAux
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, derefMut,
          result_bind_ok, Arrow_Schema.format, result_pure_eq, Arrow_Schema.dictionary,
          Option.isSome_some]
        unfold isDictIndexFormatSpec
        by_cases hIdx : (odinCStringToString (some bs) == wFmtInt8 || odinCStringToString (some bs) == wFmtUint8 ||
            odinCStringToString (some bs) == wFmtInt16 || odinCStringToString (some bs) == wFmtUint16 ||
            odinCStringToString (some bs) == wFmtInt32 || odinCStringToString (some bs) == wFmtUint32 ||
            odinCStringToString (some bs) == wFmtInt64 || odinCStringToString (some bs) == wFmtUint64) = true
        · simp only [hIdx, ↓reduceIte]
          cases d with
          | mk_none dfmt dname dmeta dflags dnch dch drel dpriv =>
            cases dfmt with
            | none =>
              simp only [Option.isNone_none, ↓reduceIte]
            | some dbs =>
              simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
              simp only [formatKindActiveLen, formatKindActiveLenAux] at hlen
              have hdf_le := cstringToString_size_le dbs
              exact format_kind_leaf_classify (odinCStringToString (some dbs)) (by omega)
          | mk_some dfmt dname dmeta dflags dnch dch dd drel dpriv =>
            cases dfmt with
            | none =>
              simp only [Option.isNone_none, ↓reduceIte]
            | some dbs =>
              simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_some]
        · simp only [hIdx, Bool.false_eq_true, ↓reduceIte]
          simp only [formatKindActiveLen, formatKindActiveLenAux] at hlen
          have hbs_le : (odinCStringToString (some bs)).size ≤ bs.size := cstringToString_size_le bs
          have hbs_bound : ((odinCStringToString (some bs)).size : Int) + 45 ≤ i64MaxInt := by
            cases d with
            | mk_none dfmt _ _ _ _ _ _ _ =>
              cases dfmt <;> simp only at hlen <;> omega
            | mk_some _ _ _ _ _ _ _ _ _ =>
              simp only at hlen; omega
          rw [concat_with_prefix_ok errUnsupportedDictIdxPrefix (odinCStringToString (some bs)) (by decide) hbs_bound]
          rfl

/-- Complete Arrow C Data Interface format classification for all 20 exact codes, all 4 strict
    timestamp formats (`tss:`, `tsm:`, `tsu:`, `tsn:`), and unsupported formats (plus exact
    biconditional characterizing error-free leaf acceptance). -/
theorem format_kind_complete_classification :
    (format_kind (some (mkLeafSchema (some wFmtInt8))) = .ok (.INT, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtInt16))) = .ok (.INT, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtInt32))) = .ok (.INT, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtInt64))) = .ok (.INT, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtUint8))) = .ok (.INT, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtUint16))) = .ok (.INT, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtUint32))) = .ok (.INT, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtUint64))) = .ok (.INT, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtDate32))) = .ok (.INT, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtDate64))) = .ok (.INT, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtFloat32))) = .ok (.FLOAT, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtFloat64))) = .ok (.FLOAT, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtBool))) = .ok (.BOOL, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtUtf8))) = .ok (.STRING, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtLargeUtf8))) = .ok (.STRING, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtBinary))) = .ok (.STRING, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtLargeBinary))) = .ok (.STRING, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtUtf8View))) = .ok (.STRING, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtBinView))) = .ok (.STRING, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtNull))) = .ok (.NULL, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtTsSec))) = .ok (.INT, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtTsMilli))) = .ok (.INT, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtTsValid))) = .ok (.INT, #[]) ∧
     format_kind (some (mkLeafSchema (some wFmtTsNano))) = .ok (.INT, #[])) ∧
    (∀ f : OdinString,
      noNulBytes f → (f.size : Int) + 45 ≤ i64MaxInt →
      ((∃ k : eval_Kind, format_kind (some (mkLeafSchema (some f))) = .ok (k, #[])) ↔
        isAcceptedFormatStr f)) := by
  refine ⟨by repeat first | constructor | decide +kernel, ?_⟩
  intro f hno hlen
  have hl : formatKindActiveLen (some (mkLeafSchema (some f))) = f.size := rfl
  have hex := format_kind_exact_and_total (some (mkLeafSchema (some f))) (by rw [hl]; exact hlen)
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
      else if isTimestampFormatSpec f = true then (eval_Kind.INT, #[])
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
              by_cases hTs : isTimestampFormatSpec f = true
              · have hts_ex := (is_timestamp_format_exact f (by omega)).2.mp hTs
                repeat right
                exact hts_ex
              · simp only [hTs] at hpair
                have herr : errUnsupportedPrefix ++ f ++ errUnsupportedSuffix = #[] :=
                  (Prod.mk.inj hpair).2
                have hsz := congrArg Array.size herr
                have hp : errUnsupportedPrefix.size = 27 := by decide
                simp only [Array.size_append, hp, List.size_toArray, List.length_nil] at hsz
                omega
  · intro hacc
    rcases hacc with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|⟨hge, h0, h1, h3, h2⟩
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
    · have hTs : isTimestampFormatSpec f = true :=
        (is_timestamp_format_exact f (by omega)).2.mpr ⟨hge, h0, h1, h3, h2⟩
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
    format_kind none = .ok (.NULL, errMissingFormat) ∧
    (∀ dict : Option Arrow_Schema,
      format_kind (some (mkDictSchema none dict)) = .ok (.NULL, errMissingFormat)) ∧
    (∀ pfx junk : OdinString,
      noNulBytes pfx → ((pfx ++ #[(0 : U8)] ++ junk).size : Int) + 45 ≤ i64MaxInt →
      format_kind (some (mkLeafSchema (some (pfx ++ #[(0 : U8)] ++ junk)))) =
        .ok (classifyFormatStr pfx)) ∧
    format_kind (some (mkLeafSchema (some wFmtInt64NulJunk))) = .ok (.INT, #[]) := by
  refine ⟨by decide +kernel, ?_, ?_, by decide +kernel⟩
  · intro dict
    cases dict with
    | none => exact format_kind_exact_and_total (some (mkDictSchema none none)) (show (0 : Int) + 45 ≤ i64MaxInt by decide)
    | some d => exact format_kind_exact_and_total (some (mkDictSchema none (some d))) (show (0 : Int) + 45 ≤ i64MaxInt by decide)
  · intro pfx junk hno hlen
    have hl : formatKindActiveLen (some (mkLeafSchema (some (pfx ++ #[(0 : U8)] ++ junk)))) =
        (pfx ++ #[(0 : U8)] ++ junk).size := rfl
    have hex := format_kind_exact_and_total
      (some (mkLeafSchema (some (pfx ++ #[(0 : U8)] ++ junk)))) (by rw [hl]; exact hlen)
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
    (∀ k : eval_Kind,
      (kind_arrow_format k >>= fun fmt => format_kind (some (mkLeafSchema fmt))) = .ok (k, #[])) := by
  have hex : ∀ k : eval_Kind, kind_arrow_format k = .ok (kindArrowFormatSpec k) := by
    intro k; cases k <;> decide
  refine ⟨hex, ?_, ?_⟩
  · intro k1 k2 heq
    rw [hex k1, hex k2] at heq
    cases k1 <;> cases k2 <;> first | rfl | (exfalso; revert heq; decide)
  · intro k
    cases k <;> decide +kernel

/-! ## Section 3: Post-fix strict timestamp, dictionary index, and single-level dictionary safety -/

/-- Post-fix strict validation & dictionary safety of `arrow_c.odin:format_kind`:
    1. **Strict timestamp validation**: malformed `"ts"`, `"tsX"`, `"tsX:"`, `"tssX"`, `"ts_bogus"`,
       and `"ts:"` are ALL rejected with `"arrow: unsupported format '...'"`.
    2. **Universal dictionary index validation**: for ANY dictionary schema with NUL-free index format `idxFmt`
       failing `isDictIndexFormatSpec`, `format_kind` rejects it with `"arrow: unsupported dictionary index format '...'"`
       (including `"bogus"`, `""`, `"u"`, `"g"`, `"tdD"`), while valid integer index formats (`"c"`, `"i"`, `"l"`, etc.)
       resolve to their dictionary value kind.
    3. **Universal nested-dictionary rejection (zero recursion / zero fuel)**: for ANY 2+-level dictionary schema
       with valid integer index format and non-nil inner format, `format_kind` returns `.ok (.NULL, errNestedDict)`.
    4. **Unsupported & wrong-case Arrow formats** (`"d:10,2"`, `"e"`, `"tts"`, `"tDs"`, `"tiM"`, `"w:16"`, `""`,
       `"G"`, `"B"`, `"N"`, `"TSs:"`) remain strictly rejected. -/
theorem format_kind_strict_validation_and_dict_safety :
    (format_kind (some (mkLeafSchema (some wFmtTsBare))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtTsBare ++ errUnsupportedSuffix) ∧
     format_kind (some (mkLeafSchema (some wFmtTsBadUnit))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtTsBadUnit ++ errUnsupportedSuffix) ∧
     format_kind (some (mkLeafSchema (some wFmtTsBadUnitColon))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtTsBadUnitColon ++ errUnsupportedSuffix) ∧
     format_kind (some (mkLeafSchema (some wFmtTsNoColon))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtTsNoColon ++ errUnsupportedSuffix) ∧
     format_kind (some (mkLeafSchema (some wFmtTsBogus))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtTsBogus ++ errUnsupportedSuffix) ∧
     format_kind (some (mkLeafSchema (some wFmtTsNoUnit))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtTsNoUnit ++ errUnsupportedSuffix)) ∧
    (∀ (idxFmt : OdinString) (d : Arrow_Schema),
      noNulBytes idxFmt →
      isDictIndexFormatSpec idxFmt = false →
      (formatKindActiveLen (some (mkDictSchema (some idxFmt) (some d))) : Int) + 45 ≤ i64MaxInt →
      format_kind (some (mkDictSchema (some idxFmt) (some d))) =
        .ok (.NULL, errUnsupportedDictIdxPrefix ++ idxFmt ++ errUnsupportedSuffix)) ∧
    (∀ (idxFmt valFmt : OdinString) (dd : Arrow_Schema),
      noNulBytes idxFmt →
      isDictIndexFormatSpec idxFmt = true →
      (idxFmt.size : Int) + 45 ≤ i64MaxInt →
      format_kind (some (mkDictSchema (some idxFmt) (some (mkDictSchema (some valFmt) (some dd))))) =
        .ok (.NULL, errNestedDict)) ∧
    (format_kind (some (mkDictSchema (some wFmtInt8) (some (mkLeafSchema (some wFmtUtf8))))) = .ok (.STRING, #[]) ∧
     format_kind (some (mkDictSchema (some wFmtBogus) (some (mkLeafSchema (some wFmtInt64))))) =
       .ok (.NULL, errUnsupportedDictIdxPrefix ++ wFmtBogus ++ errUnsupportedSuffix) ∧
     format_kind (some (mkDictSchema (some wFmtEmpty) (some (mkLeafSchema (some wFmtUtf8))))) =
       .ok (.NULL, errUnsupportedDictIdxPrefix ++ wFmtEmpty ++ errUnsupportedSuffix) ∧
     format_kind (some (mkDictSchema (some wFmtInt8) (some (mkDictSchema (some wFmtInt8) (some (mkLeafSchema (some wFmtInt64))))))) =
       .ok (.NULL, errNestedDict)) ∧
    (format_kind (some (mkLeafSchema (some wFmtDecimal))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtDecimal ++ errUnsupportedSuffix) ∧
     format_kind (some (mkLeafSchema (some wFmtFloat16))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtFloat16 ++ errUnsupportedSuffix) ∧
     format_kind (some (mkLeafSchema (some wFmtTime32s))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtTime32s ++ errUnsupportedSuffix) ∧
     format_kind (some (mkLeafSchema (some wFmtDurationS))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtDurationS ++ errUnsupportedSuffix) ∧
     format_kind (some (mkLeafSchema (some wFmtIntervalM))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtIntervalM ++ errUnsupportedSuffix) ∧
     format_kind (some (mkLeafSchema (some wFmtFixedBin16))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtFixedBin16 ++ errUnsupportedSuffix) ∧
     format_kind (some (mkLeafSchema (some wFmtEmpty))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtEmpty ++ errUnsupportedSuffix) ∧
     format_kind (some (mkLeafSchema (some wFmtUpperG))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtUpperG ++ errUnsupportedSuffix) ∧
     format_kind (some (mkLeafSchema (some wFmtUpperB))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtUpperB ++ errUnsupportedSuffix) ∧
     format_kind (some (mkLeafSchema (some wFmtUpperN))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtUpperN ++ errUnsupportedSuffix) ∧
     format_kind (some (mkLeafSchema (some wFmtUpperTs))) = .ok (.NULL, errUnsupportedPrefix ++ wFmtUpperTs ++ errUnsupportedSuffix)) := by
  refine ⟨by repeat first | constructor | decide +kernel, ?_, ?_, by repeat first | constructor | decide +kernel, by repeat first | constructor | decide +kernel⟩
  · intro idxFmt d hno hbad hlen
    rw [format_kind_exact_and_total _ hlen]
    unfold formatKindTotalSpec formatKindTotalSpecAux
    dsimp only
    rw [cstringToString_no_nul idxFmt hno, hbad]
    rfl
  · intro idxFmt valFmt dd hno hok hlen
    have hl : formatKindActiveLen (some (mkDictSchema (some idxFmt) (some (mkDictSchema (some valFmt) (some dd))))) = idxFmt.size := rfl
    rw [format_kind_exact_and_total _ (by rw [hl]; exact hlen)]
    unfold formatKindTotalSpec formatKindTotalSpecAux
    dsimp only
    rw [cstringToString_no_nul idxFmt hno, hok]
    rfl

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
