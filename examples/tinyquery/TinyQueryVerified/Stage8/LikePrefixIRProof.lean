import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import LeadinTrusted.OdinIR
import TinyQueryVerified.Stage8.LikePrefixIRCaptured
import TinyQueryVerified.Stage8.LikePrefixIRSpec

namespace TinyQueryVerified.Stage8.LikePrefixIRProof

open LeadinTrusted
open TinyQueryVerified.Stage8.LikePrefixIRCaptured
open TinyQueryVerified.Stage8.LikePrefixIRSpec

private theorem int64_toInt_ofInt_nat {n : Nat} (h : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  unfold i64MaxInt at h
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem sliceLen_of_size_le {α : Type} {s : Array α}
    (h : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = .ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hnot : ¬((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]

private theorem sliceGet_of_lt {α : Type} {s : Array α} {i : I64} {idx : Nat}
    (hi : i.toInt = (idx : Int)) (hlt : idx < s.size) :
    sliceGet s i = .ok (s[idx]'hlt) := by
  unfold sliceGet
  have hnn : ¬(i.toInt < 0) := by omega
  have hnat : i.toInt.toNat = idx := by omega
  simp only [hnn, ↓reduceDIte, hnat, hlt]

private theorem sliceSub_of_le {α : Type} {s : Array α} {lo hi : I64}
    (hlo : 0 ≤ lo.toInt) (hle : lo.toInt ≤ hi.toInt)
    (hhi : hi.toInt.toNat ≤ s.size) :
    sliceSub s lo hi = .ok (s.extract lo.toInt.toNat hi.toInt.toNat) := by
  unfold sliceSub
  have h1 : ¬(lo.toInt < 0) := by omega
  have h2 : ¬(lo.toInt > hi.toInt) := by omega
  have h3 : ¬(hi.toInt.toNat > s.size) := by omega
  simp only [h1, h2, h3, ↓reduceIte]

private theorem envLookup_pat_envSet {name : String} (hne : ("pat" : String) ≠ name)
    {env : IREnv} {pat : OdinString} {v : IRVal}
    (h : envLookup env "pat" = some (.vSlice pat)) :
    envLookup (envSet env name v) "pat" = some (.vSlice pat) := by
  rw [envLookup_envSet_of_ne hne]
  exact h

private def srcBody (pat : OdinString) :
    I64 → (OdinBool × OdinString) →
      Result (LoopStep (OdinBool × OdinString) (OdinString × OdinBool)) :=
  fun (i : I64) (__bst_2 : (OdinBool × OdinString)) => do
    let (__bst_2_exact, __bst_2_prefix_) := __bst_2
    let mut exact : OdinBool := __bst_2_exact
    let mut prefix_ : OdinString := __bst_2_prefix_
    let __init_3 : U8 := (← sliceGet (pat) (i))
    let mut c : U8 := __init_3
    if (((c == (37 : U8)) || (c == (95 : U8))) || (c == (92 : U8))) then do
      return LoopStep.ret (((← sliceSub (pat) ((0 : I64)) (i)), false))
    return LoopStep.cont (exact, prefix_)

private def irBody : IRStmt :=
  (.seq (.decl "c" (.sliceGet (.var "pat") (.var "i")))
    (.ifStmt
      (.binOrBool
        (.binOrBool (.binEqU8 (.var "c") (.litU8 37)) (.binEqU8 (.var "c") (.litU8 95)))
        (.binEqU8 (.var "c") (.litU8 92)))
      (.retTuple (.sliceSub (.var "pat") (.litI64 0) (.var "i")) (.litBool false))
      (.noop)))

private theorem srcBody_get_ub {pat : OdinString} {i : I64}
    {exact : OdinBool} {prefix_ : OdinString} {m : String}
    (hget : sliceGet pat i = .ub m) :
    srcBody pat i (exact, prefix_) = .ub m := by
  simp only [srcBody, hget, result_bind_ub]

private theorem srcBody_special_ok {pat : OdinString} {i : I64} {c : U8}
    {sub : OdinString} {exact : OdinBool} {prefix_ : OdinString}
    (hget : sliceGet pat i = .ok c)
    (hcond : (((c == (37 : U8)) || (c == (95 : U8))) || (c == (92 : U8))) = true)
    (hsub : sliceSub pat (0 : I64) i = .ok sub) :
    srcBody pat i (exact, prefix_) = .ok (.ret (sub, false)) := by
  simp only [srcBody, hget, hcond, ↓reduceIte, hsub,
    result_bind_ok, result_pure_eq]

private theorem srcBody_special_ub {pat : OdinString} {i : I64} {c : U8}
    {m : String} {exact : OdinBool} {prefix_ : OdinString}
    (hget : sliceGet pat i = .ok c)
    (hcond : (((c == (37 : U8)) || (c == (95 : U8))) || (c == (92 : U8))) = true)
    (hsub : sliceSub pat (0 : I64) i = .ub m) :
    srcBody pat i (exact, prefix_) = .ub m := by
  simp only [srcBody, hget, hcond, ↓reduceIte, hsub,
    result_bind_ok, result_pure_eq, result_bind_ub]

private theorem srcBody_normal {pat : OdinString} {i : I64} {c : U8}
    {exact : OdinBool} {prefix_ : OdinString}
    (hget : sliceGet pat i = .ok c)
    (hcond : (((c == (37 : U8)) || (c == (95 : U8))) || (c == (92 : U8))) = false) :
    srcBody pat i (exact, prefix_) = .ok (.cont (exact, prefix_)) := by
  simp only [srcBody, hget, hcond, Bool.false_eq_true, ↓reduceIte,
    result_bind_ok, result_pure_eq]

private theorem irCond_eval {env : IREnv} {h : SepHeap} {c : U8} {b : Bool}
    (hc : envLookup env "c" = some (.vU8 c))
    (hcond : (((c == (37 : U8)) || (c == (95 : U8))) || (c == (92 : U8))) = b) :
    evalIRExpr env h
      (.binOrBool
        (.binOrBool (.binEqU8 (.var "c") (.litU8 37)) (.binEqU8 (.var "c") (.litU8 95)))
        (.binEqU8 (.var "c") (.litU8 92)))
      = .ok (.vBool b) := by
  cases h1 : (c == (37 : U8)) <;> cases h2 : (c == (95 : U8)) <;>
    cases h3 : (c == (92 : U8)) <;>
    simp [evalIRExpr, hc, h1, h2, h3] at hcond ⊢ <;> exact hcond

private theorem irGet_ok {env : IREnv} {h : SepHeap} {pat : OdinString}
    {idx : I64} {c : U8}
    (hpat : envLookup env "pat" = some (.vSlice pat))
    (hi : envLookup env "i" = some (.vI64 idx))
    (hget : sliceGet pat idx = .ok c) :
    evalIRExpr env h (.sliceGet (.var "pat") (.var "i")) = .ok (.vU8 c) :=
  evalIRExpr_sliceGet (evalIRExpr_var_some hpat) (evalIRExpr_var_some hi) hget

private theorem irGet_ub {env : IREnv} {h : SepHeap} {pat : OdinString}
    {idx : I64} {m : String}
    (hpat : envLookup env "pat" = some (.vSlice pat))
    (hi : envLookup env "i" = some (.vI64 idx))
    (hget : sliceGet pat idx = .ub m) :
    evalIRExpr env h (.sliceGet (.var "pat") (.var "i")) = .ub m := by
  simp [evalIRExpr, hpat, hi, hget]

private theorem irSub_ok {env : IREnv} {h : SepHeap} {pat : OdinString}
    {idx : I64} {sub : OdinString}
    (hpat : envLookup env "pat" = some (.vSlice pat))
    (hi : envLookup env "i" = some (.vI64 idx))
    (hsub : sliceSub pat (0 : I64) idx = .ok sub) :
    evalIRExpr env h (.sliceSub (.var "pat") (.litI64 0) (.var "i")) =
      .ok (.vSlice sub) :=
  evalIRExpr_sliceSub (evalIRExpr_var_some hpat) rfl (evalIRExpr_var_some hi) hsub

private theorem irSub_ub {env : IREnv} {h : SepHeap} {pat : OdinString}
    {idx : I64} {m : String}
    (hpat : envLookup env "pat" = some (.vSlice pat))
    (hi : envLookup env "i" = some (.vI64 idx))
    (hsub : sliceSub pat (0 : I64) idx = .ub m) :
    evalIRExpr env h (.sliceSub (.var "pat") (.litI64 0) (.var "i")) = .ub m := by
  simp [evalIRExpr, hpat, hi, hsub]

private theorem irSliceLen_ub {env : IREnv} {h : SepHeap} {pat : OdinString}
    {m : String}
    (hpat : envLookup env "pat" = some (.vSlice pat))
    (hlen : sliceLen pat = .ub m) :
    evalIRExpr env h (.sliceLen (.var "pat")) = .ub m := by
  simp [evalIRExpr, hpat, hlen]

private theorem irStep_get_ub {env : IREnv} {h : SepHeap} {pat : OdinString}
    {idx : I64} {m : String}
    (hpat : envLookup env "pat" = some (.vSlice pat))
    (hget : sliceGet pat idx = .ub m) :
    evalIRStmt (envSet env "i" (.vI64 idx)) h irBody = .ub m := by
  have hpatI : envLookup (envSet env "i" (.vI64 idx)) "pat" = some (.vSlice pat) :=
    envLookup_pat_envSet (by decide) hpat
  have hiI : envLookup (envSet env "i" (.vI64 idx)) "i" = some (.vI64 idx) := by
    simp
  have hgetIR : evalIRExpr (envSet env "i" (.vI64 idx)) h
      (.sliceGet (.var "pat") (.var "i")) = .ub m :=
    irGet_ub hpatI hiI hget
  simp [irBody, evalIRStmt, hgetIR]

private theorem irStep_special_ok {env : IREnv} {h : SepHeap} {pat : OdinString}
    {idx : I64} {c : U8} {sub : OdinString}
    (hpat : envLookup env "pat" = some (.vSlice pat))
    (hget : sliceGet pat idx = .ok c)
    (hcond : (((c == (37 : U8)) || (c == (95 : U8))) || (c == (92 : U8))) = true)
    (hsub : sliceSub pat (0 : I64) idx = .ok sub) :
    evalIRStmt (envSet env "i" (.vI64 idx)) h irBody =
      .ok (.returned (.vTuple (.vSlice sub) (.vBool false)) h) := by
  have hpatI : envLookup (envSet env "i" (.vI64 idx)) "pat" = some (.vSlice pat) :=
    envLookup_pat_envSet (by decide) hpat
  have hiI : envLookup (envSet env "i" (.vI64 idx)) "i" = some (.vI64 idx) := by
    simp
  have hpatC : envLookup (envSet (envSet env "i" (.vI64 idx)) "c" (.vU8 c)) "pat" =
      some (.vSlice pat) :=
    envLookup_pat_envSet (by decide) hpatI
  have hiC : envLookup (envSet (envSet env "i" (.vI64 idx)) "c" (.vU8 c)) "i" =
      some (.vI64 idx) := by
    rw [envLookup_envSet_of_ne (by decide : ("i" : String) ≠ "c")]
    simp
  have hcC : envLookup (envSet (envSet env "i" (.vI64 idx)) "c" (.vU8 c)) "c" =
      some (.vU8 c) := by
    simp
  have hgetIR : evalIRExpr (envSet env "i" (.vI64 idx)) h
      (.sliceGet (.var "pat") (.var "i")) = .ok (.vU8 c) :=
    irGet_ok hpatI hiI hget
  have hcondIR : evalIRExpr (envSet (envSet env "i" (.vI64 idx)) "c" (.vU8 c)) h
      (.binOrBool
        (.binOrBool (.binEqU8 (.var "c") (.litU8 37)) (.binEqU8 (.var "c") (.litU8 95)))
        (.binEqU8 (.var "c") (.litU8 92))) = .ok (.vBool true) :=
    irCond_eval hcC hcond
  have hsubIR : evalIRExpr (envSet (envSet env "i" (.vI64 idx)) "c" (.vU8 c)) h
      (.sliceSub (.var "pat") (.litI64 0) (.var "i")) = .ok (.vSlice sub) :=
    irSub_ok hpatC hiC hsub
  simp only [irBody, evalIRStmt_seq_next (evalIRStmt_decl hgetIR),
    evalIRStmt_ifStmt_true hcondIR,
    evalIRStmt_retTuple hsubIR (evalIRExpr_litBool _ _ _)]

private theorem irStep_special_ub {env : IREnv} {h : SepHeap} {pat : OdinString}
    {idx : I64} {c : U8} {m : String}
    (hpat : envLookup env "pat" = some (.vSlice pat))
    (hget : sliceGet pat idx = .ok c)
    (hcond : (((c == (37 : U8)) || (c == (95 : U8))) || (c == (92 : U8))) = true)
    (hsub : sliceSub pat (0 : I64) idx = .ub m) :
    evalIRStmt (envSet env "i" (.vI64 idx)) h irBody = .ub m := by
  have hpatI : envLookup (envSet env "i" (.vI64 idx)) "pat" = some (.vSlice pat) :=
    envLookup_pat_envSet (by decide) hpat
  have hiI : envLookup (envSet env "i" (.vI64 idx)) "i" = some (.vI64 idx) := by
    simp
  have hpatC : envLookup (envSet (envSet env "i" (.vI64 idx)) "c" (.vU8 c)) "pat" =
      some (.vSlice pat) :=
    envLookup_pat_envSet (by decide) hpatI
  have hiC : envLookup (envSet (envSet env "i" (.vI64 idx)) "c" (.vU8 c)) "i" =
      some (.vI64 idx) := by
    rw [envLookup_envSet_of_ne (by decide : ("i" : String) ≠ "c")]
    simp
  have hcC : envLookup (envSet (envSet env "i" (.vI64 idx)) "c" (.vU8 c)) "c" =
      some (.vU8 c) := by
    simp
  have hgetIR : evalIRExpr (envSet env "i" (.vI64 idx)) h
      (.sliceGet (.var "pat") (.var "i")) = .ok (.vU8 c) :=
    irGet_ok hpatI hiI hget
  have hcondIR : evalIRExpr (envSet (envSet env "i" (.vI64 idx)) "c" (.vU8 c)) h
      (.binOrBool
        (.binOrBool (.binEqU8 (.var "c") (.litU8 37)) (.binEqU8 (.var "c") (.litU8 95)))
        (.binEqU8 (.var "c") (.litU8 92))) = .ok (.vBool true) :=
    irCond_eval hcC hcond
  have hsubIR : evalIRExpr (envSet (envSet env "i" (.vI64 idx)) "c" (.vU8 c)) h
      (.sliceSub (.var "pat") (.litI64 0) (.var "i")) = .ub m :=
    irSub_ub hpatC hiC hsub
  simp only [irBody, evalIRStmt_seq_next (evalIRStmt_decl hgetIR),
    evalIRStmt_ifStmt_true hcondIR]
  simp [evalIRStmt, hsubIR]

private theorem irStep_normal {env : IREnv} {h : SepHeap} {pat : OdinString}
    {idx : I64} {c : U8}
    (hpat : envLookup env "pat" = some (.vSlice pat))
    (hget : sliceGet pat idx = .ok c)
    (hcond : (((c == (37 : U8)) || (c == (95 : U8))) || (c == (92 : U8))) = false) :
    evalIRStmt (envSet env "i" (.vI64 idx)) h irBody =
      .ok (.next (envSet (envSet env "i" (.vI64 idx)) "c" (.vU8 c)) h) := by
  have hpatI : envLookup (envSet env "i" (.vI64 idx)) "pat" = some (.vSlice pat) :=
    envLookup_pat_envSet (by decide) hpat
  have hiI : envLookup (envSet env "i" (.vI64 idx)) "i" = some (.vI64 idx) := by
    simp
  have hcC : envLookup (envSet (envSet env "i" (.vI64 idx)) "c" (.vU8 c)) "c" =
      some (.vU8 c) := by
    simp
  have hgetIR : evalIRExpr (envSet env "i" (.vI64 idx)) h
      (.sliceGet (.var "pat") (.var "i")) = .ok (.vU8 c) :=
    irGet_ok hpatI hiI hget
  have hcondIR : evalIRExpr (envSet (envSet env "i" (.vI64 idx)) "c" (.vU8 c)) h
      (.binOrBool
        (.binOrBool (.binEqU8 (.var "c") (.litU8 37)) (.binEqU8 (.var "c") (.litU8 95)))
        (.binEqU8 (.var "c") (.litU8 92))) = .ok (.vBool false) :=
    irCond_eval hcC hcond
  simp only [irBody, evalIRStmt_seq_next (evalIRStmt_decl hgetIR),
    evalIRStmt_ifStmt_false hcondIR, evalIRStmt_noop]

private theorem loop_corr (pat : OdinString) :
    ∀ (rem : Nat) (cur : Int) (env : IREnv) (h : SepHeap)
      (exact : OdinBool) (prefix_ : OdinString),
      envLookup env "pat" = some (.vSlice pat) →
      ((∃ m, rangeLoopNat cur rem (exact, prefix_) (srcBody pat) = .ub m ∧
          evalIRRangeLoopNat (fun e hp => evalIRStmt e hp irBody) "i" cur rem env h =
            .ub m) ∨
       (∃ env', rangeLoopNat cur rem (exact, prefix_) (srcBody pat) =
            .ok (.done (exact, prefix_)) ∧
          evalIRRangeLoopNat (fun e hp => evalIRStmt e hp irBody) "i" cur rem env h =
            .ok (.next env' h) ∧
          envLookup env' "pat" = some (.vSlice pat)) ∨
       (∃ r : OdinString × OdinBool,
          rangeLoopNat cur rem (exact, prefix_) (srcBody pat) = .ok (.ret r) ∧
          r.2 = false ∧
          evalIRRangeLoopNat (fun e hp => evalIRStmt e hp irBody) "i" cur rem env h =
            .ok (.returned (.vTuple (.vSlice r.1) (.vBool r.2)) h))) := by
  intro rem
  induction rem with
  | zero =>
    intro cur env h exact prefix_ hpat
    exact Or.inr (Or.inl ⟨env, rfl, rfl, hpat⟩)
  | succ rem ih =>
    intro cur env h exact prefix_ hpat
    cases hget : sliceGet pat (Int64.ofInt cur) with
    | ub m =>
      refine Or.inl ⟨m, ?_, ?_⟩
      · have hbody : srcBody pat (Int64.ofInt cur) (exact, prefix_) = .ub m :=
          srcBody_get_ub hget
        simp only [rangeLoopNat, hbody, result_bind_ub]
      · have hbody : evalIRStmt (envSet env "i" (.vI64 (Int64.ofInt cur))) h irBody =
            .ub m :=
          irStep_get_ub hpat hget
        simp only [evalIRRangeLoopNat_succ, hbody, result_bind_ub]
    | ok c =>
      cases hcond : (((c == (37 : U8)) || (c == (95 : U8))) || (c == (92 : U8))) with
      | false =>
        have hsrcBody : srcBody pat (Int64.ofInt cur) (exact, prefix_) =
            .ok (.cont (exact, prefix_)) :=
          srcBody_normal hget hcond
        have hIRBody : evalIRStmt (envSet env "i" (.vI64 (Int64.ofInt cur))) h irBody =
            .ok (.next (envSet (envSet env "i" (.vI64 (Int64.ofInt cur))) "c"
              (.vU8 c)) h) :=
          irStep_normal hpat hget hcond
        have hpatI : envLookup (envSet env "i" (.vI64 (Int64.ofInt cur))) "pat" =
            some (.vSlice pat) :=
          envLookup_pat_envSet (by decide) hpat
        have hpatC : envLookup (envSet (envSet env "i" (.vI64 (Int64.ofInt cur)))
            "c" (.vU8 c)) "pat" = some (.vSlice pat) :=
          envLookup_pat_envSet (by decide) hpatI
        have hsrcSucc : rangeLoopNat cur (rem + 1) (exact, prefix_) (srcBody pat) =
            rangeLoopNat (cur + 1) rem (exact, prefix_) (srcBody pat) := by
          simp only [rangeLoopNat, hsrcBody, result_bind_ok]
        have hIRSucc : evalIRRangeLoopNat (fun e hp => evalIRStmt e hp irBody) "i"
            cur (rem + 1) env h =
            evalIRRangeLoopNat (fun e hp => evalIRStmt e hp irBody) "i" (cur + 1) rem
              (envSet (envSet env "i" (.vI64 (Int64.ofInt cur))) "c" (.vU8 c)) h := by
          simp only [evalIRRangeLoopNat_succ, hIRBody, result_bind_ok]
        have hih := ih (cur + 1)
          (envSet (envSet env "i" (.vI64 (Int64.ofInt cur))) "c" (.vU8 c))
          h exact prefix_ hpatC
        rcases hih with ⟨m, hs, hi⟩ | ⟨env', hs, hi, hp'⟩ | ⟨r, hrs, hr2, hi⟩
        · refine Or.inl ⟨m, ?_, ?_⟩
          · rw [hsrcSucc]; exact hs
          · rw [hIRSucc]; exact hi
        · refine Or.inr (Or.inl ⟨env', ?_, ?_, hp'⟩)
          · rw [hsrcSucc]; exact hs
          · rw [hIRSucc]; exact hi
        · refine Or.inr (Or.inr ⟨r, ?_, hr2, ?_⟩)
          · rw [hsrcSucc]; exact hrs
          · rw [hIRSucc]; exact hi
      | true =>
        cases hsub : sliceSub pat (0 : I64) (Int64.ofInt cur) with
        | ub m =>
          refine Or.inl ⟨m, ?_, ?_⟩
          · have hbody : srcBody pat (Int64.ofInt cur) (exact, prefix_) = .ub m :=
              srcBody_special_ub hget hcond hsub
            simp only [rangeLoopNat, hbody, result_bind_ub]
          · have hbody : evalIRStmt (envSet env "i" (.vI64 (Int64.ofInt cur))) h
                irBody = .ub m :=
              irStep_special_ub hpat hget hcond hsub
            simp only [evalIRRangeLoopNat_succ, hbody, result_bind_ub]
        | ok sub =>
          refine Or.inr (Or.inr ⟨(sub, false), ?_, rfl, ?_⟩)
          · have hbody : srcBody pat (Int64.ofInt cur) (exact, prefix_) =
                .ok (.ret (sub, false)) :=
              srcBody_special_ok hget hcond hsub
            simp only [rangeLoopNat, hbody, result_bind_ok]
          · have hbody : evalIRStmt (envSet env "i" (.vI64 (Int64.ofInt cur))) h
                irBody =
                .ok (.returned (.vTuple (.vSlice sub) (.vBool false)) h) :=
              irStep_special_ok hpat hget hcond hsub
            simp only [evalIRRangeLoopNat_succ, hbody, result_bind_ok]

private theorem src_unfold {pat : OdinString} {n : I64}
    (hlen : sliceLen pat = .ok n) :
    like_static_prefix pat =
      (rangeLoop (0 : I64) n (false, (#[] : OdinString)) (srcBody pat) >>= fun out =>
        match out with
        | .ret r => .ok r
        | .done _ => .ok (pat, true)) := by
  unfold like_static_prefix
  simp only [hlen, result_bind_ok]
  rfl

private theorem ir_body_eq : like_static_prefix_ir.body =
    (.seq (.rangeLoop "i" (.litI64 0) (.sliceLen (.var "pat")) irBody)
      (.retTuple (.var "pat") (.litBool true))) := rfl

private theorem srcRangeLoop_lt {n : I64} {st : OdinBool × OdinString}
    {body : I64 → (OdinBool × OdinString) →
      Result (LoopStep (OdinBool × OdinString) (OdinString × OdinBool))}
    (hlt : (0 : I64).toInt < n.toInt) :
    rangeLoop (0 : I64) n st body =
      rangeLoopNat (0 : I64).toInt (n.toInt - (0 : I64).toInt).toNat st body := by
  simp only [rangeLoop, hlt, ↓reduceIte]

private theorem srcRangeLoop_not_lt {n : I64} {st : OdinBool × OdinString}
    {body : I64 → (OdinBool × OdinString) →
      Result (LoopStep (OdinBool × OdinString) (OdinString × OdinBool))}
    (hlt : ¬ (0 : I64).toInt < n.toInt) :
    rangeLoop (0 : I64) n st body = .ok (.done st) := by
  simp only [rangeLoop, hlt, ↓reduceIte]

private theorem src_of_loop_done {pat : OdinString} {n : I64}
    {st : OdinBool × OdinString}
    (hlen : sliceLen pat = .ok n)
    (hloop : rangeLoop (0 : I64) n (false, (#[] : OdinString)) (srcBody pat) =
      .ok (.done st)) :
    like_static_prefix pat = .ok (pat, true) := by
  rw [src_unfold hlen]
  simp only [hloop, result_bind_ok]

private theorem src_of_loop_ret {pat : OdinString} {n : I64}
    {r : OdinString × OdinBool}
    (hlen : sliceLen pat = .ok n)
    (hloop : rangeLoop (0 : I64) n (false, (#[] : OdinString)) (srcBody pat) =
      .ok (.ret r)) :
    like_static_prefix pat = .ok r := by
  rw [src_unfold hlen]
  simp only [hloop, result_bind_ok]

private theorem src_of_loop_ub {pat : OdinString} {n : I64} {m : String}
    (hlen : sliceLen pat = .ok n)
    (hloop : rangeLoop (0 : I64) n (false, (#[] : OdinString)) (srcBody pat) =
      .ub m) :
    like_static_prefix pat = .ub m := by
  rw [src_unfold hlen]
  simp only [hloop, result_bind_ub]

private theorem evalIRProc_of_body_returned {pat : OdinString} {h : SepHeap}
    {v : IRVal}
    (hb : evalIRStmt [("pat", .vSlice pat)] h like_static_prefix_ir.body =
      .ok (.returned v h)) :
    evalIRProc like_static_prefix_ir [.vSlice pat] h = .ok (v, h) := by
  have hbind : bindIRParams like_static_prefix_ir.params [.vSlice pat] =
      .ok [("pat", .vSlice pat)] := rfl
  exact evalIRProc_returned hbind hb

private theorem evalIRProc_of_body_ub {pat : OdinString} {h : SepHeap} {m : String}
    (hb : evalIRStmt [("pat", .vSlice pat)] h like_static_prefix_ir.body = .ub m) :
    evalIRProc like_static_prefix_ir [.vSlice pat] h = .ub m := by
  have hbind : bindIRParams like_static_prefix_ir.params [.vSlice pat] =
      .ok [("pat", .vSlice pat)] := rfl
  simp only [evalIRProc, hbind, result_bind_ok, hb, result_bind_ub]

private theorem body_of_loop_next {pat : OdinString} {h : SepHeap} {env' : IREnv}
    (hloop : evalIRStmt [("pat", .vSlice pat)] h
      (.rangeLoop "i" (.litI64 0) (.sliceLen (.var "pat")) irBody) =
      .ok (.next env' h))
    (hpat' : envLookup env' "pat" = some (.vSlice pat)) :
    evalIRStmt [("pat", .vSlice pat)] h like_static_prefix_ir.body =
      .ok (.returned (.vTuple (.vSlice pat) (.vBool true)) h) := by
  rw [ir_body_eq]
  simp only [evalIRStmt_seq_next hloop,
    evalIRStmt_retTuple (evalIRExpr_var_some hpat') (evalIRExpr_litBool _ _ _)]

private theorem body_of_loop_returned {pat : OdinString} {h : SepHeap} {v : IRVal}
    (hloop : evalIRStmt [("pat", .vSlice pat)] h
      (.rangeLoop "i" (.litI64 0) (.sliceLen (.var "pat")) irBody) =
      .ok (.returned v h)) :
    evalIRStmt [("pat", .vSlice pat)] h like_static_prefix_ir.body =
      .ok (.returned v h) := by
  rw [ir_body_eq]
  exact evalIRStmt_seq_returned hloop

private theorem evalIRStmt_seq_ub {env : IREnv} {h : SepHeap} {s1 s2 : IRStmt}
    {m : String} (h1 : evalIRStmt env h s1 = .ub m) :
    evalIRStmt env h (.seq s1 s2) = .ub m := by
  simp [evalIRStmt, h1]

private theorem body_of_loop_ub {pat : OdinString} {h : SepHeap} {m : String}
    (hloop : evalIRStmt [("pat", .vSlice pat)] h
      (.rangeLoop "i" (.litI64 0) (.sliceLen (.var "pat")) irBody) = .ub m) :
    evalIRStmt [("pat", .vSlice pat)] h like_static_prefix_ir.body = .ub m := by
  rw [ir_body_eq]
  exact evalIRStmt_seq_ub hloop

theorem like_static_prefix_ir_correspondence :
    ∀ (pat : OdinString) (h : SepHeap),
      evalIRProc like_static_prefix_ir [.vSlice pat] h =
        liftStrBoolResult (like_static_prefix pat) h := by
  intro pat h
  have hpat0 : envLookup [("pat", .vSlice pat)] "pat" = some (.vSlice pat) := by
    simp [envLookup]
  have hvar0 : evalIRExpr [("pat", .vSlice pat)] h (.var "pat") =
      .ok (.vSlice pat) :=
    evalIRExpr_var_some hpat0
  cases hlen : sliceLen pat with
  | ub m =>
    have hhi : evalIRExpr [("pat", .vSlice pat)] h (.sliceLen (.var "pat")) = .ub m :=
      irSliceLen_ub hpat0 hlen
    have hloop : evalIRStmt [("pat", .vSlice pat)] h
        (.rangeLoop "i" (.litI64 0) (.sliceLen (.var "pat")) irBody) = .ub m := by
      simp [evalIRStmt, hhi]
    have hIR : evalIRProc like_static_prefix_ir [.vSlice pat] h = .ub m :=
      evalIRProc_of_body_ub (body_of_loop_ub hloop)
    have hSrc : like_static_prefix pat = .ub m := by
      unfold like_static_prefix
      simp [hlen]
    rw [hIR, hSrc]
    simp [liftStrBoolResult]
  | ok n =>
    have hhi : evalIRExpr [("pat", .vSlice pat)] h (.sliceLen (.var "pat")) =
        .ok (.vI64 n) :=
      evalIRExpr_sliceLen hvar0 hlen
    by_cases hlt : (0 : I64).toInt < n.toInt
    · have hIRLoopEq : evalIRStmt [("pat", .vSlice pat)] h
          (.rangeLoop "i" (.litI64 0) (.sliceLen (.var "pat")) irBody) =
          evalIRRangeLoopNat (fun e hp => evalIRStmt e hp irBody) "i" (0 : I64).toInt
            (n.toInt - (0 : I64).toInt).toNat [("pat", .vSlice pat)] h :=
        evalIRStmt_rangeLoop_lt rfl hhi hlt
      have hSrcLoopEq : rangeLoop (0 : I64) n (false, (#[] : OdinString))
          (srcBody pat) =
          rangeLoopNat (0 : I64).toInt (n.toInt - (0 : I64).toInt).toNat
            (false, (#[] : OdinString)) (srcBody pat) :=
        srcRangeLoop_lt hlt
      have hloopNat := loop_corr pat (n.toInt - (0 : I64).toInt).toNat
        (0 : I64).toInt [("pat", .vSlice pat)] h false (#[] : OdinString) hpat0
      rcases hloopNat with ⟨m, hs, hi⟩ | ⟨env', hs, hi, hp'⟩ | ⟨r, hs, _hr2, hi⟩
      · have hIR : evalIRProc like_static_prefix_ir [.vSlice pat] h = .ub m :=
          evalIRProc_of_body_ub (body_of_loop_ub (hIRLoopEq.trans hi))
        have hSrc : like_static_prefix pat = .ub m :=
          src_of_loop_ub hlen (hSrcLoopEq.trans hs)
        rw [hIR, hSrc]
        simp [liftStrBoolResult]
      · have hIR : evalIRProc like_static_prefix_ir [.vSlice pat] h =
            .ok (.vTuple (.vSlice pat) (.vBool true), h) :=
          evalIRProc_of_body_returned (body_of_loop_next (hIRLoopEq.trans hi) hp')
        have hSrc : like_static_prefix pat = .ok (pat, true) :=
          src_of_loop_done hlen (hSrcLoopEq.trans hs)
        rw [hIR, hSrc]
        simp [liftStrBoolResult]
      · have hIR : evalIRProc like_static_prefix_ir [.vSlice pat] h =
            .ok (.vTuple (.vSlice r.1) (.vBool r.2), h) :=
          evalIRProc_of_body_returned (body_of_loop_returned (hIRLoopEq.trans hi))
        have hSrc : like_static_prefix pat = .ok r :=
          src_of_loop_ret hlen (hSrcLoopEq.trans hs)
        rw [hIR, hSrc]
        simp [liftStrBoolResult]
    · have hloopIR : evalIRStmt [("pat", .vSlice pat)] h
          (.rangeLoop "i" (.litI64 0) (.sliceLen (.var "pat")) irBody) =
          .ok (.next [("pat", .vSlice pat)] h) :=
        evalIRStmt_rangeLoop_not_lt rfl hhi hlt
      have hIR : evalIRProc like_static_prefix_ir [.vSlice pat] h =
          .ok (.vTuple (.vSlice pat) (.vBool true), h) :=
        evalIRProc_of_body_returned (body_of_loop_next hloopIR hpat0)
      have hSrc : like_static_prefix pat = .ok (pat, true) :=
        src_of_loop_done hlen (srcRangeLoop_not_lt hlt)
      rw [hIR, hSrc]
      simp [liftStrBoolResult]

private theorem srcLoop_no_ub (pat : OdinString)
    (hpat : (pat.size : Int) ≤ i64MaxInt) :
    ∀ (rem : Nat) (cur : Nat) (st : OdinBool × OdinString),
      cur + rem ≤ pat.size →
      ∃ out, rangeLoopNat (cur : Int) rem st (srcBody pat) = .ok out := by
  intro rem
  induction rem with
  | zero =>
    intro cur st _
    exact ⟨.done st, rfl⟩
  | succ rem ih =>
    intro cur st hle
    obtain ⟨exact, prefix_⟩ := st
    have hcur : cur < pat.size := by omega
    have hidxInt : (Int64.ofInt (cur : Int)).toInt = (cur : Int) :=
      int64_toInt_ofInt_nat (by omega)
    have hget : sliceGet pat (Int64.ofInt (cur : Int)) = .ok (pat[cur]'hcur) :=
      sliceGet_of_lt hidxInt hcur
    cases hcond : (((pat[cur]'hcur == (37 : U8)) ||
        (pat[cur]'hcur == (95 : U8))) || (pat[cur]'hcur == (92 : U8))) with
    | false =>
      have hbody : srcBody pat (Int64.ofInt (cur : Int)) (exact, prefix_) =
          .ok (.cont (exact, prefix_)) :=
        srcBody_normal hget hcond
      obtain ⟨out, hout⟩ := ih (cur + 1) (exact, prefix_) (by omega)
      refine ⟨out, ?_⟩
      simp only [rangeLoopNat, hbody, result_bind_ok]
      simpa using hout
    | true =>
      cases hsub : sliceSub pat (0 : I64) (Int64.ofInt (cur : Int)) with
      | ub m =>
        exfalso
        have h0int : (0 : I64).toInt = 0 := rfl
        have hsubOk : sliceSub pat (0 : I64) (Int64.ofInt (cur : Int)) =
            .ok (pat.extract (0 : I64).toInt.toNat
              (Int64.ofInt (cur : Int)).toInt.toNat) :=
          sliceSub_of_le (by decide) (by omega) (by omega)
        rw [hsub] at hsubOk
        cases hsubOk
      | ok sub =>
        have hbody : srcBody pat (Int64.ofInt (cur : Int)) (exact, prefix_) =
            .ok (.ret (sub, false)) :=
          srcBody_special_ok hget hcond hsub
        refine ⟨.ret (sub, false), ?_⟩
        simp only [rangeLoopNat, hbody, result_bind_ok]

private theorem src_no_ub {pat : OdinString}
    (hpat : (pat.size : Int) ≤ i64MaxInt) :
    ∃ pfx exact, like_static_prefix pat = .ok (pfx, exact) := by
  have hlen : sliceLen pat = .ok (Int64.ofInt (pat.size : Int)) :=
    sliceLen_of_size_le hpat
  have hnInt : (Int64.ofInt (pat.size : Int)).toInt = (pat.size : Int) :=
    int64_toInt_ofInt_nat hpat
  by_cases hlt : (0 : I64).toInt < (Int64.ofInt (pat.size : Int)).toInt
  · have hremEq : ((Int64.ofInt (pat.size : Int)).toInt - (0 : I64).toInt).toNat =
        pat.size := by
      simp [hnInt]
    obtain ⟨out, hout⟩ := srcLoop_no_ub pat hpat
      ((Int64.ofInt (pat.size : Int)).toInt - (0 : I64).toInt).toNat 0
      (false, (#[] : OdinString)) (by omega)
    have hloopNat : rangeLoopNat (0 : I64).toInt
        ((Int64.ofInt (pat.size : Int)).toInt - (0 : I64).toInt).toNat
        (false, (#[] : OdinString)) (srcBody pat) = .ok out := hout
    have hloop : rangeLoop (0 : I64) (Int64.ofInt (pat.size : Int))
        (false, (#[] : OdinString)) (srcBody pat) = .ok out := by
      rw [srcRangeLoop_lt hlt]
      exact hloopNat
    cases out with
    | ret r =>
      obtain ⟨pfx, exact⟩ := r
      refine ⟨pfx, exact, ?_⟩
      rw [src_unfold hlen]
      simp only [hloop, result_bind_ok]
    | done _s =>
      refine ⟨pat, true, ?_⟩
      rw [src_unfold hlen]
      simp only [hloop, result_bind_ok]
  · have hloop : rangeLoop (0 : I64) (Int64.ofInt (pat.size : Int))
        (false, (#[] : OdinString)) (srcBody pat) =
        .ok (.done (false, (#[] : OdinString))) :=
      srcRangeLoop_not_lt hlt
    refine ⟨pat, true, ?_⟩
    rw [src_unfold hlen]
    simp only [hloop, result_bind_ok]

private theorem src_true_eq {pat pfx : OdinString}
    (hpat : (pat.size : Int) ≤ i64MaxInt)
    (hsrc : like_static_prefix pat = .ok (pfx, true)) : pfx = pat := by
  have hlen : sliceLen pat = .ok (Int64.ofInt (pat.size : Int)) :=
    sliceLen_of_size_le hpat
  by_cases hlt : (0 : I64).toInt < (Int64.ofInt (pat.size : Int)).toInt
  · have hpat0 : envLookup [("pat", .vSlice pat)] "pat" = some (.vSlice pat) := by
      simp [envLookup]
    have hloopNat := loop_corr pat
      ((Int64.ofInt (pat.size : Int)).toInt - (0 : I64).toInt).toNat
      (0 : I64).toInt [("pat", .vSlice pat)] SepHeap.empty false
      (#[] : OdinString) hpat0
    rcases hloopNat with ⟨m, hs, _hi⟩ | ⟨_env', hs, _hi, _hp'⟩ | ⟨r, hs, hr2, _hi⟩
    · exfalso
      have htmp : like_static_prefix pat = .ub m :=
        src_of_loop_ub hlen ((srcRangeLoop_lt hlt).trans hs)
      rw [htmp] at hsrc
      cases hsrc
    · have htmp : like_static_prefix pat = .ok (pat, true) :=
        src_of_loop_done hlen ((srcRangeLoop_lt hlt).trans hs)
      rw [htmp] at hsrc
      have hinj := Result.ok.inj hsrc
      have hfst := congrArg Prod.fst hinj
      exact hfst.symm
    · exfalso
      have htmp : like_static_prefix pat = .ok r :=
        src_of_loop_ret hlen ((srcRangeLoop_lt hlt).trans hs)
      rw [htmp] at hsrc
      have hinj := Result.ok.inj hsrc
      have hsnd := congrArg Prod.snd hinj
      rw [hr2] at hsnd
      cases hsnd
  · have htmp : like_static_prefix pat = .ok (pat, true) :=
      src_of_loop_done hlen (srcRangeLoop_not_lt hlt)
    rw [htmp] at hsrc
    have hinj := Result.ok.inj hsrc
    have hfst := congrArg Prod.fst hinj
    exact hfst.symm

theorem like_static_prefix_ir_no_ub :
    ∀ (pat : OdinString) (h : SepHeap), (pat.size : Int) ≤ i64MaxInt →
      ∃ pfx exact, evalIRProc like_static_prefix_ir [.vSlice pat] h =
        .ok (.vTuple (.vSlice pfx) (.vBool exact), h) := by
  intro pat h hpat
  obtain ⟨pfx, exact, hsrc⟩ := src_no_ub hpat
  refine ⟨pfx, exact, ?_⟩
  rw [like_static_prefix_ir_correspondence pat h]
  simp [liftStrBoolResult, hsrc]

theorem like_static_prefix_ir_exact_eq_pat :
    ∀ (pat pfx : OdinString) (h : SepHeap), (pat.size : Int) ≤ i64MaxInt →
      evalIRProc like_static_prefix_ir [.vSlice pat] h =
        .ok (.vTuple (.vSlice pfx) (.vBool true), h) → pfx = pat := by
  intro pat pfx h hpat heval
  rw [like_static_prefix_ir_correspondence pat h] at heval
  have hsrc : like_static_prefix pat = .ok (pfx, true) := by
    cases hcase : like_static_prefix pat with
    | ub m =>
      simp [liftStrBoolResult, hcase] at heval
    | ok r =>
      have hliftEq : liftStrBoolResult (like_static_prefix pat) h =
          .ok (.vTuple (.vSlice r.1) (.vBool r.2), h) := by
        simp [liftStrBoolResult, hcase]
      rw [hliftEq] at heval
      have hinj := Result.ok.inj heval
      simp only [Prod.mk.injEq, IRVal.vTuple.injEq, IRVal.vSlice.injEq,
        IRVal.vBool.injEq] at hinj
      have hrEq : r = (pfx, true) := Prod.ext hinj.1.1 hinj.1.2
      rw [hrEq]
  exact src_true_eq hpat hsrc

end TinyQueryVerified.Stage8.LikePrefixIRProof
