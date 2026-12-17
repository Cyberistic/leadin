import LeadinTrusted.Semantics
import LeadinTheory.Simp
import TinyQueryVerified.Stage25GraphvizCaptured
import TinyQueryVerified.Stage25GraphvizSpec

namespace TinyQueryVerified.Stage25GraphvizProof

open LeadinTrusted
open LeadinTheory
open TinyQueryVerified.Stage25GraphvizCaptured
open TinyQueryVerified.Stage25GraphvizSpec

/-! ## 1. `op_symbol` total exactness & binary-operator domain partition -/

theorem op_symbol_exact_and_domain (k : uop_Expr_Kind) :
    op_symbol k = .ok (opSymbolSpec k) ∧
    (opSymbolSpec k ≠ #[] ↔ isBinaryExprKind k = true) := by
  cases k <;> refine ⟨rfl, by decide⟩

/-! ## 2. `op_symbol` injectivity across all 18 binary operators + unmapped ops -/

private def binaryOpInv (s : OdinString) : Option uop_Expr_Kind :=
  if s == sEq then some .EQ
  else if s == sNe then some .NE
  else if s == sLt then some .LT
  else if s == sLe then some .LE
  else if s == sGt then some .GT
  else if s == sGe then some .GE
  else if s == sAnd then some .AND
  else if s == sOr then some .OR
  else if s == sLike then some .LIKE
  else if s == sNotLike then some .NOT_LIKE
  else if s == sIlike then some .ILIKE
  else if s == sNotIlike then some .NOT_ILIKE
  else if s == sAdd then some .ADD
  else if s == sSub then some .SUB
  else if s == sMul then some .MUL
  else if s == sDiv then some .DIV
  else if s == sPow then some .POW
  else if s == sConcat then some .CONCAT
  else none

private theorem binaryOpInv_spec (k : uop_Expr_Kind) :
    binaryOpInv (opSymbolSpec k) = if isBinaryExprKind k then some k else none := by
  cases k <;> rfl

theorem op_symbol_injective_and_unmapped :
    (∀ k1 k2 : uop_Expr_Kind,
      isBinaryExprKind k1 = true →
      opSymbolSpec k1 = opSymbolSpec k2 →
      k1 = k2) ∧
    op_symbol .IS_TRUE = .ok #[] ∧
    op_symbol .IS_NOT_TRUE = .ok #[] ∧
    op_symbol .IS_FALSE = .ok #[] ∧
    op_symbol .IS_NOT_FALSE = .ok #[] ∧
    op_symbol .TRY_CAST = .ok #[] ∧
    op_symbol .NEG = .ok #[] := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro k1 k2 hb1 heq
  have h1 := binaryOpInv_spec k1
  have h2 := binaryOpInv_spec k2
  rw [hb1] at h1
  rw [← heq, h1] at h2
  cases hb2 : isBinaryExprKind k2
  · rw [hb2] at h2; cases h2
  · rw [hb2] at h2; exact Option.some.inj h2

/-! ## 3. `node_color` total exactness, valid `#rrggbb` hex format, & dead fallback -/

theorem node_color_exact_and_hex_format (k : uop_UOp_Kind) :
    node_color k = .ok (nodeColorSpec k) ∧
    isValidHexColor (nodeColorSpec k) = true ∧
    nodeColorSpec k ≠ cFallback := by
  cases k <;> refine ⟨rfl, by decide, by decide⟩

/-! ## 4. `node_color` exact equivalence classes across all 21 `uop.UOp_Kind` ops -/

private def colorGroupInv (s : OdinString) : Option Nat :=
  if s == cScan then some 0
  else if s == cConst then some 1
  else if s == cFilter then some 2
  else if s == cProject then some 3
  else if s == cJoin then some 4
  else if s == cSemi then some 5
  else if s == cGroup then some 6
  else if s == cWindow then some 7
  else if s == cSort then some 8
  else if s == cLimit then some 9
  else if s == cDistinct then some 10
  else if s == cSet then some 11
  else if s == cSubquery then some 12
  else if s == cCopy then some 13
  else if s == cDml then some 14
  else none

private theorem colorGroupInv_spec (k : uop_UOp_Kind) :
    colorGroupInv (nodeColorSpec k) = some (colorGroup k) := by
  cases k <;> rfl

private theorem nodeColorSpec_of_colorGroup_eq (k1 k2 : uop_UOp_Kind) :
    colorGroup k1 = colorGroup k2 → nodeColorSpec k1 = nodeColorSpec k2 := by
  intro h
  have htbl : ∀ k : uop_UOp_Kind, nodeColorSpec k =
      match colorGroup k with
      | 0 => cScan | 1 => cConst | 2 => cFilter | 3 => cProject
      | 4 => cJoin | 5 => cSemi | 6 => cGroup | 7 => cWindow
      | 8 => cSort | 9 => cLimit | 10 => cDistinct | 11 => cSet
      | 12 => cSubquery | 13 => cCopy | _ => cDml := by
    intro k; cases k <;> rfl
  rw [htbl k1, htbl k2, h]

theorem node_color_equivalence_classes (k1 k2 : uop_UOp_Kind) :
    nodeColorSpec k1 = nodeColorSpec k2 ↔ colorGroup k1 = colorGroup k2 := by
  constructor
  · intro heq
    have h1 := colorGroupInv_spec k1
    have h2 := colorGroupInv_spec k2
    rw [heq] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  · exact nodeColorSpec_of_colorGroup_eq k1 k2

/-! ## 5. `stage_desc` unconditional exactness -/

private theorem ite_pure_step {p : Prop} [Decidable p] {a b : OdinString} {r : Result OdinString}
    (hr : r = .ok b) :
    (if p then (pure a : Result OdinString) else r) = .ok (if p then a else b) := by
  by_cases h : p <;> simp [h, hr, result_pure_eq]

theorem stage_desc_exact (name : OdinString) :
    stage_desc name = .ok (stageDescSpec name) := by
  unfold stage_desc stageDescSpec stageDescTable
  simp only [stageDescLookup]
  apply ite_pure_step; apply ite_pure_step; apply ite_pure_step; apply ite_pure_step
  apply ite_pure_step; apply ite_pure_step; apply ite_pure_step; apply ite_pure_step
  apply ite_pure_step; apply ite_pure_step; apply ite_pure_step; apply ite_pure_step
  apply ite_pure_step; apply ite_pure_step; apply ite_pure_step; apply ite_pure_step
  apply ite_pure_step; apply ite_pure_step; apply ite_pure_step; apply ite_pure_step
  apply ite_pure_step
  rfl

/-! ## 6. `stage_desc` full injectivity on all 21 stages + case-sensitivity witnesses -/

private def stageDescInv (desc : OdinString) : Option OdinString :=
  if h : 6 ≤ desc.size then
    match desc.size, (desc[0]'(by omega)).toNat, (desc[5]'(by omega)).toNat with
    | 14, 97, 114 => some stStart
    | 46, 108, 32 => some stLowerScalar
    | 49, 108, 99 => some stFactorOr
    | 37, 105, 105 => some stCanonicalize
    | 48, 109, 101 => some stExtractJoins
    | 32, 68, 32 => some stReorderJoins
    | 40, 109, 32 => some stMergeDead
    | 58, 115, 97 => some stDecorrelate
    | 46, 99, 105 => some stCanonicalize2
    | 30, 100, 99 => some stPruneProjections
    | 34, 100, 117 => some stEliminateJoins
    | 38, 104, 99 => some stCse
    | 37, 112, 115 => some stPushFilters
    | 39, 112, 83 => some stPushExtra
    | 48, 102, 32 => some stPrependDims
    | 30, 110, 119 => some stScanColumns
    | 36, 97, 110 => some stPlaced
    | 30, 99, 105 => some stCapability
    | 38, 114, 118 => some stResolved
    | 57, 101, 116 => some stExecuted
    | 46, 99, 45 => some stTransfer
    | _, _, _ => none
  else none

private theorem stageDescLookup_inv (name : OdinString) :
    ∀ tbl : List (OdinString × OdinString),
      tbl.all (fun kv => stageDescInv kv.2 == some kv.1) = true →
      stageDescLookup name tbl ≠ #[] →
      stageDescInv (stageDescLookup name tbl) = some name := by
  intro tbl
  induction tbl with
  | nil => intro _ hne; exact absurd rfl hne
  | cons kv rest ih =>
    intro hall hne
    simp only [List.all_cons, Bool.and_eq_true] at hall
    unfold stageDescLookup at hne ⊢
    by_cases hm : name == kv.1
    · simp only [hm, ↓reduceIte]
      have h1 := eq_of_beq hall.1
      rw [eq_of_beq hm]
      exact h1
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hne ⊢
      exact ih hall.2 hne

private theorem stageDescTable_all_inv :
    stageDescTable.all (fun kv => stageDescInv kv.2 == some kv.1) = true := rfl

private theorem stageDescInv_spec (name : OdinString) :
    stageDescSpec name ≠ #[] → stageDescInv (stageDescSpec name) = some name :=
  stageDescLookup_inv name stageDescTable stageDescTable_all_inv

theorem stage_desc_injective_and_case_sensitivity :
    (∀ s1 s2 : OdinString,
      stageDescSpec s1 ≠ #[] →
      stageDescSpec s1 = stageDescSpec s2 →
      s1 = s2) ∧
    stage_desc stStart = .ok sdStart ∧
    stage_desc stCse = .ok sdCse ∧
    stage_desc wStartUpper = .ok #[] ∧
    stage_desc wStartSpaced = .ok #[] ∧
    stage_desc wCseUpper = .ok #[] ∧
    stage_desc #[] = .ok #[] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s1 s2 hne heq
    have h1 := stageDescInv_spec s1 hne
    have h2 := stageDescInv_spec s2 (heq ▸ hne)
    rw [heq] at h1
    rw [h1] at h2
    exact Option.some.inj h2
  · rw [stage_desc_exact]; rfl
  · rw [stage_desc_exact]; rfl
  · rw [stage_desc_exact]; rfl
  · rw [stage_desc_exact]; rfl
  · rw [stage_desc_exact]; rfl
  · rw [stage_desc_exact]; rfl

end TinyQueryVerified.Stage25GraphvizProof
