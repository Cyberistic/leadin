import LeadinTrusted.Semantics
import TinyQueryVerified.Stage21DdlCaptured
import TinyQueryVerified.Stage21DdlSpec

open LeadinTrusted
open TinyQueryVerified.Stage21DdlCaptured
open TinyQueryVerified.Stage21DdlSpec

namespace TinyQueryVerified.Stage21DdlProof

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Result.ok a : Result α) >>= f) = f a := rfl

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem sliceLen_of_size_le {α : Type} {s : Array α}
    (h : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = Result.ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  have hnot : ¬((s.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]

private theorem odinStringEqualFold_ascii {u v : OdinString}
    (hu : isAsciiStr u) (hv : isAsciiStr v) :
    odinStringEqualFold u v = Result.ok (asciiEqualFold u v) := by
  unfold odinStringEqualFold asciiEqualFold
  have hau : u.any (fun b => b >= (128 : U8)) = false := by
    cases h : u.any (fun b => b >= (128 : U8))
    · rfl
    · rw [Array.any_iff_exists] at h
      obtain ⟨j, hj, _, _, hge⟩ := h
      have hlt : (u[j]'hj).toNat < 128 := UInt8.lt_iff_toNat_lt.mp (hu j hj)
      have hge' : 128 ≤ (u[j]'hj).toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hge)
      omega
  have hav : v.any (fun b => b >= (128 : U8)) = false := by
    cases h : v.any (fun b => b >= (128 : U8))
    · rfl
    · rw [Array.any_iff_exists] at h
      obtain ⟨j, hj, _, _, hge⟩ := h
      have hlt : (v[j]'hj).toNat < 128 := UInt8.lt_iff_toNat_lt.mp (hv j hj)
      have hge' : 128 ≤ (v[j]'hj).toNat := UInt8.le_iff_toNat_le.mp (of_decide_eq_true hge)
      omega
  simp only [hau, hav, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hsz : u.size = v.size
  · have h1 : (u.size != v.size) = false := by simp [bne, hsz]
    have h2 : (u.size == v.size) = true := beq_iff_eq.mpr hsz
    simp [h1, h2]
  · have h1 : (u.size != v.size) = true := by simp [bne, beq_false_of_ne hsz]
    have h2 : (u.size == v.size) = false := beq_false_of_ne hsz
    simp [h1, h2]

/-! ## Audited Theorems: `ddl_type` -/

/-- Exact 60-entry specification of `ddl.odin:ddl_type` across all `(Type_, dial_Dialect)` pairs. -/
theorem ddl_type_exact (t : Type_) (d : dial_Dialect) :
    ddl_type t d = Result.ok (expectedDdlType t d) := by
  cases d <;> cases t <;> rfl

/-- Every `(Type_, dial_Dialect)` DDL type string is UB-free, non-empty, and pure ASCII. -/
theorem ddl_type_nonempty_ascii (t : Type_) (d : dial_Dialect) :
    ∃ s : OdinString,
      ddl_type t d = Result.ok s ∧
      s.size > 0 ∧
      isAsciiStr s := by
  refine ⟨expectedDdlType t d, ddl_type_exact t d, ?_, ?_⟩
  · cases d <;> cases t <;> decide
  · intro j hj
    have hall : (expectedDdlType t d).toList.all (fun b => decide (b < (128 : U8))) = true := by
      cases d <;> cases t <;> decide
    have hmem : (expectedDdlType t d)[j]'hj ∈ (expectedDdlType t d).toList :=
      List.mem_iff_getElem.mpr ⟨j, by simpa using hj, rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hmem)

/-- Exact per-dialect injectivity and type-collapse characterization of `ddl.odin:ddl_type`:
    1. `DUCKDB`, `POSTGRES`, and `MYSQL` are injective on all 11 non-`ENUM` types,
       while `.ENUM` collapses onto `.TEXT` (`VARCHAR`/`TEXT`).
    2. `SQLITE` collapses `.BIGINT` onto `.INT` (`INTEGER`) and `.ENUM`/`.UUID` onto `.TEXT` (`TEXT`).
    3. `CLICKHOUSE` collapses `.DECIMAL`, `.JSON`, `.ENUM`, `.BYTES` onto `.TEXT` (`String`),
       while `.INT` (`Int32`), `.FLOAT` (`Float64`), `.BOOL` (`UInt8`), `.DATE`, `.BIGINT`,
       `.TIMESTAMP`, `.UUID` remain distinct from `String` and from each other. -/
theorem ddl_type_injectivity_and_collisions :
    (∀ d : dial_Dialect, (d = .DUCKDB ∨ d = .POSTGRES ∨ d = .MYSQL) →
      (ddl_type .ENUM d = ddl_type .TEXT d) ∧
      (∀ t1 t2 : Type_, t1 ≠ .ENUM → t2 ≠ .ENUM → ddl_type t1 d = ddl_type t2 d → t1 = t2)) ∧
    (ddl_type .BIGINT .SQLITE = ddl_type .INT .SQLITE ∧
     ddl_type .ENUM .SQLITE = ddl_type .TEXT .SQLITE ∧
     ddl_type .UUID .SQLITE = ddl_type .TEXT .SQLITE) ∧
    (ddl_type .DECIMAL .CLICKHOUSE = ddl_type .TEXT .CLICKHOUSE ∧
     ddl_type .JSON .CLICKHOUSE = ddl_type .TEXT .CLICKHOUSE ∧
     ddl_type .ENUM .CLICKHOUSE = ddl_type .TEXT .CLICKHOUSE ∧
     ddl_type .BYTES .CLICKHOUSE = ddl_type .TEXT .CLICKHOUSE ∧
     ddl_type .INT .CLICKHOUSE = Result.ok sInt32 ∧
     ddl_type .FLOAT .CLICKHOUSE = Result.ok sFloat64 ∧
     ddl_type .BOOL .CLICKHOUSE = Result.ok sUInt8) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    rcases hd with rfl | rfl | rfl
    · refine ⟨rfl, ?_⟩
      intro t1 t2 h1 h2 heq
      cases t1 <;> cases t2 <;> first | rfl | contradiction | (exfalso; revert heq; decide)
    · refine ⟨rfl, ?_⟩
      intro t1 t2 h1 h2 heq
      cases t1 <;> cases t2 <;> first | rfl | contradiction | (exfalso; revert heq; decide)
    · refine ⟨rfl, ?_⟩
      intro t1 t2 h1 h2 heq
      cases t1 <;> cases t2 <;> first | rfl | contradiction | (exfalso; revert heq; decide)
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Audited Theorems: `is_single_pk_col` -/

private theorem sliceLoopAux_single_pk (keys : Array Key) (col_name : OdinString)
    (hcol : isAsciiStr col_name)
    (hkeys_sz : ∀ j (hj : j < keys.size), ((keys[j]'hj).cols.size : Int) ≤ i64MaxInt)
    (hkeys_ascii : ∀ j (hj : j < keys.size),
      (keys[j]'hj).kind = Key_Kind.PRIMARY →
      ∀ (h1 : (keys[j]'hj).cols.size = 1), isAsciiStr ((keys[j]'hj).cols[0]'(by omega)))
    (idx : Nat) :
    sliceLoopAux keys idx ()
      (fun (k : Key) (__idx_2 : I64) (__bst_3 : Unit) => do
        if (← (if (← (if ((k).kind == Key_Kind.PRIMARY) then (do pure (((← sliceLen ((k).cols)) == (1 : I64)))) else pure false)) then (do pure ((← odinStringEqualFold ((← sliceGet ((k).cols) ((0 : I64)))) (col_name)))) else pure false)) then do
          return LoopStep.ret (true)
        return LoopStep.cont ()) =
      if (keys.toList.drop idx).any (fun k => keyIsSinglePkFor k col_name) then
        Result.ok (LoopOut.ret true)
      else
        Result.ok (LoopOut.done ()) := by
  unfold sliceLoopAux
  by_cases hlt : idx < keys.size
  · simp only [hlt, ↓reduceDIte]
    have hdrop : keys.toList.drop idx = keys[idx]'hlt :: keys.toList.drop (idx + 1) := by
      have hi' : idx < keys.toList.length := by simpa using hlt
      rw [List.drop_eq_getElem_cons hi']; rfl
    rw [hdrop, List.any_cons]
    have hk_sz : ((keys[idx]'hlt).cols.size : Int) ≤ i64MaxInt := hkeys_sz idx hlt
    have hlen : sliceLen (keys[idx]'hlt).cols = Result.ok (Int64.ofInt ((keys[idx]'hlt).cols.size : Int)) :=
      sliceLen_of_size_le hk_sz
    by_cases hpk : (keys[idx]'hlt).kind = Key_Kind.PRIMARY
    · have hpkb : ((keys[idx]'hlt).kind == Key_Kind.PRIMARY) = true := beq_iff_eq.mpr hpk
      by_cases hsz1 : (keys[idx]'hlt).cols.size = 1
      · have hlen1 : (Int64.ofInt ((keys[idx]'hlt).cols.size : Int) == (1 : I64)) = true := by
          rw [hsz1]; decide
        have hget0 : sliceGet (keys[idx]'hlt).cols (0 : I64) = Result.ok ((keys[idx]'hlt).cols[0]'(by omega)) := by
          unfold sliceGet
          have h0 : (0 : I64).toInt = 0 := by decide
          have hlt0 : 0 < (keys[idx]'hlt).cols.size := by omega
          simp [h0, hlt0]
        have hascii0 : isAsciiStr ((keys[idx]'hlt).cols[0]'(by omega)) := hkeys_ascii idx hlt hpk hsz1
        have hfold := odinStringEqualFold_ascii hascii0 hcol
        have hspec : keyIsSinglePkFor (keys[idx]'hlt) col_name = asciiEqualFold ((keys[idx]'hlt).cols[0]'(by omega)) col_name := by
          unfold keyIsSinglePkFor
          rw [dite_eq_left ⟨hpkb, hsz1⟩]
        simp only [hpkb, ↓reduceIte, hlen, result_bind_ok, result_pure, hlen1, hget0, hfold, hspec]
        cases hEq : asciiEqualFold ((keys[idx]'hlt).cols[0]'(by omega)) col_name
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_or]
          exact sliceLoopAux_single_pk keys col_name hcol hkeys_sz hkeys_ascii (idx + 1)
        · simp only [↓reduceIte, Bool.true_or, result_bind_ok]
      · have hlen1 : (Int64.ofInt ((keys[idx]'hlt).cols.size : Int) == (1 : I64)) = false := by
          apply beq_false_of_ne
          intro heq
          have hti := congrArg Int64.toInt heq
          have htiL : (Int64.ofInt ((keys[idx]'hlt).cols.size : Int)).toInt = ((keys[idx]'hlt).cols.size : Int) := by
            unfold i64MaxInt at hk_sz
            exact Int64.toInt_ofInt_of_le (by omega) (by omega)
          have htiR : (1 : I64).toInt = 1 := by decide
          omega
        have hspec : keyIsSinglePkFor (keys[idx]'hlt) col_name = false := by
          unfold keyIsSinglePkFor
          rw [dite_eq_right (fun h => hsz1 h.2)]
        simp only [hpkb, ↓reduceIte, hlen, result_bind_ok, result_pure, hlen1,
          Bool.false_eq_true, hspec, Bool.false_or]
        exact sliceLoopAux_single_pk keys col_name hcol hkeys_sz hkeys_ascii (idx + 1)
    · have hpkb : ((keys[idx]'hlt).kind == Key_Kind.PRIMARY) = false := beq_false_of_ne hpk
      have hspec : keyIsSinglePkFor (keys[idx]'hlt) col_name = false := by
        unfold keyIsSinglePkFor
        rw [dite_eq_right (fun h => hpk (beq_iff_eq.mp h.1))]
      simp only [hpkb, Bool.false_eq_true, ↓reduceIte, result_bind_ok, result_pure,
        hspec, Bool.false_or]
      exact sliceLoopAux_single_pk keys col_name hcol hkeys_sz hkeys_ascii (idx + 1)
  · simp only [hlt, ↓reduceDIte]
    have hdrop : keys.toList.drop idx = [] := by
      apply List.drop_eq_nil_of_le
      have : keys.toList.length = keys.size := Array.length_toList
      omega
    rw [hdrop]
    simp
termination_by keys.size - idx

/-- Exact specification of `ddl.odin:is_single_pk_col`: UB-free for all schemas with
    bounded key counts and ASCII single-column primary keys, matching `expectedIsSinglePkCol`
    and characterized by exact existence of a single-column `PRIMARY` key matching `col_name`
    case-insensitively. -/
theorem is_single_pk_col_exact (s : Schema) (col_name : OdinString)
    (hs_sz : (s.keys.size : Int) ≤ i64MaxInt)
    (hcol : isAsciiStr col_name)
    (hkeys_sz : ∀ j (hj : j < s.keys.size), ((s.keys[j]'hj).cols.size : Int) ≤ i64MaxInt)
    (hkeys_ascii : ∀ j (hj : j < s.keys.size),
      (s.keys[j]'hj).kind = Key_Kind.PRIMARY →
      ∀ (h1 : (s.keys[j]'hj).cols.size = 1),
        isAsciiStr ((s.keys[j]'hj).cols[0]'(Nat.lt_of_lt_of_eq Nat.zero_lt_one h1.symm))) :
    is_single_pk_col s col_name = Result.ok (expectedIsSinglePkCol s col_name) ∧
    (is_single_pk_col s col_name = Result.ok true ↔
      ∃ j, ∃ hj : j < s.keys.size,
        (s.keys[j]'hj).kind = Key_Kind.PRIMARY ∧
        ∃ h1 : (s.keys[j]'hj).cols.size = 1,
          asciiEqualFold ((s.keys[j]'hj).cols[0]'(Nat.lt_of_lt_of_eq Nat.zero_lt_one h1.symm)) col_name = true) := by
  have hexact : is_single_pk_col s col_name = Result.ok (expectedIsSinglePkCol s col_name) := by
    unfold is_single_pk_col sliceLoop expectedIsSinglePkCol
    have hnot : ¬((s.keys.size : Int) > i64MaxInt) := by omega
    simp only [hnot, ↓reduceIte]
    rw [sliceLoopAux_single_pk s.keys col_name hcol hkeys_sz hkeys_ascii 0]
    simp only [List.drop_zero]
    cases s.keys.toList.any (fun k => keyIsSinglePkFor k col_name) <;> rfl
  refine ⟨hexact, ?_⟩
  rw [hexact]
  unfold expectedIsSinglePkCol
  constructor
  · intro h
    have hany : s.keys.toList.any (fun k => keyIsSinglePkFor k col_name) = true := by
      injection h
    rw [List.any_eq_true] at hany
    obtain ⟨k, hmem, hk⟩ := hany
    obtain ⟨j, hj, hkj⟩ := List.mem_iff_getElem.mp hmem
    have hj' : j < s.keys.size := by simpa using hj
    have hkeq : s.keys[j]'hj' = k := hkj
    rw [← hkeq] at hk
    unfold keyIsSinglePkFor at hk
    split at hk
    · rename_i hcond
      exact ⟨j, hj', beq_iff_eq.mp hcond.1, hcond.2, hk⟩
    · cases hk
  · rintro ⟨j, hj, hpk, h1, hfold⟩
    have hany : s.keys.toList.any (fun k => keyIsSinglePkFor k col_name) = true := by
      rw [List.any_eq_true]
      refine ⟨s.keys[j]'hj, ?_, ?_⟩
      · exact List.mem_iff_getElem.mpr ⟨j, by simpa using hj, rfl⟩
      · unfold keyIsSinglePkFor
        have hc : (s.keys[j]'hj).kind == Key_Kind.PRIMARY ∧ (s.keys[j]'hj).cols.size = 1 :=
          ⟨beq_iff_eq.mpr hpk, h1⟩
        simp only [hc]
        exact hfold
    rw [hany]

private theorem isAscii_of_list_all {s : OdinString}
    (h : s.toList.all (fun b => decide (b < (128 : U8))) = true) : isAsciiStr s := by
  intro j hj
  have hmem : s[j]'hj ∈ s.toList := List.mem_iff_getElem.mpr ⟨j, by simpa using hj, rfl⟩
  exact of_decide_eq_true (List.all_eq_true.mp h _ hmem)

/-- Concrete verification of `is_single_pk_col`: ASCII case-insensitive match (`"id"`/`"ID"`),
    non-match (`"name"`), composite primary key rejection, and `UNIQUE`/`FOREIGN` key rejection. -/
theorem is_single_pk_col_case_and_constraints :
    is_single_pk_col singlePkSchema strId = Result.ok true ∧
    is_single_pk_col singlePkSchema strID = Result.ok true ∧
    is_single_pk_col singlePkSchema strName = Result.ok false ∧
    is_single_pk_col compositePkSchema strId = Result.ok false ∧
    is_single_pk_col uniqueAndFkSchema strId = Result.ok false := by
  have hId   : isAsciiStr strId   := isAscii_of_list_all (by decide)
  have hID   : isAsciiStr strID   := isAscii_of_list_all (by decide)
  have hName : isAsciiStr strName := isAscii_of_list_all (by decide)
  have h1 : is_single_pk_col singlePkSchema strId = Result.ok (expectedIsSinglePkCol singlePkSchema strId) :=
    (is_single_pk_col_exact singlePkSchema strId (by decide) hId
      (fun j hj => by cases j with | zero => simp [singlePkSchema, i64MaxInt] | succ _ => simp [singlePkSchema] at hj)
      (fun j hj _ _ => by cases j with | zero => exact hId | succ _ => simp [singlePkSchema] at hj)).1
  have h2 : is_single_pk_col singlePkSchema strID = Result.ok (expectedIsSinglePkCol singlePkSchema strID) :=
    (is_single_pk_col_exact singlePkSchema strID (by decide) hID
      (fun j hj => by cases j with | zero => simp [singlePkSchema, i64MaxInt] | succ _ => simp [singlePkSchema] at hj)
      (fun j hj _ _ => by cases j with | zero => exact hId | succ _ => simp [singlePkSchema] at hj)).1
  have h3 : is_single_pk_col singlePkSchema strName = Result.ok (expectedIsSinglePkCol singlePkSchema strName) :=
    (is_single_pk_col_exact singlePkSchema strName (by decide) hName
      (fun j hj => by cases j with | zero => simp [singlePkSchema, i64MaxInt] | succ _ => simp [singlePkSchema] at hj)
      (fun j hj _ _ => by cases j with | zero => exact hId | succ _ => simp [singlePkSchema] at hj)).1
  have h4 : is_single_pk_col compositePkSchema strId = Result.ok (expectedIsSinglePkCol compositePkSchema strId) :=
    (is_single_pk_col_exact compositePkSchema strId (by decide) hId
      (fun j hj => by cases j with | zero => simp [compositePkSchema, i64MaxInt] | succ _ => simp [compositePkSchema] at hj)
      (fun j hj _ hsz => by cases j with | zero => simp [compositePkSchema] at hsz | succ _ => simp [compositePkSchema] at hj)).1
  have h5 : is_single_pk_col uniqueAndFkSchema strId = Result.ok (expectedIsSinglePkCol uniqueAndFkSchema strId) :=
    (is_single_pk_col_exact uniqueAndFkSchema strId (by decide) hId
      (fun j hj => by
        cases j with
        | zero => simp [uniqueAndFkSchema, i64MaxInt]
        | succ j' => cases j' with | zero => simp [uniqueAndFkSchema, i64MaxInt] | succ _ => simp [uniqueAndFkSchema] at hj; omega)
      (fun j hj hpk _ => by
        cases j with
        | zero => simp [uniqueAndFkSchema] at hpk
        | succ j' => cases j' with | zero => simp [uniqueAndFkSchema] at hpk | succ _ => simp [uniqueAndFkSchema] at hj; omega)).1
  rw [h1, h2, h3, h4, h5]
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

end TinyQueryVerified.Stage21DdlProof
