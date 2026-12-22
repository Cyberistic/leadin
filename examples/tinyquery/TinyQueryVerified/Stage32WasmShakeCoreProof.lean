import LeadinTrusted.Semantics
import TinyQueryVerified.Stage32WasmShakeCoreCaptured
import TinyQueryVerified.Stage32WasmShakeCoreSpec
import TinyQueryVerified.Stage32WasmShakeLebCaptured
import TinyQueryVerified.Stage32WasmShakeLebSpec
import TinyQueryVerified.Stage32WasmShakeLebProof

open LeadinTrusted
open TinyQueryVerified.Stage32WasmShakeCoreCaptured
open TinyQueryVerified.Stage32WasmShakeCoreSpec

namespace TinyQueryVerified.Stage32WasmShakeCoreProof

private abbrev LebErr := TinyQueryVerified.Stage32WasmShakeLebCaptured.Error
private abbrev LebReader := TinyQueryVerified.Stage32WasmShakeLebCaptured.Reader

private def mapErr : LebErr → Error
  | .None => .None
  | .Unexpected_EOF => .Unexpected_EOF
  | .Invalid_Magic => .Invalid_Magic
  | .Unsupported_Version => .Unsupported_Version
  | .LEB_Overflow => .LEB_Overflow
  | .Invalid_Section_Order => .Invalid_Section_Order
  | .Duplicate_Section => .Duplicate_Section
  | .Section_Size_Mismatch => .Section_Size_Mismatch
  | .Func_Code_Count_Mismatch => .Func_Code_Count_Mismatch
  | .DataCount_Mismatch => .DataCount_Mismatch
  | .Unsupported_Opcode => .Unsupported_Opcode
  | .Unsupported_Section => .Unsupported_Section
  | .Invalid_Elem_Flags => .Invalid_Elem_Flags
  | .Invalid_Data_Flags => .Invalid_Data_Flags
  | .Invalid_Export_Kind => .Invalid_Export_Kind
  | .Invalid_Import_Kind => .Invalid_Import_Kind
  | .Invalid_Limits => .Invalid_Limits
  | .Invalid_Type => .Invalid_Type
  | .Unexpected_End => .Unexpected_End
  | .Unknown_Export => .Unknown_Export
  | .Invalid_Profile => .Invalid_Profile
  | .Invalid_Snapshot => .Invalid_Snapshot

private def toLebReader (r : Reader) : LebReader :=
  { data := r.data, pos := r.pos }

private def ofLebReader (r : LebReader) : Reader :=
  { data := r.data, pos := r.pos }

private def mapOptReader (ro : Option LebReader) : Option Reader :=
  ro.map ofLebReader

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    ((Result.ok a : Result α) >>= f) = f a := rfl

private theorem result_pure {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

private theorem derefMut_some {α : Type} (a : α) :
    derefMut (some a) = Result.ok a := rfl

private theorem i64_ofInt_toInt_of_range {x : Int}
    (hlo : -(2 ^ 63 : Int) ≤ x) (hhi : x < 2 ^ 63) :
    (Int64.ofInt x).toInt = x :=
  Int64.toInt_ofInt_of_le hlo hhi

private theorem i64_ofNat_toInt_of_lt {n : Nat} (hn : n < 2 ^ 63) :
    (Int64.ofNat n).toInt = (n : Int) := by
  have h : Int64.ofNat n = Int64.ofInt (n : Int) := rfl
  rw [h]; exact i64_ofInt_toInt_of_range (by omega) (by omega)

private theorem i64_add_toInt_of_range {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt + b.toInt)
    (hhi : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem i64_sub_toInt_of_range {a b : I64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt - b.toInt)
    (hhi : a.toInt - b.toInt < 2 ^ 63) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem u32ToI64_toInt (x : U32) : (u32ToI64 x).toInt = (x.toNat : Int) := by
  unfold u32ToI64
  have hlt : x.toNat < 2 ^ 32 := UInt32.toNat_lt x
  exact i64_ofNat_toInt_of_lt (by omega)

private theorem u32ToU64_toNat (x : U32) : (u32ToU64 x).toNat = x.toNat := by
  unfold u32ToU64
  exact UInt32.toNat_toUInt64 x

private theorem u64ToI64_toInt_of_lt {x : U64} (hlt : x.toNat < 2 ^ 63) :
    (u64ToI64 x).toInt = (x.toNat : Int) := by
  unfold u64ToI64
  change x.toBitVec.toInt = (x.toNat : Int)
  rw [BitVec.toInt_eq_toNat_of_lt (show 2 * x.toBitVec.toNat < 2 ^ 64 by
    have : x.toBitVec.toNat = x.toNat := rfl; omega)]
  rfl

private theorem i64ToU32_toNat_of_range {x : I64} (h0 : 0 ≤ x.toInt) (hlt : x.toInt < 2 ^ 32) :
    (i64ToU32 x).toNat = x.toInt.toNat := by
  unfold i64ToU32
  have hbv : x.toBitVec.toNat = x.toInt.toNat := by
    have hti : x.toInt = x.toBitVec.toInt := rfl
    have hcond := BitVec.toInt_eq_toNat_cond x.toBitVec
    rw [hti]; split at hcond <;> omega
  have htoU64 : x.toUInt64.toNat = x.toInt.toNat := by
    change x.toBitVec.toNat = x.toInt.toNat; exact hbv
  rw [UInt64.toNat_toUInt32, htoU64, Nat.mod_eq_of_lt (by omega)]

private theorem sliceLen_eq {α : Type} {s : Array α}
    (hsize : (s.size : Int) ≤ i64MaxInt) :
    sliceLen s = Result.ok (Int64.ofInt (s.size : Int)) := by
  unfold sliceLen
  simp only [show ¬ ((s.size : Int) > i64MaxInt) by omega, ↓reduceIte]

private theorem sliceGet_eq {α : Type} {s : Array α} {idx : I64}
    (h0 : 0 ≤ idx.toInt) (h : idx.toInt.toNat < s.size) :
    sliceGet s idx = Result.ok (s[idx.toInt.toNat]'h) := by
  unfold sliceGet
  simp only [show ¬ (idx.toInt < 0) by omega, ↓reduceDIte, h]

private theorem sliceSub_eq {α : Type} {s : Array α} {lo hi : I64}
    (hlo : 0 ≤ lo.toInt) (hleh : lo.toInt ≤ hi.toInt)
    (hhi : hi.toInt.toNat ≤ s.size) :
    sliceSub s lo hi = Result.ok (s.extract lo.toInt.toNat hi.toInt.toNat) := by
  unfold sliceSub
  simp only [show ¬ (lo.toInt < 0) by omega, show ¬ (lo.toInt > hi.toInt) by omega,
    show ¬ (hi.toInt.toNat > s.size) by omega, ↓reduceIte]

private theorem u32Shr_ok {a b : U32} (h : b.toNat < 32) :
    u32Shr a b = Result.ok (a >>> b) := by
  unfold u32Shr; simp only [show ¬ (b.toNat ≥ 32) by omega, ↓reduceIte]

private theorem u32Shl_ok {a b : U32} (h : b.toNat < 32) :
    u32Shl a b = Result.ok (a <<< b) := by
  unfold u32Shl; simp only [show ¬ (b.toNat ≥ 32) by omega, ↓reduceIte]

private theorem u32Div_ok {a b : U32} (hb : b ≠ (0 : U32)) :
    u32Div a b = Result.ok (a / b) := by
  unfold u32Div; simp only [beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte]

private theorem u64Div_ok {a b : U64} (hb : b ≠ (0 : U64)) :
    u64Div a b = Result.ok (a / b) := by
  unfold u64Div; simp only [beq_false_of_ne hb, Bool.false_eq_true, ↓reduceIte]

private theorem i64Div_ok_64 {a : I64} :
    i64Div a (64 : I64) = Result.ok (Int64.ofInt (a.toInt.tdiv (64 : I64).toInt)) := by
  unfold i64Div
  have h1 : ((64 : I64) == (0 : I64)) = false := by decide
  have h2 : ((64 : I64).toInt == -1) = false := by decide
  simp [h1, h2]

private theorem u32_shr7_toNat (v : U32) : (v >>> (7 : U32)).toNat = v.toNat / 128 := by
  rw [UInt32.toNat_shiftRight]
  have h7 : (7 : U32).toNat % 32 = 7 := by decide
  rw [h7, Nat.shiftRight_eq_div_pow]

private theorem array_getElem_middle {α : Type} (pre mid suf : Array α)
    (k : Nat) (hk : k < mid.size) :
    (pre ++ mid ++ suf)[pre.size + k]'(by simp; omega) = mid[k]'hk := by
  have h1 : pre.size + k < (pre ++ mid).size := by simp; omega
  rw [Array.getElem_append_left h1, Array.getElem_append_right (by omega)]
  simp

private theorem array_extract_middle {α : Type} (pre mid suf : Array α) :
    (pre ++ mid ++ suf).extract pre.size (pre.size + mid.size) = mid := by
  apply Array.ext
  · simp
  · intro i hi1 hi2
    rw [Array.getElem_extract]
    exact array_getElem_middle pre mid suf i hi2

private theorem fixedGetI64_ok {n : Nat} {v : Vector I32 n} {idx : I64}
    (h0 : 0 ≤ idx.toInt) (hlt : idx.toInt.toNat < n) :
    fixedGetI64 v idx = Result.ok (v[idx.toInt.toNat]'hlt) := by
  unfold fixedGetI64
  simp only [show ¬ (idx.toInt < 0) by omega, ↓reduceIte, ↓reduceDIte, hlt]

private theorem fixedSetI64_ok {n : Nat} {v : Vector I32 n} {idx : I64} (val : I32)
    (h0 : 0 ≤ idx.toInt) (hlt : idx.toInt.toNat < n) :
    fixedSetI64 v idx val = Result.ok (v.set idx.toInt.toNat val hlt) := by
  unfold fixedSetI64
  simp only [show ¬ (idx.toInt < 0) by omega, ↓reduceIte, ↓reduceDIte, hlt]

/-! ### Structural transport from `Stage32WasmShakeLebCaptured` to `Stage32WasmShakeCoreCaptured` -/

private theorem mapErr_ne_none (e : LebErr) :
    (mapErr e != Error.None) = (e != TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.None) := by
  cases e <;> rfl

private theorem core_read_byte_eq (ro : Option LebReader) :
    read_byte (mapOptReader ro) =
      (match TinyQueryVerified.Stage32WasmShakeLebCaptured.read_byte ro with
       | .ok ((b, e), r') => .ok ((b, mapErr e), mapOptReader r')
       | .ub m => .ub m) := by
  cases ro with
  | none => rfl
  | some r =>
    unfold read_byte TinyQueryVerified.Stage32WasmShakeLebCaptured.read_byte mapOptReader ofLebReader
    simp only [Option.map_some, derefMut_some, result_bind_ok]
    by_cases hneg : r.pos < (0 : I64)
    · simp [hneg, mapErr, result_pure, result_bind_ok]
    · simp only [hneg, ↓reduceIte]
      cases hlen : sliceLen r.data with
      | ub m => rfl
      | ok l =>
        simp only [result_bind_ok, result_pure]
        by_cases hge : r.pos ≥ l
        · simp [hge, mapErr, result_pure]
        · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
          cases hget : sliceGet r.data r.pos with
          | ub m => rfl
          | ok b => simp [mapErr, result_bind_ok, result_pure]

private theorem core_write_uleb32_eq (fuel : Nat) (buf : Option (OdinSlice U8)) (v : U32) :
    write_uleb32 fuel buf v = TinyQueryVerified.Stage32WasmShakeLebCaptured.write_uleb32 fuel buf v := rfl

private theorem core_write_uleb64_eq (fuel : Nat) (buf : Option (OdinSlice U8)) (v : U64) :
    write_uleb64 fuel buf v = TinyQueryVerified.Stage32WasmShakeLebCaptured.write_uleb64 fuel buf v := rfl

private theorem core_encodeUleb32Aux_eq : ∀ k v,
    encodeUleb32Aux k v = TinyQueryVerified.Stage32WasmShakeLebSpec.encodeUleb32Aux k v
  | 0, _ => rfl
  | k + 1, v => by
    unfold encodeUleb32Aux TinyQueryVerified.Stage32WasmShakeLebSpec.encodeUleb32Aux
    dsimp only
    rw [core_encodeUleb32Aux_eq]

private theorem core_encodeUleb32_eq (v : U32) :
    encodeUleb32 v = TinyQueryVerified.Stage32WasmShakeLebSpec.encodeUleb32 v := by
  unfold encodeUleb32 TinyQueryVerified.Stage32WasmShakeLebSpec.encodeUleb32
  rw [core_encodeUleb32Aux_eq]

private theorem core_encodeUleb64Aux_eq : ∀ k v,
    encodeUleb64Aux k v = TinyQueryVerified.Stage32WasmShakeLebSpec.encodeUleb64Aux k v
  | 0, _ => rfl
  | k + 1, v => by
    unfold encodeUleb64Aux TinyQueryVerified.Stage32WasmShakeLebSpec.encodeUleb64Aux
    dsimp only
    rw [core_encodeUleb64Aux_eq]

private theorem core_encodeUleb64_eq (v : U64) :
    encodeUleb64 v = TinyQueryVerified.Stage32WasmShakeLebSpec.encodeUleb64 v := by
  unfold encodeUleb64 TinyQueryVerified.Stage32WasmShakeLebSpec.encodeUleb64
  rw [core_encodeUleb64Aux_eq]

private theorem core_encodeSleb64Aux_eq : ∀ k v,
    encodeSleb64Aux k v = TinyQueryVerified.Stage32WasmShakeLebSpec.encodeSleb64Aux k v
  | 0, _ => rfl
  | k + 1, v => by
    unfold encodeSleb64Aux TinyQueryVerified.Stage32WasmShakeLebSpec.encodeSleb64Aux
    dsimp only
    rw [core_encodeSleb64Aux_eq]

private theorem core_encodeSleb32_eq (v : I32) :
    encodeSleb32 v = TinyQueryVerified.Stage32WasmShakeLebSpec.encodeSleb32 v := by
  unfold encodeSleb32 TinyQueryVerified.Stage32WasmShakeLebSpec.encodeSleb32
    TinyQueryVerified.Stage32WasmShakeLebSpec.encodeSleb64
  rw [core_encodeSleb64Aux_eq]

private theorem core_encodeSleb33_eq (v : I64) :
    encodeSleb33 v = TinyQueryVerified.Stage32WasmShakeLebSpec.encodeSleb33 v := by
  unfold encodeSleb33 TinyQueryVerified.Stage32WasmShakeLebSpec.encodeSleb33
    TinyQueryVerified.Stage32WasmShakeLebSpec.encodeSleb64
  rw [core_encodeSleb64Aux_eq]

private theorem core_rangeLoopNat_transport {α β γ γ' : Type}
    (f : α → β) (g : γ → γ')
    (body1 : I64 → α → Result (LoopStep α γ))
    (body2 : I64 → β → Result (LoopStep β γ'))
    (hstep : ∀ idx s,
      body2 idx (f s) =
        match body1 idx s with
        | .ok (.cont s') => .ok (.cont (f s'))
        | .ok (.brk s') => .ok (.brk (f s'))
        | .ok (.ret r) => .ok (.ret (g r))
        | .ub m => .ub m) :
    ∀ (rem : Nat) (cur : Int) (s : α),
      rangeLoopNat cur rem (f s) body2 =
        match rangeLoopNat cur rem s body1 with
        | .ok (.done s') => .ok (.done (f s'))
        | .ok (.ret r) => .ok (.ret (g r))
        | .ub m => .ub m
  | 0, _, _ => rfl
  | rem + 1, cur, s => by
    unfold rangeLoopNat
    rw [hstep (Int64.ofInt cur) s]
    cases body1 (Int64.ofInt cur) s with
    | ub m => rfl
    | ok st =>
      cases st with
      | cont s' => exact core_rangeLoopNat_transport f g body1 body2 hstep rem (cur + 1) s'
      | brk s' => rfl
      | ret r => rfl

private theorem core_read_uleb32_eq (ro : Option LebReader) :
    read_uleb32 (mapOptReader ro) =
      (match TinyQueryVerified.Stage32WasmShakeLebCaptured.read_uleb32 ro with
       | .ok ((v, e), r') => .ok ((v, mapErr e), mapOptReader r')
       | .ub m => .ub m) := by
  unfold read_uleb32 TinyQueryVerified.Stage32WasmShakeLebCaptured.read_uleb32 rangeLoop
  have htr := core_rangeLoopNat_transport
    (f := fun (s : Option LebReader × U32 × U32) => (mapOptReader s.1, s.2.1, s.2.2))
    (g := fun (p : (U32 × LebErr) × Option LebReader) => ((p.1.1, mapErr p.1.2), mapOptReader p.2))
    (body1 := fun (i : I64) (__bst : Option LebReader × U32 × U32) => do
      let (r, result, shift) := __bst
      let __mcall ← TinyQueryVerified.Stage32WasmShakeLebCaptured.read_byte r
      let r := __mcall.2; let b := __mcall.1.1; let err := __mcall.1.2
      if err != TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.None then return LoopStep.ret (((0 : U32), err), r)
      if (i == (4 : I64)) && ((b &&& (240 : U8)) != (0 : U8)) then return LoopStep.ret (((0 : U32), TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.LEB_Overflow), r)
      let __asgn ← u32Shl (u8ToU32 (b &&& (127 : U8))) shift
      let result := result ||| __asgn
      if (b &&& (128 : U8)) == (0 : U8) then return LoopStep.ret ((result, TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.None), r)
      return LoopStep.cont (r, result, shift + (7 : U32)))
    (body2 := fun (i : I64) (__bst : Option Reader × U32 × U32) => do
      let (r, result, shift) := __bst
      let __mcall ← read_byte r
      let r := __mcall.2; let b := __mcall.1.1; let err := __mcall.1.2
      if err != Error.None then return LoopStep.ret (((0 : U32), err), r)
      if (i == (4 : I64)) && ((b &&& (240 : U8)) != (0 : U8)) then return LoopStep.ret (((0 : U32), Error.LEB_Overflow), r)
      let __asgn ← u32Shl (u8ToU32 (b &&& (127 : U8))) shift
      let result := result ||| __asgn
      if (b &&& (128 : U8)) == (0 : U8) then return LoopStep.ret ((result, Error.None), r)
      return LoopStep.cont (r, result, shift + (7 : U32)))
    (fun idx ⟨r, res, sh⟩ => by
      dsimp only
      rw [core_read_byte_eq r]
      cases TinyQueryVerified.Stage32WasmShakeLebCaptured.read_byte r with
      | ub m => rfl
      | ok p =>
        obtain ⟨⟨b, e⟩, r'⟩ := p
        simp only [result_bind_ok, mapErr_ne_none]
        by_cases he : (e != TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.None) = true
        · simp [he, result_pure]
        · simp only [he, Bool.false_eq_true, ↓reduceIte]
          by_cases hov : ((idx == (4 : I64)) && ((b &&& (240 : U8)) != (0 : U8))) = true
          · simp [hov, mapErr, result_pure]
          · simp only [hov, Bool.false_eq_true, ↓reduceIte]
            cases u32Shl (u8ToU32 (b &&& (127 : U8))) sh with
            | ub m => rfl
            | ok shv =>
              simp only [result_bind_ok]
              by_cases ht : ((b &&& (128 : U8)) == (0 : U8)) = true
              · simp [ht, mapErr, result_pure]
              · simp [ht, result_pure])
    ((5 : I64).toInt - (0 : I64).toInt).toNat (0 : I64).toInt (ro, (0 : U32), (0 : U32))
  simp only [show (0 : I64).toInt < (5 : I64).toInt by decide, ↓reduceIte]
  rw [htr]
  cases rangeLoopNat _ _ _ _ with
  | ub m => rfl
  | ok lo =>
    cases lo with
    | ret p => rfl
    | done s => simp [mapErr, result_bind_ok, result_pure]

private theorem core_read_uleb64_eq (ro : Option LebReader) :
    read_uleb64 (mapOptReader ro) =
      (match TinyQueryVerified.Stage32WasmShakeLebCaptured.read_uleb64 ro with
       | .ok ((v, e), r') => .ok ((v, mapErr e), mapOptReader r')
       | .ub m => .ub m) := by
  unfold read_uleb64 TinyQueryVerified.Stage32WasmShakeLebCaptured.read_uleb64 rangeLoop
  have htr := core_rangeLoopNat_transport
    (f := fun (s : Option LebReader × U64 × U64) => (mapOptReader s.1, s.2.1, s.2.2))
    (g := fun (p : (U64 × LebErr) × Option LebReader) => ((p.1.1, mapErr p.1.2), mapOptReader p.2))
    (body1 := fun (i : I64) (__bst : Option LebReader × U64 × U64) => do
      let (r, result, shift) := __bst
      let __mcall ← TinyQueryVerified.Stage32WasmShakeLebCaptured.read_byte r
      let r := __mcall.2; let b := __mcall.1.1; let err := __mcall.1.2
      if err != TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.None then return LoopStep.ret (((0 : U64), err), r)
      if (i == (9 : I64)) && ((b &&& (254 : U8)) != (0 : U8)) then return LoopStep.ret (((0 : U64), TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.LEB_Overflow), r)
      let __asgn ← u64Shl (u8ToU64 (b &&& (127 : U8))) shift
      let result := result ||| __asgn
      if (b &&& (128 : U8)) == (0 : U8) then return LoopStep.ret ((result, TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.None), r)
      return LoopStep.cont (r, result, shift + (7 : U64)))
    (body2 := fun (i : I64) (__bst : Option Reader × U64 × U64) => do
      let (r, result, shift) := __bst
      let __mcall ← read_byte r
      let r := __mcall.2; let b := __mcall.1.1; let err := __mcall.1.2
      if err != Error.None then return LoopStep.ret (((0 : U64), err), r)
      if (i == (9 : I64)) && ((b &&& (254 : U8)) != (0 : U8)) then return LoopStep.ret (((0 : U64), Error.LEB_Overflow), r)
      let __asgn ← u64Shl (u8ToU64 (b &&& (127 : U8))) shift
      let result := result ||| __asgn
      if (b &&& (128 : U8)) == (0 : U8) then return LoopStep.ret ((result, Error.None), r)
      return LoopStep.cont (r, result, shift + (7 : U64)))
    (fun idx ⟨r, res, sh⟩ => by
      dsimp only
      rw [core_read_byte_eq r]
      cases TinyQueryVerified.Stage32WasmShakeLebCaptured.read_byte r with
      | ub m => rfl
      | ok p =>
        obtain ⟨⟨b, e⟩, r'⟩ := p
        simp only [result_bind_ok, mapErr_ne_none]
        by_cases he : (e != TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.None) = true
        · simp [he, result_pure]
        · simp only [he, Bool.false_eq_true, ↓reduceIte]
          by_cases hov : ((idx == (9 : I64)) && ((b &&& (254 : U8)) != (0 : U8))) = true
          · simp [hov, mapErr, result_pure]
          · simp only [hov, Bool.false_eq_true, ↓reduceIte]
            cases u64Shl (u8ToU64 (b &&& (127 : U8))) sh with
            | ub m => rfl
            | ok shv =>
              simp only [result_bind_ok]
              by_cases ht : ((b &&& (128 : U8)) == (0 : U8)) = true
              · simp [ht, mapErr, result_pure]
              · simp [ht, result_pure])
    ((10 : I64).toInt - (0 : I64).toInt).toNat (0 : I64).toInt (ro, (0 : U64), (0 : U64))
  simp only [show (0 : I64).toInt < (10 : I64).toInt by decide, ↓reduceIte]
  rw [htr]
  cases rangeLoopNat _ _ _ _ with
  | ub m => rfl
  | ok lo =>
    cases lo with
    | ret p => rfl
    | done s => simp [mapErr, result_bind_ok, result_pure]

private theorem core_read_sleb32_eq (ro : Option LebReader) :
    read_sleb32 (mapOptReader ro) =
      (match TinyQueryVerified.Stage32WasmShakeLebCaptured.read_sleb32 ro with
       | .ok ((v, e), r') => .ok ((v, mapErr e), mapOptReader r')
       | .ub m => .ub m) := by
  unfold read_sleb32 TinyQueryVerified.Stage32WasmShakeLebCaptured.read_sleb32 rangeLoop
  have htr := core_rangeLoopNat_transport
    (f := fun (s : Option LebReader × I64 × U32) => (mapOptReader s.1, s.2.1, s.2.2))
    (g := fun (p : (I32 × LebErr) × Option LebReader) => ((p.1.1, mapErr p.1.2), mapOptReader p.2))
    (body1 := fun (i : I64) (__bst : Option LebReader × I64 × U32) => do
      let (r, result, shift) := __bst
      let mut r := r; let mut result := result; let mut shift := shift
      let __mcall ← TinyQueryVerified.Stage32WasmShakeLebCaptured.read_byte r
      r := __mcall.2; let b := __mcall.1.1; let err := __mcall.1.2
      if err != TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.None then return LoopStep.ret (((0 : I32), err), r)
      let __asgn ← i64Shl (u8ToI64 (b &&& (127 : U8))) (u32ToI64 shift)
      result := result ||| __asgn
      shift := shift + (7 : U32)
      if (b &&& (128 : U8)) == (0 : U8) then
        if i == (4 : I64) then
          let sign_bits := b &&& (120 : U8)
          if (sign_bits != (0 : U8)) && (sign_bits != (120 : U8)) then
            return LoopStep.ret (((0 : I32), TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.LEB_Overflow), r)
        if (shift < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8)) then
          let __asgn2 ← i64Shl (~~~(0 : I64)) (u32ToI64 shift)
          result := result ||| __asgn2
        return LoopStep.ret ((i64ToI32 result, TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.None), r)
      return LoopStep.cont (r, result, shift))
    (body2 := fun (i : I64) (__bst : Option Reader × I64 × U32) => do
      let (r, result, shift) := __bst
      let mut r := r; let mut result := result; let mut shift := shift
      let __mcall ← read_byte r
      r := __mcall.2; let b := __mcall.1.1; let err := __mcall.1.2
      if err != Error.None then return LoopStep.ret (((0 : I32), err), r)
      let __asgn ← i64Shl (u8ToI64 (b &&& (127 : U8))) (u32ToI64 shift)
      result := result ||| __asgn
      shift := shift + (7 : U32)
      if (b &&& (128 : U8)) == (0 : U8) then
        if i == (4 : I64) then
          let sign_bits := b &&& (120 : U8)
          if (sign_bits != (0 : U8)) && (sign_bits != (120 : U8)) then
            return LoopStep.ret (((0 : I32), Error.LEB_Overflow), r)
        if (shift < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8)) then
          let __asgn2 ← i64Shl (~~~(0 : I64)) (u32ToI64 shift)
          result := result ||| __asgn2
        return LoopStep.ret ((i64ToI32 result, Error.None), r)
      return LoopStep.cont (r, result, shift))
    (fun idx ⟨r, res, sh⟩ => by
      dsimp only
      rw [core_read_byte_eq r]
      cases TinyQueryVerified.Stage32WasmShakeLebCaptured.read_byte r with
      | ub m => rfl
      | ok p =>
        obtain ⟨⟨b, e⟩, r'⟩ := p
        simp only [result_bind_ok, mapErr_ne_none]
        by_cases he : (e != TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.None) = true
        · simp [he, result_pure]
        · simp only [he, Bool.false_eq_true, ↓reduceIte]
          cases i64Shl (u8ToI64 (b &&& (127 : U8))) (u32ToI64 sh) with
          | ub m => rfl
          | ok shv =>
            simp only [result_bind_ok]
            by_cases ht : ((b &&& (128 : U8)) == (0 : U8)) = true
            · simp only [ht, ↓reduceIte]
              by_cases h4 : (idx == (4 : I64)) = true
              · simp only [h4, ↓reduceIte]
                by_cases hsb : (((b &&& (120 : U8)) != (0 : U8)) && ((b &&& (120 : U8)) != (120 : U8))) = true
                · simp [hsb, mapErr, result_pure]
                · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
                  by_cases hse : (decide (sh + (7 : U32) < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8))) = true
                  · simp only [hse, ↓reduceIte]
                    cases i64Shl (~~~(0 : I64)) (u32ToI64 (sh + (7 : U32))) with
                    | ub m => rfl
                    | ok _ => simp [mapErr, result_bind_ok, result_pure]
                  · simp [hse, mapErr, result_pure]
              · simp only [h4, Bool.false_eq_true, ↓reduceIte]
                by_cases hse : (decide (sh + (7 : U32) < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8))) = true
                · simp only [hse, ↓reduceIte]
                  cases i64Shl (~~~(0 : I64)) (u32ToI64 (sh + (7 : U32))) with
                  | ub m => rfl
                  | ok _ => simp [mapErr, result_bind_ok, result_pure]
                · simp [hse, mapErr, result_pure]
            · simp [ht, result_pure])
    ((5 : I64).toInt - (0 : I64).toInt).toNat (0 : I64).toInt (ro, (0 : I64), (0 : U32))
  simp only [show (0 : I64).toInt < (5 : I64).toInt by decide, ↓reduceIte]
  rw [htr]
  cases rangeLoopNat _ _ _ _ with
  | ub m => rfl
  | ok lo =>
    cases lo with
    | ret p => rfl
    | done s => simp [mapErr, result_bind_ok, result_pure]

private theorem core_read_sleb33_eq (ro : Option LebReader) :
    read_sleb33 (mapOptReader ro) =
      (match TinyQueryVerified.Stage32WasmShakeLebCaptured.read_sleb33 ro with
       | .ok ((v, e), r') => .ok ((v, mapErr e), mapOptReader r')
       | .ub m => .ub m) := by
  unfold read_sleb33 TinyQueryVerified.Stage32WasmShakeLebCaptured.read_sleb33 rangeLoop
  have htr := core_rangeLoopNat_transport
    (f := fun (s : Option LebReader × I64 × U32) => (mapOptReader s.1, s.2.1, s.2.2))
    (g := fun (p : (I64 × LebErr) × Option LebReader) => ((p.1.1, mapErr p.1.2), mapOptReader p.2))
    (body1 := fun (i : I64) (__bst : Option LebReader × I64 × U32) => do
      let (r, result, shift) := __bst
      let mut r := r; let mut result := result; let mut shift := shift
      let __mcall ← TinyQueryVerified.Stage32WasmShakeLebCaptured.read_byte r
      r := __mcall.2; let b := __mcall.1.1; let err := __mcall.1.2
      if err != TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.None then return LoopStep.ret (((0 : I64), err), r)
      let __asgn ← i64Shl (u8ToI64 (b &&& (127 : U8))) (u32ToI64 shift)
      result := result ||| __asgn
      shift := shift + (7 : U32)
      if (b &&& (128 : U8)) == (0 : U8) then
        if i == (4 : I64) then
          let sign_bits := b &&& (112 : U8)
          if (sign_bits != (0 : U8)) && (sign_bits != (112 : U8)) then
            return LoopStep.ret (((0 : I64), TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.LEB_Overflow), r)
        if (shift < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8)) then
          let __asgn2 ← i64Shl (~~~(0 : I64)) (u32ToI64 shift)
          result := result ||| __asgn2
        return LoopStep.ret ((result, TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.None), r)
      return LoopStep.cont (r, result, shift))
    (body2 := fun (i : I64) (__bst : Option Reader × I64 × U32) => do
      let (r, result, shift) := __bst
      let mut r := r; let mut result := result; let mut shift := shift
      let __mcall ← read_byte r
      r := __mcall.2; let b := __mcall.1.1; let err := __mcall.1.2
      if err != Error.None then return LoopStep.ret (((0 : I64), err), r)
      let __asgn ← i64Shl (u8ToI64 (b &&& (127 : U8))) (u32ToI64 shift)
      result := result ||| __asgn
      shift := shift + (7 : U32)
      if (b &&& (128 : U8)) == (0 : U8) then
        if i == (4 : I64) then
          let sign_bits := b &&& (112 : U8)
          if (sign_bits != (0 : U8)) && (sign_bits != (112 : U8)) then
            return LoopStep.ret (((0 : I64), Error.LEB_Overflow), r)
        if (shift < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8)) then
          let __asgn2 ← i64Shl (~~~(0 : I64)) (u32ToI64 shift)
          result := result ||| __asgn2
        return LoopStep.ret ((result, Error.None), r)
      return LoopStep.cont (r, result, shift))
    (fun idx ⟨r, res, sh⟩ => by
      dsimp only
      rw [core_read_byte_eq r]
      cases TinyQueryVerified.Stage32WasmShakeLebCaptured.read_byte r with
      | ub m => rfl
      | ok p =>
        obtain ⟨⟨b, e⟩, r'⟩ := p
        simp only [result_bind_ok, mapErr_ne_none]
        by_cases he : (e != TinyQueryVerified.Stage32WasmShakeLebCaptured.Error.None) = true
        · simp [he, result_pure]
        · simp only [he, Bool.false_eq_true, ↓reduceIte]
          cases i64Shl (u8ToI64 (b &&& (127 : U8))) (u32ToI64 sh) with
          | ub m => rfl
          | ok shv =>
            simp only [result_bind_ok]
            by_cases ht : ((b &&& (128 : U8)) == (0 : U8)) = true
            · simp only [ht, ↓reduceIte]
              by_cases h4 : (idx == (4 : I64)) = true
              · simp only [h4, ↓reduceIte]
                by_cases hsb : (((b &&& (112 : U8)) != (0 : U8)) && ((b &&& (112 : U8)) != (112 : U8))) = true
                · simp [hsb, mapErr, result_pure]
                · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
                  by_cases hse : (decide (sh + (7 : U32) < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8))) = true
                  · simp only [hse, ↓reduceIte]
                    cases i64Shl (~~~(0 : I64)) (u32ToI64 (sh + (7 : U32))) with
                    | ub m => rfl
                    | ok _ => simp [mapErr, result_bind_ok, result_pure]
                  · simp [hse, mapErr, result_pure]
              · simp only [h4, Bool.false_eq_true, ↓reduceIte]
                by_cases hse : (decide (sh + (7 : U32) < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8))) = true
                · simp only [hse, ↓reduceIte]
                  cases i64Shl (~~~(0 : I64)) (u32ToI64 (sh + (7 : U32))) with
                  | ub m => rfl
                  | ok _ => simp [mapErr, result_bind_ok, result_pure]
                · simp [hse, mapErr, result_pure]
            · simp [ht, result_pure])
    ((5 : I64).toInt - (0 : I64).toInt).toNat (0 : I64).toInt (ro, (0 : I64), (0 : U32))
  simp only [show (0 : I64).toInt < (5 : I64).toInt by decide, ↓reduceIte]
  rw [htr]
  cases rangeLoopNat _ _ _ _ with
  | ub m => rfl
  | ok lo =>
    cases lo with
    | ret p => rfl
    | done s => simp [mapErr, result_bind_ok, result_pure]

private theorem core_read_byte_at (pre : OdinSlice U8) (b : U8) (suf : OdinSlice U8)
    (hsize : ((pre ++ #[b] ++ suf).size : Int) ≤ i64MaxInt) :
    read_byte (some { data := pre ++ #[b] ++ suf, pos := Int64.ofInt (pre.size : Int) }) =
      Result.ok ((b, Error.None),
        some { data := pre ++ #[b] ++ suf,
               pos := Int64.ofInt ((pre.size + 1 : Nat) : Int) }) := by
  have h1 : (1 : I64).toInt = 1 := by decide
  have hpre : (Int64.ofInt (pre.size : Int)).toInt = (pre.size : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by simp at hsize; unfold i64MaxInt at hsize; omega)
  have hlen : (Int64.ofInt ((pre ++ #[b] ++ suf).size : Int)).toInt = ((pre ++ #[b] ++ suf).size : Int) :=
    i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
  have hlt : pre.size < (pre ++ #[b] ++ suf).size := by simp; omega
  have h0 : (0 : I64).toInt = 0 := by decide
  have hnotneg : ¬ (Int64.ofInt (pre.size : Int) < (0 : I64)) := by
    intro hc; have := Int64.lt_iff_toInt_lt.mp hc; rw [hpre, h0] at this; omega
  have hnotge : decide ((Int64.ofInt (pre.size : Int)) ≥ Int64.ofInt ((pre ++ #[b] ++ suf).size : Int)) = false := by
    apply decide_eq_false
    intro hge
    have := Int64.le_iff_toInt_le.mp hge
    rw [hlen, hpre] at this; simp at this; omega
  have hget : sliceGet (pre ++ #[b] ++ suf) (Int64.ofInt (pre.size : Int)) = Result.ok b := by
    rw [sliceGet_eq (by rw [hpre]; omega) (by rw [hpre]; simp; omega)]
    congr 1
    have hidx : (Int64.ofInt (pre.size : Int)).toInt.toNat = pre.size := by rw [hpre]; omega
    simp only [hidx]
    exact array_getElem_middle pre #[b] suf 0 (by simp)
  have hpos : Int64.ofInt (pre.size : Int) + (1 : I64) = Int64.ofInt ((pre.size + 1 : Nat) : Int) := by
    apply Int64.toInt_inj.mp
    rw [i64_add_toInt_of_range (by rw [hpre, h1]; omega) (by rw [hpre, h1]; simp at hsize; unfold i64MaxInt at hsize; omega),
      hpre, h1, i64_ofInt_toInt_of_range (by omega) (by simp at hsize; unfold i64MaxInt at hsize; omega)]
    omega
  unfold read_byte
  simp only [derefMut_some, result_bind_ok, hnotneg, ↓reduceIte, sliceLen_eq hsize, hnotge,
    Bool.false_eq_true, hget, hpos, result_pure]

private theorem core_read_byte_ub_free (r : Reader) (hv : validReader r) :
    ∃ b : U8, ∃ err : Error, ∃ r' : Reader,
      read_byte (some r) = Result.ok ((b, err), some r') ∧
      validReader r' ∧ r'.data = r.data ∧ r.pos.toInt ≤ r'.pos.toInt := by
  have htr := core_read_byte_eq (some (toLebReader r))
  have hleb := TinyQueryVerified.Stage32WasmShakeLebProof.read_byte_exact_and_eof (toLebReader r) hv
  by_cases hlt : r.pos.toInt < (r.data.size : Int)
  · obtain ⟨b, r', hrb, hvr', hd', hp', _⟩ := hleb.2.1 hlt
    rw [hrb] at htr
    exact ⟨b, Error.None, ofLebReader r', by simpa [mapOptReader, ofLebReader, toLebReader, mapErr] using htr,
      hvr', hd', by show r.pos.toInt ≤ r'.pos.toInt; rw [hp']; simp [toLebReader]; omega⟩
  · have heof : (toLebReader r).pos.toInt = ((toLebReader r).data.size : Int) := by
      have ⟨_, _, hle⟩ := hv; simp [toLebReader]; omega
    have hrb := hleb.2.2 heof
    rw [hrb] at htr
    exact ⟨(0 : U8), Error.Unexpected_EOF, r,
      by simpa [mapOptReader, ofLebReader, toLebReader, mapErr] using htr, hv, rfl, Int.le_refl _⟩

private theorem core_read_uleb32_ub_free (r : Reader) (hv : validReader r) :
    ∃ v : U32, ∃ err : Error, ∃ r' : Reader,
      read_uleb32 (some r) = Result.ok ((v, err), some r') ∧ validReader r' := by
  obtain ⟨v, err, r', hr, hvr'⟩ :=
    (TinyQueryVerified.Stage32WasmShakeLebProof.read_uleb32_ub_free_and_fail_closed (toLebReader r) hv).1
  have htr := core_read_uleb32_eq (some (toLebReader r))
  rw [hr] at htr
  exact ⟨v, mapErr err, ofLebReader r',
    by simpa [mapOptReader, ofLebReader, toLebReader] using htr, hvr'⟩

private theorem core_read_uleb64_ub_free (r : Reader) (hv : validReader r) :
    ∃ v : U64, ∃ err : Error, ∃ r' : Reader,
      read_uleb64 (some r) = Result.ok ((v, err), some r') ∧ validReader r' := by
  obtain ⟨v, err, r', hr, hvr'⟩ :=
    (TinyQueryVerified.Stage32WasmShakeLebProof.read_uleb64_ub_free_and_fail_closed (toLebReader r) hv).1
  have htr := core_read_uleb64_eq (some (toLebReader r))
  rw [hr] at htr
  exact ⟨v, mapErr err, ofLebReader r',
    by simpa [mapOptReader, ofLebReader, toLebReader] using htr, hvr'⟩

private theorem core_read_sleb33_ub_free (r : Reader) (hv : validReader r) :
    ∃ v : I64, ∃ err : Error, ∃ r' : Reader,
      read_sleb33 (some r) = Result.ok ((v, err), some r') ∧
      validReader r' ∧ r'.data = r.data ∧ r.pos.toInt ≤ r'.pos.toInt := by
  have hclean : ∀ (rem : Nat) (cur : Int) (r0 : Reader) (res : I64) (sh : U32),
      validReader r0 →
      (cur ≥ 0 ∧ rem + cur.toNat ≤ 5 ∧ sh.toNat = 7 * cur.toNat) →
      ∃ out,
        rangeLoopNat cur rem (some r0, res, sh)
          (fun (i : I64) (__bst : Option Reader × I64 × U32) => do
            let (r, result, shift) := __bst
            let mut r := r; let mut result := result; let mut shift := shift
            let __mcall ← read_byte r
            r := __mcall.2; let b := __mcall.1.1; let err := __mcall.1.2
            if err != Error.None then return LoopStep.ret (((0 : I64), err), r)
            let __asgn ← i64Shl (u8ToI64 (b &&& (127 : U8))) (u32ToI64 shift)
            result := result ||| __asgn
            shift := shift + (7 : U32)
            if (b &&& (128 : U8)) == (0 : U8) then
              if i == (4 : I64) then
                let sign_bits := b &&& (112 : U8)
                if (sign_bits != (0 : U8)) && (sign_bits != (112 : U8)) then
                  return LoopStep.ret (((0 : I64), Error.LEB_Overflow), r)
              if (shift < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8)) then
                let __asgn2 ← i64Shl (~~~(0 : I64)) (u32ToI64 shift)
                result := result ||| __asgn2
              return LoopStep.ret ((result, Error.None), r)
            return LoopStep.cont (r, result, shift)) = Result.ok out ∧
        match out with
        | .ret ((_, _), some r1) => validReader r1 ∧ r1.data = r0.data ∧ r0.pos.toInt ≤ r1.pos.toInt
        | .done (some r1, _, _) => validReader r1 ∧ r1.data = r0.data ∧ r0.pos.toInt ≤ r1.pos.toInt
        | _ => False := by
    intro rem
    induction rem with
    | zero =>
      intro cur r0 res sh hv0 _
      exact ⟨LoopOut.done (some r0, res, sh), rfl, hv0, rfl, Int.le_refl _⟩
    | succ rem ih =>
      intro cur r0 res sh hv0 ⟨hc0, hrc, hsh⟩
      obtain ⟨b, eb, r1, hrb, hvr1, hd1, hp1⟩ := core_read_byte_ub_free r0 hv0
      unfold rangeLoopNat
      simp only [hrb, result_bind_ok]
      by_cases heb : (eb != Error.None) = true
      · simp only [heb, ↓reduceIte, result_pure]
        exact ⟨_, rfl, hvr1, hd1, hp1⟩
      · simp only [heb, Bool.false_eq_true, ↓reduceIte]
        have hshl1 : i64Shl (u8ToI64 (b &&& (127 : U8))) (u32ToI64 sh) =
            Result.ok (u8ToI64 (b &&& (127 : U8)) <<< Int64.ofInt (u32ToI64 sh).toInt) := by
          unfold i64Shl
          have h1 : (u32ToI64 sh).toInt = (sh.toNat : Int) := u32ToI64_toInt sh
          have hc : (decide ((u32ToI64 sh).toInt < 0) || decide ((u32ToI64 sh).toInt ≥ 64)) = false := by
            simp [show ¬ ((u32ToI64 sh).toInt < 0) by omega, show ¬ ((u32ToI64 sh).toInt ≥ 64) by omega]
          simp [hc]
        simp only [hshl1, result_bind_ok]
        have hsh7_nat : (sh + (7 : U32)).toNat = sh.toNat + 7 := by
          rw [UInt32.toNat_add]
          have h7 : (7 : U32).toNat = 7 := by decide
          rw [h7]
          exact Nat.mod_eq_of_lt (by omega)
        by_cases ht : ((b &&& (128 : U8)) == (0 : U8)) = true
        · simp only [ht, ↓reduceIte]
          have hshl2 : i64Shl (~~~(0 : I64)) (u32ToI64 (sh + (7 : U32))) =
              Result.ok ((~~~(0 : I64)) <<< Int64.ofInt (u32ToI64 (sh + (7 : U32))).toInt) := by
            unfold i64Shl
            have h1 : (u32ToI64 (sh + (7 : U32))).toInt = ((sh + (7 : U32)).toNat : Int) := u32ToI64_toInt _
            have hc : (decide ((u32ToI64 (sh + (7 : U32))).toInt < 0) ||
                       decide ((u32ToI64 (sh + (7 : U32))).toInt ≥ 64)) = false := by
              simp [show ¬ ((u32ToI64 (sh + (7 : U32))).toInt < 0) by omega,
                    show ¬ ((u32ToI64 (sh + (7 : U32))).toInt ≥ 64) by omega]
            simp [hc]
          by_cases h4 : (Int64.ofInt cur == (4 : I64)) = true
          · simp only [h4, ↓reduceIte]
            by_cases hsb : (((b &&& (112 : U8)) != (0 : U8)) && ((b &&& (112 : U8)) != (112 : U8))) = true
            · simp only [hsb, ↓reduceIte, result_pure]; exact ⟨_, rfl, hvr1, hd1, hp1⟩
            · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
              by_cases hse : (decide (sh + (7 : U32) < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8))) = true
              · simp only [hse, ↓reduceIte, hshl2, result_bind_ok, result_pure]; exact ⟨_, rfl, hvr1, hd1, hp1⟩
              · simp only [hse, Bool.false_eq_true, ↓reduceIte, result_pure]; exact ⟨_, rfl, hvr1, hd1, hp1⟩
          · simp only [h4, Bool.false_eq_true, ↓reduceIte]
            by_cases hse : (decide (sh + (7 : U32) < (64 : U32)) && ((b &&& (64 : U8)) != (0 : U8))) = true
            · simp only [hse, ↓reduceIte, hshl2, result_bind_ok, result_pure]; exact ⟨_, rfl, hvr1, hd1, hp1⟩
            · simp only [hse, Bool.false_eq_true, ↓reduceIte, result_pure]; exact ⟨_, rfl, hvr1, hd1, hp1⟩
        · simp only [ht, Bool.false_eq_true, ↓reduceIte, result_pure]
          have hsh7 : (sh + (7 : U32)).toNat = 7 * (cur + 1).toNat := by omega
          obtain ⟨out, hout, hinv⟩ := ih (cur + 1) r1 _ (sh + (7 : U32)) hvr1 ⟨by omega, by omega, hsh7⟩
          refine ⟨out, hout, ?_⟩
          cases out with
          | ret p =>
            rcases p with ⟨⟨_, _⟩, ro⟩
            cases ro with
            | none => exact hinv
            | some r2 => exact ⟨hinv.1, hinv.2.1.trans hd1, Int.le_trans hp1 hinv.2.2⟩
          | done s =>
            rcases s with ⟨ro, _, _⟩
            cases ro with
            | none => exact hinv
            | some r2 => exact ⟨hinv.1, hinv.2.1.trans hd1, Int.le_trans hp1 hinv.2.2⟩
  unfold read_sleb33 rangeLoop
  have h05 : (0 : I64).toInt < (5 : I64).toInt := by decide
  have hdiff : ((5 : I64).toInt - (0 : I64).toInt).toNat = 5 := by decide
  have h0i : (0 : I64).toInt = (0 : Int) := by decide
  simp only [h05, ↓reduceIte, hdiff]
  rw [h0i]
  obtain ⟨out, hout, hinv⟩ := hclean 5 0 r (0 : I64) (0 : U32) hv ⟨by omega, by omega, by decide⟩
  rw [hout]
  cases out with
  | ret p =>
    rcases p with ⟨⟨v1, e1⟩, ro⟩
    cases ro with
    | none => exact False.elim hinv
    | some r1 => exact ⟨v1, e1, r1, rfl, hinv⟩
  | done s =>
    rcases s with ⟨ro, _, _⟩
    cases ro with
    | none => exact False.elim hinv
    | some r1 => exact ⟨(0 : I64), Error.LEB_Overflow, r1, rfl, hinv⟩

private theorem core_read_uleb32_roundtrip (pre suf : OdinSlice U8) (v : U32)
    (hsize : ((pre ++ encodeUleb32 v ++ suf).size : Int) ≤ i64MaxInt) :
    read_uleb32 (some { data := pre ++ encodeUleb32 v ++ suf, pos := Int64.ofInt (pre.size : Int) }) =
      Result.ok ((v, Error.None),
        some { data := pre ++ encodeUleb32 v ++ suf,
               pos := Int64.ofInt ((pre.size + (encodeUleb32 v).size : Nat) : Int) }) := by
  have hrt := (TinyQueryVerified.Stage32WasmShakeLebProof.read_uleb32_write_uleb32_roundtrip 5 (by omega) pre suf v
    (by rw [← core_encodeUleb32_eq]; exact hsize))
  obtain ⟨_, _, rfl, hread⟩ := hrt
  have htr := core_read_uleb32_eq (some { data := pre ++ encodeUleb32 v ++ suf, pos := Int64.ofInt (pre.size : Int) })
  rw [← core_encodeUleb32_eq] at hread
  rw [hread] at htr
  simpa [mapOptReader, ofLebReader, mapErr] using htr

private theorem core_read_uleb64_roundtrip (pre suf : OdinSlice U8) (v : U64)
    (hsize : ((pre ++ encodeUleb64 v ++ suf).size : Int) ≤ i64MaxInt) :
    read_uleb64 (some { data := pre ++ encodeUleb64 v ++ suf, pos := Int64.ofInt (pre.size : Int) }) =
      Result.ok ((v, Error.None),
        some { data := pre ++ encodeUleb64 v ++ suf,
               pos := Int64.ofInt ((pre.size + (encodeUleb64 v).size : Nat) : Int) }) := by
  have hrt := (TinyQueryVerified.Stage32WasmShakeLebProof.read_uleb64_write_uleb64_roundtrip 10 (by omega) pre suf v
    (by rw [← core_encodeUleb64_eq]; exact hsize))
  obtain ⟨_, _, rfl, hread⟩ := hrt
  have htr := core_read_uleb64_eq (some { data := pre ++ encodeUleb64 v ++ suf, pos := Int64.ofInt (pre.size : Int) })
  rw [← core_encodeUleb64_eq] at hread
  rw [hread] at htr
  simpa [mapOptReader, ofLebReader, mapErr] using htr

private theorem core_read_sleb32_roundtrip (pre suf : OdinSlice U8) (v : I32)
    (hsize : ((pre ++ encodeSleb32 v ++ suf).size : Int) ≤ i64MaxInt) :
    read_sleb32 (some { data := pre ++ encodeSleb32 v ++ suf, pos := Int64.ofInt (pre.size : Int) }) =
      Result.ok ((v, Error.None),
        some { data := pre ++ encodeSleb32 v ++ suf,
               pos := Int64.ofInt ((pre.size + (encodeSleb32 v).size : Nat) : Int) }) := by
  have hrt := TinyQueryVerified.Stage32WasmShakeLebProof.read_sleb32_write_sleb32_roundtrip 5 (by omega) pre suf v
    (by rw [← core_encodeSleb32_eq]; exact hsize)
  obtain ⟨_, _, rfl, _, _, _, hread⟩ := hrt
  have htr := core_read_sleb32_eq (some { data := pre ++ encodeSleb32 v ++ suf, pos := Int64.ofInt (pre.size : Int) })
  rw [← core_encodeSleb32_eq] at hread
  rw [hread] at htr
  simpa [mapOptReader, ofLebReader, mapErr] using htr

private theorem core_read_sleb33_roundtrip (pre suf : OdinSlice U8) (v : I64) (hv : isValidS33 v)
    (hsize : ((pre ++ encodeSleb33 v ++ suf).size : Int) ≤ i64MaxInt) :
    read_sleb33 (some { data := pre ++ encodeSleb33 v ++ suf, pos := Int64.ofInt (pre.size : Int) }) =
      Result.ok ((v, Error.None),
        some { data := pre ++ encodeSleb33 v ++ suf,
               pos := Int64.ofInt ((pre.size + (encodeSleb33 v).size : Nat) : Int) }) := by
  have hrt := (TinyQueryVerified.Stage32WasmShakeLebProof.read_sleb33_write_sleb33_roundtrip 5 (by omega) pre suf v hv
    (by rw [← core_encodeSleb33_eq]; exact hsize)).1
  obtain ⟨_, _, rfl, _, _, _, hread⟩ := hrt
  have htr := core_read_sleb33_eq (some { data := pre ++ encodeSleb33 v ++ suf, pos := Int64.ofInt (pre.size : Int) })
  rw [← core_encodeSleb33_eq] at hread
  rw [hread] at htr
  simpa [mapOptReader, ofLebReader, mapErr] using htr

/-! ### Theorems 1–15 on `wasmshake`'s unmodified core passes -/

/-- Theorem 1 (`module.odin:section_order_rank`): exact WebAssembly spec section ordering
    (`DataCount=12` rank 11 precedes `Code=10` rank 12; `Tag=13` rank 6 between `Memory=5`
    and `Global=6`), strict injectivity across all 13 non-custom section IDs, and `-1` for
    Custom (`0`) and unknown IDs (`≥ 14`). -/
theorem section_order_rank_bijection_and_spec :
    (∀ id : U8, section_order_rank id = Result.ok (sectionOrderRankSpec id)) ∧
    (∀ a b : U8, 1 ≤ a.toNat → a.toNat ≤ 13 → 1 ≤ b.toNat → b.toNat ≤ 13 →
      sectionOrderRankSpec a = sectionOrderRankSpec b → a = b) ∧
    (sectionOrderRankSpec (12 : U8) < sectionOrderRankSpec (10 : U8)) ∧
    (sectionOrderRankSpec (5 : U8) < sectionOrderRankSpec (13 : U8) ∧
     sectionOrderRankSpec (13 : U8) < sectionOrderRankSpec (6 : U8)) ∧
    (∀ id : U8, (id.toNat = 0 ∨ 14 ≤ id.toNat) → sectionOrderRankSpec id = (-((1 : I64)))) := by
  refine ⟨?_, ?_, by decide, ⟨by decide, by decide⟩, ?_⟩
  · intro id
    unfold section_order_rank sectionOrderRankSpec
    match h : id.toNat with
    | 1 => rw [show id = (1 : U8) from UInt8.toNat_inj.mp h]; decide
    | 2 => rw [show id = (2 : U8) from UInt8.toNat_inj.mp h]; decide
    | 3 => rw [show id = (3 : U8) from UInt8.toNat_inj.mp h]; decide
    | 4 => rw [show id = (4 : U8) from UInt8.toNat_inj.mp h]; decide
    | 5 => rw [show id = (5 : U8) from UInt8.toNat_inj.mp h]; decide
    | 6 => rw [show id = (6 : U8) from UInt8.toNat_inj.mp h]; decide
    | 7 => rw [show id = (7 : U8) from UInt8.toNat_inj.mp h]; decide
    | 8 => rw [show id = (8 : U8) from UInt8.toNat_inj.mp h]; decide
    | 9 => rw [show id = (9 : U8) from UInt8.toNat_inj.mp h]; decide
    | 10 => rw [show id = (10 : U8) from UInt8.toNat_inj.mp h]; decide
    | 11 => rw [show id = (11 : U8) from UInt8.toNat_inj.mp h]; decide
    | 12 => rw [show id = (12 : U8) from UInt8.toNat_inj.mp h]; decide
    | 13 => rw [show id = (13 : U8) from UInt8.toNat_inj.mp h]; decide
    | 0 => rw [show id = (0 : U8) from UInt8.toNat_inj.mp h]; decide
    | n + 14 =>
      have hne : ∀ (k : U8), k.toNat ≤ 13 → (id == k) = false := fun k hk =>
        beq_false_of_ne (fun hc => by have := congrArg UInt8.toNat hc; omega)
      simp only [hne (1 : U8) (by decide), hne (2 : U8) (by decide), hne (3 : U8) (by decide),
        hne (4 : U8) (by decide), hne (5 : U8) (by decide), hne (13 : U8) (by decide),
        hne (6 : U8) (by decide), hne (7 : U8) (by decide), hne (8 : U8) (by decide),
        hne (9 : U8) (by decide), hne (12 : U8) (by decide), hne (10 : U8) (by decide),
        hne (11 : U8) (by decide), Bool.false_eq_true, ↓reduceIte, result_pure]
  · intro a b ha1 ha2 hb1 hb2 heq
    have hfin : ∀ x : U8, 1 ≤ x.toNat → x.toNat ≤ 13 →
        x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨
        x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 := by
      intro x hx1 hx2
      have : x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨ x.toNat = 4 ∨ x.toNat = 5 ∨
             x.toNat = 6 ∨ x.toNat = 7 ∨ x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨
             x.toNat = 11 ∨ x.toNat = 12 ∨ x.toNat = 13 := by omega
      rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact Or.inl (UInt8.toNat_inj.mp h)
      · exact Or.inr (Or.inl (UInt8.toNat_inj.mp h))
      · exact Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt8.toNat_inj.mp h))))))))))))
    rcases hfin a ha1 ha2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hfin b hb1 hb2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd heq (by decide)
  · intro id hid
    unfold sectionOrderRankSpec
    rcases hid with h0 | h14
    · rw [h0]; rfl
    · match h : id.toNat with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => omega
      | n + 14 => rfl

/-- Theorem 2 (`module.odin:section_name`): exact section name for all 14 WebAssembly
    section IDs (`0..13`), `"Unknown"` for `≥ 14`, and strict injectivity across `0..13`. -/
theorem section_name_exact_and_injective :
    (∀ id : U8, section_name id = Result.ok (sectionNameSpec id)) ∧
    (∀ a b : U8, a.toNat ≤ 13 → b.toNat ≤ 13 →
      sectionNameSpec a = sectionNameSpec b → a = b) := by
  constructor
  · intro id
    unfold section_name sectionNameSpec
    match h : id.toNat with
    | 0 => rw [show id = (0 : U8) from UInt8.toNat_inj.mp h]; decide
    | 1 => rw [show id = (1 : U8) from UInt8.toNat_inj.mp h]; decide
    | 2 => rw [show id = (2 : U8) from UInt8.toNat_inj.mp h]; decide
    | 3 => rw [show id = (3 : U8) from UInt8.toNat_inj.mp h]; decide
    | 4 => rw [show id = (4 : U8) from UInt8.toNat_inj.mp h]; decide
    | 5 => rw [show id = (5 : U8) from UInt8.toNat_inj.mp h]; decide
    | 6 => rw [show id = (6 : U8) from UInt8.toNat_inj.mp h]; decide
    | 7 => rw [show id = (7 : U8) from UInt8.toNat_inj.mp h]; decide
    | 8 => rw [show id = (8 : U8) from UInt8.toNat_inj.mp h]; decide
    | 9 => rw [show id = (9 : U8) from UInt8.toNat_inj.mp h]; decide
    | 10 => rw [show id = (10 : U8) from UInt8.toNat_inj.mp h]; decide
    | 11 => rw [show id = (11 : U8) from UInt8.toNat_inj.mp h]; decide
    | 12 => rw [show id = (12 : U8) from UInt8.toNat_inj.mp h]; decide
    | 13 => rw [show id = (13 : U8) from UInt8.toNat_inj.mp h]; decide
    | n + 14 =>
      have hne : ∀ (k : U8), k.toNat ≤ 13 → (id == k) = false := fun k hk =>
        beq_false_of_ne (fun hc => by have := congrArg UInt8.toNat hc; omega)
      simp only [hne (0 : U8) (by decide), hne (1 : U8) (by decide), hne (2 : U8) (by decide),
        hne (3 : U8) (by decide), hne (4 : U8) (by decide), hne (5 : U8) (by decide),
        hne (6 : U8) (by decide), hne (7 : U8) (by decide), hne (8 : U8) (by decide),
        hne (9 : U8) (by decide), hne (10 : U8) (by decide), hne (11 : U8) (by decide),
        hne (12 : U8) (by decide), hne (13 : U8) (by decide),
        Bool.false_eq_true, ↓reduceIte, result_pure]
      rfl
  · intro a b ha hb heq
    have hfin : ∀ x : U8, x.toNat ≤ 13 →
        x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨
        x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 := by
      intro x hx
      have : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨ x.toNat = 4 ∨ x.toNat = 5 ∨
             x.toNat = 6 ∨ x.toNat = 7 ∨ x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨
             x.toNat = 11 ∨ x.toNat = 12 ∨ x.toNat = 13 := by omega
      rcases this with h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact Or.inl (UInt8.toNat_inj.mp h)
      · exact Or.inr (Or.inl (UInt8.toNat_inj.mp h))
      · exact Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UInt8.toNat_inj.mp h)))))))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UInt8.toNat_inj.mp h)))))))))))))
    rcases hfin a ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hfin b hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | exact absurd heq (by decide)

/-! ### Theorem 3: `uleb32_len` exact agreement with `write_uleb32` (`opt.odin`) -/

private abbrev uleb32LenCond : (I64 × U32) → Result Bool :=
  fun (__cst : I64 × U32) => do
    let (__cst_n, __cst_x) := __cst
    let n : I64 := __cst_n
    let x : U32 := __cst_x
    pure (x >= (128 : U32))

private abbrev uleb32LenBody : (I64 × U32) → Result (LoopStep (I64 × U32) I64) :=
  fun (__bst : I64 × U32) => do
    let (__bst_n, __bst_x) := __bst
    let mut n : I64 := __bst_n
    let mut x : U32 := __bst_x
    let __asgn_174 : U32 := (7 : U32)
    let __upd_175 : U32 := (← u32Shr x __asgn_174)
    x := __upd_175
    let __asgn_176 : I64 := (1 : I64)
    let __upd_177 : I64 := (n + __asgn_176)
    n := __upd_177
    return LoopStep.cont (n, x)

private theorem uleb32_len_step_lt (f : Nat) (n : I64) (x : U32) (hx : x.toNat < 128) :
    whileLoop (f + 1) uleb32LenCond uleb32LenBody (n, x) = Result.ok (LoopOut.done (n, x)) := by
  unfold whileLoop uleb32LenCond
  have hge : decide (x ≥ (128 : U32)) = false := by
    apply decide_eq_false; intro h; have := UInt32.le_iff_toNat_le.mp h; simp at this; omega
  simp [hge, result_pure, result_bind_ok]

private theorem uleb32_len_step_ge (f : Nat) (n : I64) (x : U32) (hx : 128 ≤ x.toNat) :
    whileLoop (f + 1) uleb32LenCond uleb32LenBody (n, x) =
      whileLoop f uleb32LenCond uleb32LenBody (n + (1 : I64), x >>> (7 : U32)) := by
  have hge : decide (x ≥ (128 : U32)) = true :=
    decide_eq_true (UInt32.le_iff_toNat_le.mpr (by simp; omega))
  rw [whileLoop]
  simp only [uleb32LenCond, uleb32LenBody, result_pure, result_bind_ok, hge, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, u32Shr_ok (show (7 : U32).toNat < 32 by decide)]

/-- Theorem 3 (`opt.odin:uleb32_len`): universal UB-freedom & exact canonical byte length
    for ALL `v : U32` (for any `fuel ≥ 5`), proving exact agreement with `write_uleb32`
    output length (`1..5` bytes). -/
theorem uleb32_len_exact_and_matches_write_uleb32 (fuel : Nat) (hfuel : 5 ≤ fuel) (v : U32) :
    uleb32_len fuel v = Result.ok (Int64.ofNat (uleb32LenSpec v)) ∧
    write_uleb32 fuel (some #[]) v = Result.ok (some (encodeUleb32 v)) ∧
    (encodeUleb32 v).size = uleb32LenSpec v ∧
    1 ≤ uleb32LenSpec v ∧ uleb32LenSpec v ≤ 5 := by
  have hw := TinyQueryVerified.Stage32WasmShakeLebProof.write_uleb32_exact_and_len fuel hfuel #[] v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 5 := ⟨fuel - 5, by omega⟩
    unfold uleb32_len uleb32LenSpec
    have hlt32 : v.toNat < 2 ^ 32 := UInt32.toNat_lt v
    change (do match ← whileLoop (f + 5) uleb32LenCond uleb32LenBody ((1 : I64), v) with
      | .ret r => return r | .done st => return st.1) = _
    by_cases h1 : v.toNat < 2 ^ 7
    · rw [uleb32_len_step_lt (f + 4) (1 : I64) v (by omega)]
      simp [h1]; rfl
    · rw [uleb32_len_step_ge (f + 4) (1 : I64) v (by omega)]
      by_cases h2 : v.toNat < 2 ^ 14
      · rw [uleb32_len_step_lt (f + 3) _ _ (by rw [u32_shr7_toNat]; omega)]
        simp [h1, h2, result_bind_ok, result_pure]
      · rw [uleb32_len_step_ge (f + 3) _ _ (by rw [u32_shr7_toNat]; omega)]
        by_cases h3 : v.toNat < 2 ^ 21
        · rw [uleb32_len_step_lt (f + 2) _ _ (by rw [u32_shr7_toNat, u32_shr7_toNat]; omega)]
          simp [h1, h2, h3, result_bind_ok, result_pure]
        · rw [uleb32_len_step_ge (f + 2) _ _ (by rw [u32_shr7_toNat, u32_shr7_toNat]; omega)]
          by_cases h4 : v.toNat < 2 ^ 28
          · rw [uleb32_len_step_lt (f + 1) _ _ (by rw [u32_shr7_toNat, u32_shr7_toNat, u32_shr7_toNat]; omega)]
            simp [h1, h2, h3, h4, result_bind_ok, result_pure]
          · rw [uleb32_len_step_ge (f + 1) _ _ (by rw [u32_shr7_toNat, u32_shr7_toNat, u32_shr7_toNat]; omega)]
            rw [uleb32_len_step_lt f _ _
              (by rw [u32_shr7_toNat, u32_shr7_toNat, u32_shr7_toNat, u32_shr7_toNat]; omega)]
            simp [h1, h2, h3, h4, result_bind_ok, result_pure]
  · rw [core_write_uleb32_eq, core_encodeUleb32_eq]
    simpa using hw.1
  · rw [core_encodeUleb32_eq]
    exact hw.2.2.2.1
  · unfold uleb32LenSpec
    by_cases h1 : v.toNat < 2 ^ 7
    · simp [h1]
    · by_cases h2 : v.toNat < 2 ^ 14
      · simp [h1, h2]
      · by_cases h3 : v.toNat < 2 ^ 21
        · simp [h1, h2, h3]
        · by_cases h4 : v.toNat < 2 ^ 28 <;> simp [h1, h2, h3, h4]
  · unfold uleb32LenSpec
    by_cases h1 : v.toNat < 2 ^ 7
    · simp [h1]
    · by_cases h2 : v.toNat < 2 ^ 14
      · simp [h1, h2]
      · by_cases h3 : v.toNat < 2 ^ 21
        · simp [h1, h2, h3]
        · by_cases h4 : v.toNat < 2 ^ 28 <;> simp [h1, h2, h3, h4]

/-! ### Theorem 4: `fnv1a_64` exactness, streaming composition, and step bijectivity (`icf.odin`) -/

private abbrev fnvBody : U8 → I64 → U64 → Result (LoopStep U64 U64) :=
  fun (b : U8) (_ : I64) (h : U64) => do
    let mut h : U64 := h
    let __asgn_184 : U64 := u8ToU64 b
    let __upd_185 : U64 := h ^^^ __asgn_184
    h := __upd_185
    let __asgn_186 : U64 := (1099511628211 : U64)
    let __upd_187 : U64 := h * __asgn_186
    h := __upd_187
    return LoopStep.cont h

private theorem fnv1a_sliceLoopAux_eq (data : OdinSlice U8) :
    ∀ (rem idx : Nat) (h : U64),
      rem = data.size - idx →
      sliceLoopAux data idx h fnvBody =
        Result.ok (LoopOut.done ((data.toList.drop idx).foldl fnv1a64Step h))
  | 0, idx, h, hrem => by
    unfold sliceLoopAux
    have hge : ¬ (idx < data.size) := by omega
    have hdrop : data.toList.drop idx = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    simp [hge, hdrop]
  | rem + 1, idx, h, hrem => by
    unfold sliceLoopAux
    have hlt : idx < data.size := by omega
    have hdrop : data.toList.drop idx = data[idx] :: data.toList.drop (idx + 1) := by
      have hlen : idx < data.toList.length := by simp [hlt]
      rw [List.drop_eq_getElem_cons hlen]
      simp
    simp only [hlt, ↓reduceDIte, fnvBody, result_pure, result_bind_ok]
    rw [hdrop, List.foldl_cons]
    exact fnv1a_sliceLoopAux_eq data rem (idx + 1) (fnv1a64Step h data[idx]) (by omega)

/-- Theorem 4 (`icf.odin:fnv1a_64`): universal UB-freedom & exact fold spec, streaming
    concatenation composition `H(s, a ++ b) = H(H(s, a), b)`, single-byte state bijectivity
    (via modular inverse `14886173955864302971` mod `2^64`), and FNV-1a-64 golden vectors. -/
theorem fnv1a_64_exact_composition_and_bijective_step :
    (∀ (seed : U64) (data : OdinSlice U8),
      (data.size : Int) ≤ i64MaxInt →
      fnv1a_64 seed data = Result.ok (fnv1a64Spec seed data)) ∧
    (∀ (seed : U64) (a b : OdinSlice U8),
      fnv1a64Spec seed (a ++ b) = fnv1a64Spec (fnv1a64Spec seed a) b) ∧
    (∀ (b : U8) (h1 h2 : U64),
      fnv1a64Step h1 b = fnv1a64Step h2 b → h1 = h2) ∧
    (fnv1a_64 (14695981039346656037 : U64) (#[] : OdinSlice U8) =
      Result.ok (14695981039346656037 : U64) ∧
     fnv1a_64 (14695981039346656037 : U64) #[(97 : U8)] =
      Result.ok (12638187200555641996 : U64) ∧
     fnv1a_64 (14695981039346656037 : U64) #[(102 : U8), (111 : U8), (111 : U8), (98 : U8), (97 : U8), (114 : U8)] =
      Result.ok (9625390261332436968 : U64)) := by
  have hmain : ∀ (seed : U64) (data : OdinSlice U8),
      (data.size : Int) ≤ i64MaxInt →
      fnv1a_64 seed data = Result.ok (fnv1a64Spec seed data) := by
    intro seed data hsize
    unfold fnv1a_64 sliceLoop fnv1a64Spec
    simp only [show ¬ ((data.size : Int) > i64MaxInt) by omega, ↓reduceIte]
    rw [fnv1a_sliceLoopAux_eq data data.size 0 seed (by omega)]
    simp [result_bind_ok, result_pure]
  refine ⟨hmain, ?_, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro seed a b
    unfold fnv1a64Spec
    simp [Array.toList_append, List.foldl_append]
  · intro b h1 h2 heq
    unfold fnv1a64Step at heq
    have hinv : (1099511628211 : U64) * (14886173955864302971 : U64) = (1 : U64) := by decide
    have hmul := congrArg (fun x => x * (14886173955864302971 : U64)) heq
    rw [UInt64.mul_assoc, UInt64.mul_assoc, hinv, UInt64.mul_one, UInt64.mul_one] at hmul
    have hxor := congrArg (fun x => x ^^^ u8ToU64 b) hmul
    have hcancel : ∀ x y : U64, (x ^^^ y) ^^^ y = x := fun x y => by
      apply UInt64.toBitVec_inj.mp
      simp only [UInt64.toBitVec_xor]
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      simp only [BitVec.getLsbD_xor]
      cases x.toBitVec.getLsbD j <;> cases y.toBitVec.getLsbD j <;> rfl
    rwa [hcancel, hcancel] at hxor
  · rw [hmain _ _ (by unfold i64MaxInt; decide)]; decide
  · rw [hmain _ _ (by unfold i64MaxInt; decide)]; decide
  · rw [hmain _ _ (by unfold i64MaxInt; decide)]; decide

/-! ### Theorems 5–6: Multi-memory `Memarg` codec (`bytecode.odin`) -/

/-- Theorem 5 (`bytecode.odin:write_memarg` ↔ `read_memarg`): universal canonical round-trip
    for ALL `ma : Memarg` (both single-memory `mem_idx = 0` and multi-memory `mem_idx ≠ 0`,
    arbitrary `pre`/`suf`, `fuel ≥ 10`), plus explicit proof that `write_memarg` strips the
    spurious `0x40` multi-memory flag when `mem_idx = 0`. -/
theorem read_memarg_write_memarg_roundtrip (fuel : Nat) (hfuel : 10 ≤ fuel)
    (pre suf : OdinSlice U8) (ma : Memarg)
    (hsize : ((pre ++ encodeMemarg ma ++ suf).size : Int) ≤ i64MaxInt) :
    (∃ buf : OdinSlice U8,
      write_memarg fuel (some pre) ma = Result.ok (some buf) ∧
      buf = pre ++ encodeMemarg ma ∧
      read_memarg (some { data := buf ++ suf, pos := Int64.ofInt (pre.size : Int) }) =
        Result.ok ((canonMemarg ma, Error.None),
          some { data := buf ++ suf,
                 pos := Int64.ofInt ((pre.size + (encodeMemarg ma).size : Nat) : Int) })) ∧
    (write_memarg 10 (some #[]) { align := (66 : U32), mem_idx := (0 : U32), offset := (8 : U64) } =
      Result.ok (some #[(2 : U8), (8 : U8)]) ∧
     read_memarg (some { data := #[(2 : U8), (8 : U8)], pos := (0 : I64) }) =
      Result.ok (({ align := (2 : U32), mem_idx := (0 : U32), offset := (8 : U64) }, Error.None),
        some { data := #[(2 : U8), (8 : U8)], pos := (2 : I64) })) := by
  refine ⟨?_, ⟨by decide, by decide⟩⟩
  let base_align : U32 := ma.align &&& (~~~(64 : U32))
  have hw32 : ∀ (p : OdinSlice U8) (v : U32),
      write_uleb32 fuel (some p) v = Result.ok (some (p ++ encodeUleb32 v)) := fun p v => by
    rw [core_write_uleb32_eq, core_encodeUleb32_eq]
    exact (TinyQueryVerified.Stage32WasmShakeLebProof.write_uleb32_exact_and_len fuel (by omega) p v).1
  have hw64 : ∀ (p : OdinSlice U8) (v : U64),
      write_uleb64 fuel (some p) v = Result.ok (some (p ++ encodeUleb64 v)) := fun p v => by
    rw [core_write_uleb64_eq, core_encodeUleb64_eq]
    exact (TinyQueryVerified.Stage32WasmShakeLebProof.write_uleb64_exact_and_len fuel hfuel p v).1
  by_cases hmi : (ma.mem_idx != (0 : U32)) = true
  · have henc : encodeMemarg ma =
        encodeUleb32 (base_align ||| (64 : U32)) ++ encodeUleb32 ma.mem_idx ++ encodeUleb64 ma.offset := by
      unfold encodeMemarg; simp [hmi, base_align]
    have hcanon : canonMemarg ma = { ma with align := base_align ||| (64 : U32) } := by
      unfold canonMemarg; simp [hmi, base_align]
    have hw : write_memarg fuel (some pre) ma = Result.ok (some (pre ++ encodeMemarg ma)) := by
      unfold write_memarg
      simp only [hmi, ↓reduceIte, hw32, hw64, result_bind_ok, result_pure, henc, base_align]
      simp [Array.append_assoc]
    refine ⟨pre ++ encodeMemarg ma, hw, rfl, ?_⟩
    have hdata1 : pre ++ encodeMemarg ma ++ suf =
        pre ++ encodeUleb32 (base_align ||| (64 : U32)) ++
          (encodeUleb32 ma.mem_idx ++ encodeUleb64 ma.offset ++ suf) := by
      rw [henc]; simp [Array.append_assoc]
    have hdata2 : pre ++ encodeMemarg ma ++ suf =
        (pre ++ encodeUleb32 (base_align ||| (64 : U32))) ++ encodeUleb32 ma.mem_idx ++
          (encodeUleb64 ma.offset ++ suf) := by
      rw [henc]; simp [Array.append_assoc]
    have hdata3 : pre ++ encodeMemarg ma ++ suf =
        (pre ++ encodeUleb32 (base_align ||| (64 : U32)) ++ encodeUleb32 ma.mem_idx) ++
          encodeUleb64 ma.offset ++ suf := by
      rw [henc]; simp [Array.append_assoc]
    have hr1 := core_read_uleb32_roundtrip pre (encodeUleb32 ma.mem_idx ++ encodeUleb64 ma.offset ++ suf)
      (base_align ||| (64 : U32)) (by rw [← hdata1]; exact hsize)
    have hr2 := core_read_uleb32_roundtrip (pre ++ encodeUleb32 (base_align ||| (64 : U32)))
      (encodeUleb64 ma.offset ++ suf) ma.mem_idx (by rw [← hdata2]; exact hsize)
    have hr3 := core_read_uleb64_roundtrip
      (pre ++ encodeUleb32 (base_align ||| (64 : U32)) ++ encodeUleb32 ma.mem_idx)
      suf ma.offset (by rw [← hdata3]; exact hsize)
    rw [← hdata1] at hr1
    rw [← hdata2, Array.size_append] at hr2
    rw [← hdata3, Array.size_append, Array.size_append] at hr3
    have hflag : (((base_align ||| (64 : U32)) &&& (64 : U32)) != (0 : U32)) = true := by
      apply bne_iff_ne.mpr
      intro hc
      have hbit := congrArg (fun x : U32 => x.toBitVec.getLsbD 6) hc
      simp only [UInt32.toBitVec_and, UInt32.toBitVec_or, BitVec.getLsbD_and, BitVec.getLsbD_or] at hbit
      have h64 : ((64 : U32).toBitVec.getLsbD 6) = true := by decide
      have h0 : ((0 : U32).toBitVec.getLsbD 6) = false := by decide
      rw [h64, h0] at hbit
      simp at hbit
    unfold read_memarg
    simp only [hr1, hr2, hr3, hflag, result_bind_ok, result_pure, beq_self_eq_true, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, hcanon]
    have hsz : pre.size + (encodeUleb32 (base_align ||| (64 : U32))).size +
        (encodeUleb32 ma.mem_idx).size + (encodeUleb64 ma.offset).size =
        pre.size + (encodeMemarg ma).size := by
      rw [henc]; simp; omega
    rw [hsz]
  · have hmi0 : ma.mem_idx = (0 : U32) := by
      cases h : (ma.mem_idx == (0 : U32))
      · exfalso; apply hmi; simp [bne, h]
      · exact beq_iff_eq.mp h
    have henc : encodeMemarg ma = encodeUleb32 base_align ++ encodeUleb64 ma.offset := by
      unfold encodeMemarg; simp [hmi, base_align]
    have hcanon : canonMemarg ma = { ma with align := base_align } := by
      unfold canonMemarg; simp [hmi, base_align]
    have hw : write_memarg fuel (some pre) ma = Result.ok (some (pre ++ encodeMemarg ma)) := by
      unfold write_memarg
      simp only [hmi, Bool.false_eq_true, ↓reduceIte, hw32, hw64, result_bind_ok, result_pure, henc, base_align]
      simp [Array.append_assoc]
    refine ⟨pre ++ encodeMemarg ma, hw, rfl, ?_⟩
    have hdata1 : pre ++ encodeMemarg ma ++ suf =
        pre ++ encodeUleb32 base_align ++ (encodeUleb64 ma.offset ++ suf) := by
      rw [henc]; simp [Array.append_assoc]
    have hdata2 : pre ++ encodeMemarg ma ++ suf =
        (pre ++ encodeUleb32 base_align) ++ encodeUleb64 ma.offset ++ suf := by
      rw [henc]; simp [Array.append_assoc]
    have hr1 := core_read_uleb32_roundtrip pre (encodeUleb64 ma.offset ++ suf) base_align
      (by rw [← hdata1]; exact hsize)
    have hr2 := core_read_uleb64_roundtrip (pre ++ encodeUleb32 base_align) suf ma.offset
      (by rw [← hdata2]; exact hsize)
    rw [← hdata1] at hr1
    rw [← hdata2, Array.size_append] at hr2
    have hflag : ((base_align &&& (64 : U32)) != (0 : U32)) = false := by
      have h0 : base_align &&& (64 : U32) = (0 : U32) := by
        apply UInt32.toBitVec_inj.mp
        dsimp only [base_align]
        simp only [UInt32.toBitVec_and, UInt32.toBitVec_not]
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_not]
        cases (ma.align.toBitVec.getLsbD j) <;> cases ((64 : U32).toBitVec.getLsbD j) <;> simp
      simp [h0]
    unfold read_memarg
    simp only [hr1, hr2, hflag, result_bind_ok, result_pure, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, hcanon]
    have hsz : pre.size + (encodeUleb32 base_align).size + (encodeUleb64 ma.offset).size =
        pre.size + (encodeMemarg ma).size := by
      rw [henc]; simp; omega
    rw [hsz]
    simp [hmi0]

/-- Theorem 6 (`bytecode.odin:skip_memarg`): universal UB-freedom & valid-reader preservation
    of both `read_memarg` and `skip_memarg`, plus exact error-code and cursor agreement on
    every input (including invalid/nil readers). -/
theorem skip_memarg_agrees_with_read_memarg :
    (∀ (r : Option Reader) (ma : Memarg) (err : Error) (r' : Option Reader),
      read_memarg r = Result.ok ((ma, err), r') →
      skip_memarg r = Result.ok (err, r')) ∧
    (∀ (r : Option Reader) (m : String),
      read_memarg r = Result.ub m →
      skip_memarg r = Result.ub m) ∧
    (∀ (r : Reader), validReader r →
      ∃ ma : Memarg, ∃ err : Error, ∃ r' : Reader,
        read_memarg (some r) = Result.ok ((ma, err), some r') ∧
        skip_memarg (some r) = Result.ok (err, some r') ∧
        validReader r') := by
  refine ⟨?_, ?_, ?_⟩
  · intro r ma err r' h
    unfold skip_memarg; simp [h, result_bind_ok, result_pure]
  · intro r m h
    unfold skip_memarg; simp [h]; rfl
  · intro r hv
    have hskip : ∀ {ma err r'}, read_memarg (some r) = Result.ok ((ma, err), some r') →
        skip_memarg (some r) = Result.ok (err, some r') := fun h => by
      unfold skip_memarg; simp [h, result_bind_ok, result_pure]
    obtain ⟨align, err, r1, hr1, hvr1⟩ := core_read_uleb32_ub_free r hv
    by_cases he1 : (err != Error.None) = true
    · have hrm : read_memarg (some r) = Result.ok (({}, err), some r1) := by
        unfold read_memarg; simp only [hr1, result_bind_ok, he1, ↓reduceIte, result_pure]
      exact ⟨{}, err, r1, hrm, hskip hrm, hvr1⟩
    · by_cases hfl : ((align &&& (64 : U32)) != (0 : U32)) = true
      · obtain ⟨mi, merr, r2, hr2, hvr2⟩ := core_read_uleb32_ub_free r1 hvr1
        by_cases he2 : (merr != Error.None) = true
        · have hrm : read_memarg (some r) = Result.ok (({ align := align }, merr), some r2) := by
            unfold read_memarg; simp only [hr1, he1, Bool.false_eq_true, ↓reduceIte, hfl, hr2, he2, result_bind_ok, result_pure]
          exact ⟨{ align := align }, merr, r2, hrm, hskip hrm, hvr2⟩
        · obtain ⟨off, oerr, r3, hr3, hvr3⟩ := core_read_uleb64_ub_free r2 hvr2
          by_cases he3 : (oerr != Error.None) = true
          · have hrm : read_memarg (some r) = Result.ok (({ align := align, mem_idx := mi }, oerr), some r3) := by
              unfold read_memarg; simp only [hr1, he1, Bool.false_eq_true, ↓reduceIte, hfl, hr2, he2, hr3, he3, result_bind_ok, result_pure]
            exact ⟨{ align := align, mem_idx := mi }, oerr, r3, hrm, hskip hrm, hvr3⟩
          · have hrm : read_memarg (some r) = Result.ok (({ align := align, mem_idx := mi, offset := off }, Error.None), some r3) := by
              unfold read_memarg; simp only [hr1, he1, Bool.false_eq_true, ↓reduceIte, hfl, hr2, he2, hr3, he3, result_bind_ok, result_pure]
            exact ⟨{ align := align, mem_idx := mi, offset := off }, Error.None, r3, hrm, hskip hrm, hvr3⟩
      · obtain ⟨off, oerr, r3, hr3, hvr3⟩ := core_read_uleb64_ub_free r1 hvr1
        by_cases he3 : (oerr != Error.None) = true
        · have hrm : read_memarg (some r) = Result.ok (({ align := align }, oerr), some r3) := by
            unfold read_memarg; simp only [hr1, he1, Bool.false_eq_true, ↓reduceIte, hfl, hr3, he3, result_bind_ok, result_pure]
          exact ⟨{ align := align }, oerr, r3, hrm, hskip hrm, hvr3⟩
        · have hrm : read_memarg (some r) = Result.ok (({ align := align, offset := off }, Error.None), some r3) := by
            unfold read_memarg; simp only [hr1, he1, Bool.false_eq_true, ↓reduceIte, hfl, hr3, he3, result_bind_ok, result_pure]
          exact ⟨{ align := align, offset := off }, Error.None, r3, hrm, hskip hrm, hvr3⟩

/-! ### Theorem 7: Valtype skipping & slicing (`bytecode.odin:skip_valtype`, `module.odin:read_valtype_slice`) -/

/-- Theorem 7 (`skip_valtype` & `read_valtype_slice`): universal UB-freedom on valid readers,
    exact 1-byte decoding for non-typed-ref valtypes (`b ∉ {0x63, 0x64}`), exact multi-byte
    decoding for GC typed-reference valtypes (`0x63`/`0x64` + any valid `sleb33` heaptype),
    exact cursor agreement between `skip_valtype` and `read_valtype_slice`, and EOF fail-closed. -/
theorem skip_valtype_and_read_valtype_slice_exact :
    (∀ r : Reader, validReader r →
      ∃ err : Error, ∃ s : OdinSlice U8, ∃ r' : Reader,
        skip_valtype (some r) = Result.ok (err, some r') ∧
        read_valtype_slice (some r) = Result.ok ((s, err), some r') ∧
        validReader r') ∧
    (∀ (pre suf : OdinSlice U8) (b : U8),
      b ≠ (99 : U8) → b ≠ (100 : U8) →
      ((pre ++ #[b] ++ suf).size : Int) ≤ i64MaxInt →
      skip_valtype (some { data := pre ++ #[b] ++ suf, pos := Int64.ofInt (pre.size : Int) }) =
        Result.ok (Error.None,
          some { data := pre ++ #[b] ++ suf, pos := Int64.ofInt ((pre.size + 1 : Nat) : Int) }) ∧
      read_valtype_slice (some { data := pre ++ #[b] ++ suf, pos := Int64.ofInt (pre.size : Int) }) =
        Result.ok ((#[b], Error.None),
          some { data := pre ++ #[b] ++ suf, pos := Int64.ofInt ((pre.size + 1 : Nat) : Int) })) ∧
    (∀ (pre suf : OdinSlice U8) (b : U8) (ht : I64),
      (b = (99 : U8) ∨ b = (100 : U8)) → isValidS33 ht →
      ((pre ++ (#[b] ++ encodeSleb33 ht) ++ suf).size : Int) ≤ i64MaxInt →
      skip_valtype (some { data := pre ++ (#[b] ++ encodeSleb33 ht) ++ suf,
                           pos := Int64.ofInt (pre.size : Int) }) =
        Result.ok (Error.None,
          some { data := pre ++ (#[b] ++ encodeSleb33 ht) ++ suf,
                 pos := Int64.ofInt ((pre.size + 1 + (encodeSleb33 ht).size : Nat) : Int) }) ∧
      read_valtype_slice (some { data := pre ++ (#[b] ++ encodeSleb33 ht) ++ suf,
                                 pos := Int64.ofInt (pre.size : Int) }) =
        Result.ok ((#[b] ++ encodeSleb33 ht, Error.None),
          some { data := pre ++ (#[b] ++ encodeSleb33 ht) ++ suf,
                 pos := Int64.ofInt ((pre.size + 1 + (encodeSleb33 ht).size : Nat) : Int) })) ∧
    (skip_valtype (some { data := #[], pos := (0 : I64) }) =
      Result.ok (Error.Unexpected_EOF, some { data := #[], pos := (0 : I64) }) ∧
     read_valtype_slice (some { data := #[], pos := (0 : I64) }) =
      Result.ok ((#[], Error.Unexpected_EOF), some { data := #[], pos := (0 : I64) })) := by
  refine ⟨?_, ?_, ?_, ⟨by decide, by decide⟩⟩
  · intro r hv
    obtain ⟨b, err, r1, hrb, hvr1, hd1, hp1⟩ := core_read_byte_ub_free r hv
    unfold skip_valtype read_valtype_slice
    simp only [derefMut_some, hrb, result_bind_ok]
    by_cases he : (err != Error.None) = true
    · exact ⟨err, #[], r1, by simp [he, result_pure], by simp [he, result_pure], hvr1⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      by_cases href : ((b == (99 : U8)) || (b == (100 : U8))) = true
      · simp only [href, ↓reduceIte]
        obtain ⟨_, err2, r2, hrs, hvr2, hd2, hp2⟩ := core_read_sleb33_ub_free r1 hvr1
        simp only [hrs, result_bind_ok]
        by_cases he2 : (err2 != Error.None) = true
        · exact ⟨err2, #[], r2, by simp [result_pure], by simp [he2, result_pure], hvr2⟩
        · have he2eq : err2 = Error.None := by
            cases err2 <;> first | rfl | (exfalso; apply he2; decide)
          have hsub := sliceSub_eq (s := r2.data) (lo := r.pos) (hi := r2.pos)
            hv.2.1 (Int.le_trans hp1 hp2) (by have ⟨_, h0, hle⟩ := hvr2; omega)
          exact ⟨Error.None, r2.data.extract r.pos.toInt.toNat r2.pos.toInt.toNat, r2,
            by simp [he2eq, result_pure],
            by simp [he2, derefMut_some, hsub, result_bind_ok, result_pure], hvr2⟩
      · have hsub := sliceSub_eq (s := r1.data) (lo := r.pos) (hi := r1.pos)
          hv.2.1 hp1 (by have ⟨_, h0, hle⟩ := hvr1; omega)
        exact ⟨Error.None, r1.data.extract r.pos.toInt.toNat r1.pos.toInt.toNat, r1,
          by simp [href, result_pure],
          by simp [href, derefMut_some, hsub, result_bind_ok, result_pure], hvr1⟩
  · intro pre suf b h99 h100 hsize
    have hrb := core_read_byte_at pre b suf hsize
    have hnotref : ((b == (99 : U8)) || (b == (100 : U8))) = false := by
      simp [beq_false_of_ne h99, beq_false_of_ne h100]
    have hpre : (Int64.ofInt (pre.size : Int)).toInt = (pre.size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by simp at hsize; unfold i64MaxInt at hsize; omega)
    have hpre1 : (Int64.ofInt ((pre.size + 1 : Nat) : Int)).toInt = ((pre.size + 1 : Nat) : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by simp at hsize; unfold i64MaxInt at hsize; omega)
    have hsub := sliceSub_eq (s := pre ++ #[b] ++ suf)
      (lo := Int64.ofInt (pre.size : Int)) (hi := Int64.ofInt ((pre.size + 1 : Nat) : Int))
      (by rw [hpre]; omega) (by rw [hpre, hpre1]; omega) (by rw [hpre1]; simp)
    have hext : (pre ++ #[b] ++ suf).extract (Int64.ofInt (pre.size : Int)).toInt.toNat
        (Int64.ofInt ((pre.size + 1 : Nat) : Int)).toInt.toNat = #[b] := by
      rw [hpre, hpre1]
      have hstart : (pre.size : Int).toNat = pre.size := by omega
      have hend : ((pre.size + 1 : Nat) : Int).toNat = pre.size + (#[b] : OdinSlice U8).size := by simp
      rw [hstart, hend]
      exact array_extract_middle pre #[b] suf
    constructor
    · unfold skip_valtype
      simp only [hrb, result_bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hnotref, result_pure]
    · unfold read_valtype_slice
      simp only [derefMut_some, hrb, result_bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        hnotref, hsub, hext, result_pure]
  · intro pre suf b ht hbrep hht hsize
    have hdata1 : pre ++ (#[b] ++ encodeSleb33 ht) ++ suf = pre ++ #[b] ++ (encodeSleb33 ht ++ suf) := by
      simp [Array.append_assoc]
    have hdata2 : pre ++ (#[b] ++ encodeSleb33 ht) ++ suf = (pre ++ #[b]) ++ encodeSleb33 ht ++ suf := by
      simp [Array.append_assoc]
    have hrb := core_read_byte_at pre b (encodeSleb33 ht ++ suf) (by rw [← hdata1]; exact hsize)
    have hrs := core_read_sleb33_roundtrip (pre ++ #[b]) suf ht hht (by rw [← hdata2]; exact hsize)
    rw [← hdata1] at hrb
    rw [← hdata2, Array.size_append] at hrs
    have hsz1 : (#[b] : OdinSlice U8).size = 1 := rfl
    rw [hsz1] at hrs
    have href : ((b == (99 : U8)) || (b == (100 : U8))) = true := by
      rcases hbrep with rfl | rfl <;> decide
    have hpre : (Int64.ofInt (pre.size : Int)).toInt = (pre.size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by simp at hsize; unfold i64MaxInt at hsize; omega)
    have hpre2 : (Int64.ofInt ((pre.size + 1 + (encodeSleb33 ht).size : Nat) : Int)).toInt =
        ((pre.size + 1 + (encodeSleb33 ht).size : Nat) : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by simp at hsize; unfold i64MaxInt at hsize; omega)
    have hsub := sliceSub_eq (s := pre ++ (#[b] ++ encodeSleb33 ht) ++ suf)
      (lo := Int64.ofInt (pre.size : Int))
      (hi := Int64.ofInt ((pre.size + 1 + (encodeSleb33 ht).size : Nat) : Int))
      (by rw [hpre]; omega) (by rw [hpre, hpre2]; omega) (by rw [hpre2]; simp; omega)
    have hext : (pre ++ (#[b] ++ encodeSleb33 ht) ++ suf).extract
        (Int64.ofInt (pre.size : Int)).toInt.toNat
        (Int64.ofInt ((pre.size + 1 + (encodeSleb33 ht).size : Nat) : Int)).toInt.toNat =
        #[b] ++ encodeSleb33 ht := by
      rw [hpre, hpre2]
      have hsz_b : (#[b] ++ encodeSleb33 ht).size = 1 + (encodeSleb33 ht).size := by simp
      have heq_end : ((pre.size + 1 + (encodeSleb33 ht).size : Nat) : Int).toNat =
          pre.size + (#[b] ++ encodeSleb33 ht).size := by rw [hsz_b]; omega
      have heq_start : ((pre.size : Int)).toNat = pre.size := by omega
      rw [heq_start, heq_end]
      exact array_extract_middle pre (#[b] ++ encodeSleb33 ht) suf
    constructor
    · unfold skip_valtype
      simp only [hrb, hrs, href, result_bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, result_pure]
    · unfold read_valtype_slice
      simp only [derefMut_some, hrb, hrs, href, result_bind_ok, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte, hsub, hext, result_pure]

/-! ### Theorem 8: `read_limits` exact decoding + universal spec validation (FIXED in `module.odin`) -/

/-- Theorem 8 (`module.odin:read_limits` — FIXED):
    1. Universal UB-freedom & valid-reader preservation on all valid readers, PLUS universal
       error-zeroing (`err ≠ .None → (0, 0, 0, false, err)` on ALL error paths including `is64`)
       AND universal success invariants (`flags < 8`, shared implies `has_max`, `has_max → min ≤ max`).
    2. Universal rejection (`Invalid_Limits`) of invalid flags (`flags & ~7 ≠ 0`) AND shared
       memory without `max` (`(flags & 2) ≠ 0 ∧ (flags & 1) = 0`, i.e. `0x02` and `0x06`).
    3. Universal 32-bit and 64-bit `has_max` decoding: accepts iff `min ≤ max`, rejects `min > max`
       with zeroed `(0, 0, 0, false, .Invalid_Limits)`.
    4. Concrete confirmation on all 4 previously-buggy inputs. -/
theorem read_limits_exact_and_validated_fixed :
    (∀ r : Reader, validReader r →
      ∃ flags : U8, ∃ mn mx : U64, ∃ hm : Bool, ∃ err : Error, ∃ r' : Reader,
        read_limits (some r) = Result.ok ((flags, mn, mx, hm, err), some r') ∧
        validReader r' ∧
        (err ≠ Error.None → flags = (0 : U8) ∧ mn = (0 : U64) ∧ mx = (0 : U64) ∧ hm = false) ∧
        (err = Error.None →
          (flags &&& (~~~(7 : U8))) = (0 : U8) ∧
          ((flags &&& (2 : U8)) ≠ (0 : U8) → (flags &&& (1 : U8)) ≠ (0 : U8)) ∧
          hm = ((flags &&& (1 : U8)) != (0 : U8)) ∧
          (hm = true → mn ≤ mx))) ∧
    (∀ (flags : U8) (suf : OdinSlice U8),
      ((flags &&& (~~~(7 : U8))) ≠ (0 : U8) ∨
       ((flags &&& (2 : U8)) ≠ (0 : U8) ∧ (flags &&& (1 : U8)) = (0 : U8))) →
      ((#[flags] ++ suf).size : Int) ≤ i64MaxInt →
      read_limits (some { data := #[flags] ++ suf, pos := (0 : I64) }) =
        Result.ok (((0 : U8), (0 : U64), (0 : U64), false, Error.Invalid_Limits),
          some { data := #[flags] ++ suf, pos := (1 : I64) })) ∧
    (∀ (flags : U8) (mn32 mx32 : U32) (suf : OdinSlice U8),
      flags.toNat < 4 → (flags &&& (1 : U8)) ≠ (0 : U8) →
      ((#[flags] ++ encodeUleb32 mn32 ++ encodeUleb32 mx32 ++ suf).size : Int) ≤ i64MaxInt →
      (mn32 ≤ mx32 →
        read_limits (some { data := #[flags] ++ encodeUleb32 mn32 ++ encodeUleb32 mx32 ++ suf, pos := (0 : I64) }) =
          Result.ok ((flags, u32ToU64 mn32, u32ToU64 mx32, true, Error.None),
            some { data := #[flags] ++ encodeUleb32 mn32 ++ encodeUleb32 mx32 ++ suf,
                   pos := Int64.ofInt ((1 + (encodeUleb32 mn32).size + (encodeUleb32 mx32).size : Nat) : Int) })) ∧
      (mx32 < mn32 →
        read_limits (some { data := #[flags] ++ encodeUleb32 mn32 ++ encodeUleb32 mx32 ++ suf, pos := (0 : I64) }) =
          Result.ok (((0 : U8), (0 : U64), (0 : U64), false, Error.Invalid_Limits),
            some { data := #[flags] ++ encodeUleb32 mn32 ++ encodeUleb32 mx32 ++ suf,
                   pos := Int64.ofInt ((1 + (encodeUleb32 mn32).size + (encodeUleb32 mx32).size : Nat) : Int) }))) ∧
    (∀ (flags : U8) (mn64 mx64 : U64) (suf : OdinSlice U8),
      4 ≤ flags.toNat → flags.toNat < 8 → (flags &&& (1 : U8)) ≠ (0 : U8) →
      ((#[flags] ++ encodeUleb64 mn64 ++ encodeUleb64 mx64 ++ suf).size : Int) ≤ i64MaxInt →
      (mn64 ≤ mx64 →
        read_limits (some { data := #[flags] ++ encodeUleb64 mn64 ++ encodeUleb64 mx64 ++ suf, pos := (0 : I64) }) =
          Result.ok ((flags, mn64, mx64, true, Error.None),
            some { data := #[flags] ++ encodeUleb64 mn64 ++ encodeUleb64 mx64 ++ suf,
                   pos := Int64.ofInt ((1 + (encodeUleb64 mn64).size + (encodeUleb64 mx64).size : Nat) : Int) })) ∧
      (mx64 < mn64 →
        read_limits (some { data := #[flags] ++ encodeUleb64 mn64 ++ encodeUleb64 mx64 ++ suf, pos := (0 : I64) }) =
          Result.ok (((0 : U8), (0 : U64), (0 : U64), false, Error.Invalid_Limits),
            some { data := #[flags] ++ encodeUleb64 mn64 ++ encodeUleb64 mx64 ++ suf,
                   pos := Int64.ofInt ((1 + (encodeUleb64 mn64).size + (encodeUleb64 mx64).size : Nat) : Int) }))) ∧
    -- All 4 previously-buggy cases now return zeroed error tuples:
    (read_limits (some { data := #[(1 : U8), (10 : U8), (5 : U8)], pos := (0 : I64) }) =
      Result.ok (((0 : U8), (0 : U64), (0 : U64), false, Error.Invalid_Limits),
        some { data := #[(1 : U8), (10 : U8), (5 : U8)], pos := (3 : I64) }) ∧
     read_limits (some { data := #[(2 : U8), (1 : U8)], pos := (0 : I64) }) =
      Result.ok (((0 : U8), (0 : U64), (0 : U64), false, Error.Invalid_Limits),
        some { data := #[(2 : U8), (1 : U8)], pos := (1 : I64) }) ∧
     read_limits (some { data := #[(5 : U8), (7 : U8)], pos := (0 : I64) }) =
      Result.ok (((0 : U8), (0 : U64), (0 : U64), false, Error.Unexpected_EOF),
        some { data := #[(5 : U8), (7 : U8)], pos := (2 : I64) }) ∧
     read_limits (some { data := #[(1 : U8), (7 : U8)], pos := (0 : I64) }) =
      Result.ok (((0 : U8), (0 : U64), (0 : U64), false, Error.Unexpected_EOF),
        some { data := #[(1 : U8), (7 : U8)], pos := (2 : I64) })) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨by decide, by decide, by decide, by decide⟩⟩
  · intro r hv
    obtain ⟨fl, err, r1, hrb, hvr1, _, _⟩ := core_read_byte_ub_free r hv
    unfold read_limits
    simp only [hrb, result_bind_ok]
    by_cases he : (err != Error.None) = true
    · have hne : err ≠ Error.None := bne_iff_ne.mp he
      exact ⟨0, 0, 0, false, err, r1, by simp only [he, ↓reduceIte, result_pure], hvr1,
        fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hc => absurd hc hne⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      by_cases hinv : (((fl &&& (~~~(7 : U8))) != (0 : U8)) ||
          (((fl &&& (2 : U8)) != (0 : U8)) && ((fl &&& (1 : U8)) == (0 : U8)))) = true
      · exact ⟨0, 0, 0, false, Error.Invalid_Limits, r1,
          by simp only [hinv, ↓reduceIte, result_pure], hvr1,
          fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hc => by cases hc⟩
      · have hinvF : (((fl &&& (~~~(7 : U8))) != (0 : U8)) ||
            (((fl &&& (2 : U8)) != (0 : U8)) && ((fl &&& (1 : U8)) == (0 : U8)))) = false :=
          Bool.eq_false_iff.mpr hinv
        have hfl7 : (fl &&& (~~~(7 : U8))) = (0 : U8) := by
          have h1 : ((fl &&& (~~~(7 : U8))) != (0 : U8)) = false := by
            cases hb : ((fl &&& (~~~(7 : U8))) != (0 : U8))
            · rfl
            · rw [hb] at hinvF; simp at hinvF
          by_cases hc : (fl &&& (~~~(7 : U8))) = (0 : U8)
          · exact hc
          · have := bne_iff_ne.mpr hc
            rw [this] at h1; cases h1
        have hshared : (fl &&& (2 : U8)) ≠ (0 : U8) → (fl &&& (1 : U8)) ≠ (0 : U8) := by
          intro h2 h1
          have h2t : ((fl &&& (2 : U8)) != (0 : U8)) = true := bne_iff_ne.mpr h2
          have h1t : ((fl &&& (1 : U8)) == (0 : U8)) = true := beq_iff_eq.mpr h1
          simp [h2t, h1t] at hinvF
        simp only [hinv, Bool.false_eq_true, ↓reduceIte]
        by_cases h64 : ((fl &&& (4 : U8)) != (0 : U8)) = true
        · simp only [h64, ↓reduceIte]
          obtain ⟨mn, e1, r2, hr2, hvr2⟩ := core_read_uleb64_ub_free r1 hvr1
          simp only [hr2, result_bind_ok]
          by_cases he1 : (e1 != Error.None) = true
          · exact ⟨0, 0, 0, false, e1, r2, by simp only [he1, ↓reduceIte, result_pure], hvr2,
              fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hc => absurd hc (bne_iff_ne.mp he1)⟩
          · simp only [he1, Bool.false_eq_true, ↓reduceIte]
            by_cases hm : ((fl &&& (1 : U8)) != (0 : U8)) = true
            · simp only [hm, ↓reduceIte]
              obtain ⟨mx, e2, r3, hr3, hvr3⟩ := core_read_uleb64_ub_free r2 hvr2
              simp only [hr3, result_bind_ok]
              by_cases he2 : (e2 != Error.None) = true
              · exact ⟨0, 0, 0, false, e2, r3, by simp only [he2, ↓reduceIte, result_pure], hvr3,
                  fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hc => absurd hc (bne_iff_ne.mp he2)⟩
              · simp only [he2, Bool.false_eq_true, ↓reduceIte]
                by_cases hgt : mn > mx
                · exact ⟨0, 0, 0, false, Error.Invalid_Limits, r3,
                    by simp [hgt, result_pure], hvr3,
                    fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hc => by cases hc⟩
                · have hle : mn ≤ mx := UInt64.le_iff_toNat_le.mpr (by
                    have : ¬ (mx.toNat < mn.toNat) := fun hc => hgt (UInt64.lt_iff_toNat_lt.mpr hc)
                    omega)
                  exact ⟨fl, mn, mx, true, Error.None, r3,
                    by simp [hgt, result_pure], hvr3,
                    fun hc => absurd rfl hc, fun _ => ⟨hfl7, hshared, hm.symm, fun _ => hle⟩⟩
            · have hmF : ((fl &&& (1 : U8)) != (0 : U8)) = false := Bool.eq_false_iff.mpr hm
              exact ⟨fl, mn, 0, false, Error.None, r2,
                by simp only [hm, Bool.false_eq_true, ↓reduceIte, Bool.false_and, result_pure], hvr2,
                fun hc => absurd rfl hc, fun _ => ⟨hfl7, hshared, hmF.symm, fun hc => by cases hc⟩⟩
        · simp only [h64, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨mn32, e1, r2, hr2, hvr2⟩ := core_read_uleb32_ub_free r1 hvr1
          simp only [hr2, result_bind_ok]
          by_cases he1 : (e1 != Error.None) = true
          · exact ⟨0, 0, 0, false, e1, r2, by simp only [he1, ↓reduceIte, result_pure], hvr2,
              fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hc => absurd hc (bne_iff_ne.mp he1)⟩
          · simp only [he1, Bool.false_eq_true, ↓reduceIte]
            by_cases hm : ((fl &&& (1 : U8)) != (0 : U8)) = true
            · simp only [hm, ↓reduceIte]
              obtain ⟨mx32, e2, r3, hr3, hvr3⟩ := core_read_uleb32_ub_free r2 hvr2
              simp only [hr3, result_bind_ok]
              by_cases he2 : (e2 != Error.None) = true
              · exact ⟨0, 0, 0, false, e2, r3, by simp only [he2, ↓reduceIte, result_pure], hvr3,
                  fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hc => absurd hc (bne_iff_ne.mp he2)⟩
              · simp only [he2, Bool.false_eq_true, ↓reduceIte]
                by_cases hgt : u32ToU64 mn32 > u32ToU64 mx32
                · exact ⟨0, 0, 0, false, Error.Invalid_Limits, r3,
                    by simp [hgt, result_pure], hvr3,
                    fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun hc => by cases hc⟩
                · have hle : u32ToU64 mn32 ≤ u32ToU64 mx32 := UInt64.le_iff_toNat_le.mpr (by
                    have : ¬ ((u32ToU64 mx32).toNat < (u32ToU64 mn32).toNat) :=
                      fun hc => hgt (UInt64.lt_iff_toNat_lt.mpr hc)
                    omega)
                  exact ⟨fl, u32ToU64 mn32, u32ToU64 mx32, true, Error.None, r3,
                    by simp [hgt, result_pure], hvr3,
                    fun hc => absurd rfl hc, fun _ => ⟨hfl7, hshared, hm.symm, fun _ => hle⟩⟩
            · have hmF : ((fl &&& (1 : U8)) != (0 : U8)) = false := Bool.eq_false_iff.mpr hm
              exact ⟨fl, u32ToU64 mn32, 0, false, Error.None, r2,
                by simp only [hm, Bool.false_eq_true, ↓reduceIte, Bool.false_and, result_pure], hvr2,
                fun hc => absurd rfl hc, fun _ => ⟨hfl7, hshared, hmF.symm, fun hc => by cases hc⟩⟩
  · intro flags suf hbad hsize
    have hrb := core_read_byte_at #[] flags suf (by simpa using hsize)
    simp only [Array.empty_append, Array.size_empty, Nat.zero_add,
      show Int64.ofInt ((0 : Nat) : Int) = (0 : I64) from rfl,
      show Int64.ofInt ((1 : Nat) : Int) = (1 : I64) from rfl] at hrb
    have hinv : (((flags &&& (~~~(7 : U8))) != (0 : U8)) ||
        (((flags &&& (2 : U8)) != (0 : U8)) && ((flags &&& (1 : U8)) == (0 : U8)))) = true := by
      rcases hbad with h7 | ⟨h2, h1⟩
      · have h7t : ((flags &&& (~~~(7 : U8))) != (0 : U8)) = true := bne_iff_ne.mpr h7
        rw [h7t]; rfl
      · have h2t : ((flags &&& (2 : U8)) != (0 : U8)) = true := bne_iff_ne.mpr h2
        have h1t : ((flags &&& (1 : U8)) == (0 : U8)) = true := beq_iff_eq.mpr h1
        rw [h2t, h1t]; simp
    unfold read_limits
    simp only [hrb, hinv, result_bind_ok, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, result_pure]
  · intro flags mn32 mx32 suf hlt4 hhm hsize
    have hdata0 : #[flags] ++ encodeUleb32 mn32 ++ encodeUleb32 mx32 ++ suf =
        #[] ++ #[flags] ++ (encodeUleb32 mn32 ++ encodeUleb32 mx32 ++ suf) := by simp [Array.append_assoc]
    have hdata1 : #[flags] ++ encodeUleb32 mn32 ++ encodeUleb32 mx32 ++ suf =
        #[flags] ++ encodeUleb32 mn32 ++ (encodeUleb32 mx32 ++ suf) := by simp [Array.append_assoc]
    have hrb := core_read_byte_at #[] flags (encodeUleb32 mn32 ++ encodeUleb32 mx32 ++ suf)
      (by rw [← hdata0]; exact hsize)
    have hr1 := core_read_uleb32_roundtrip #[flags] (encodeUleb32 mx32 ++ suf) mn32
      (by rw [← hdata1]; exact hsize)
    have hr2 := core_read_uleb32_roundtrip (#[flags] ++ encodeUleb32 mn32) suf mx32 hsize
    rw [← hdata0] at hrb
    rw [← hdata1] at hr1
    simp only [Array.size_empty, Nat.zero_add, Array.size_append,
      show Int64.ofInt ((0 : Nat) : Int) = (0 : I64) from rfl] at hrb hr1 hr2
    have hsz1 : (#[flags] : OdinSlice U8).size = 1 := rfl
    rw [hsz1] at hr1 hr2
    have hcases : flags = 1 ∨ flags = 3 := by
      have h4 : flags.toNat = 0 ∨ flags.toNat = 1 ∨ flags.toNat = 2 ∨ flags.toNat = 3 := by omega
      rcases h4 with h | h | h | h
      · exfalso; apply hhm; have hf : flags = (0 : U8) := UInt8.toNat_inj.mp h; rw [hf]; decide
      · exact Or.inl (UInt8.toNat_inj.mp h)
      · exfalso; apply hhm; have hf : flags = (2 : U8) := UInt8.toNat_inj.mp h; rw [hf]; decide
      · exact Or.inr (UInt8.toNat_inj.mp h)
    have hfl_ok : (((flags &&& (~~~(7 : U8))) != (0 : U8)) ||
        (((flags &&& (2 : U8)) != (0 : U8)) && ((flags &&& (1 : U8)) == (0 : U8)))) = false := by
      rcases hcases with rfl | rfl <;> decide
    have h64 : ((flags &&& (4 : U8)) != (0 : U8)) = false := by
      rcases hcases with rfl | rfl <;> decide
    have hhm' : ((flags &&& (1 : U8)) != (0 : U8)) = true := bne_iff_ne.mpr hhm
    constructor
    · intro hle
      have hnotgt : decide (u32ToU64 mn32 > u32ToU64 mx32) = false := by
        apply decide_eq_false; intro hc
        have h1 := UInt64.lt_iff_toNat_lt.mp hc
        have h2 := UInt32.le_iff_toNat_le.mp hle
        rw [u32ToU64_toNat, u32ToU64_toNat] at h1; omega
      unfold read_limits
      simp only [hrb, hr1, hr2, hfl_ok, h64, hhm', hnotgt, result_bind_ok, bne_self_eq_false,
        Bool.false_eq_true, Bool.true_and, ↓reduceIte, result_pure]
    · intro hgt
      have hgt' : decide (u32ToU64 mn32 > u32ToU64 mx32) = true := by
        apply decide_eq_true
        apply UInt64.lt_iff_toNat_lt.mpr
        rw [u32ToU64_toNat, u32ToU64_toNat]
        exact UInt32.lt_iff_toNat_lt.mp hgt
      unfold read_limits
      simp only [hrb, hr1, hr2, hfl_ok, h64, hhm', hgt', result_bind_ok, bne_self_eq_false,
        Bool.false_eq_true, Bool.true_and, ↓reduceIte, result_pure]
  · intro flags mn64 mx64 suf hge4 hlt8 hhm hsize
    have hdata0 : #[flags] ++ encodeUleb64 mn64 ++ encodeUleb64 mx64 ++ suf =
        #[] ++ #[flags] ++ (encodeUleb64 mn64 ++ encodeUleb64 mx64 ++ suf) := by simp [Array.append_assoc]
    have hdata1 : #[flags] ++ encodeUleb64 mn64 ++ encodeUleb64 mx64 ++ suf =
        #[flags] ++ encodeUleb64 mn64 ++ (encodeUleb64 mx64 ++ suf) := by simp [Array.append_assoc]
    have hrb := core_read_byte_at #[] flags (encodeUleb64 mn64 ++ encodeUleb64 mx64 ++ suf)
      (by rw [← hdata0]; exact hsize)
    have hr1 := core_read_uleb64_roundtrip #[flags] (encodeUleb64 mx64 ++ suf) mn64
      (by rw [← hdata1]; exact hsize)
    have hr2 := core_read_uleb64_roundtrip (#[flags] ++ encodeUleb64 mn64) suf mx64 hsize
    rw [← hdata0] at hrb
    rw [← hdata1] at hr1
    simp only [Array.size_empty, Nat.zero_add, Array.size_append,
      show Int64.ofInt ((0 : Nat) : Int) = (0 : I64) from rfl] at hrb hr1 hr2
    have hsz1 : (#[flags] : OdinSlice U8).size = 1 := rfl
    rw [hsz1] at hr1 hr2
    have hcases : flags = 5 ∨ flags = 7 := by
      have h4 : flags.toNat = 4 ∨ flags.toNat = 5 ∨ flags.toNat = 6 ∨ flags.toNat = 7 := by omega
      rcases h4 with h | h | h | h
      · exfalso; apply hhm; have hf : flags = (4 : U8) := UInt8.toNat_inj.mp h; rw [hf]; decide
      · exact Or.inl (UInt8.toNat_inj.mp h)
      · exfalso; apply hhm; have hf : flags = (6 : U8) := UInt8.toNat_inj.mp h; rw [hf]; decide
      · exact Or.inr (UInt8.toNat_inj.mp h)
    have hfl_ok : (((flags &&& (~~~(7 : U8))) != (0 : U8)) ||
        (((flags &&& (2 : U8)) != (0 : U8)) && ((flags &&& (1 : U8)) == (0 : U8)))) = false := by
      rcases hcases with rfl | rfl <;> decide
    have h64 : ((flags &&& (4 : U8)) != (0 : U8)) = true := by
      rcases hcases with rfl | rfl <;> decide
    have hhm' : ((flags &&& (1 : U8)) != (0 : U8)) = true := bne_iff_ne.mpr hhm
    constructor
    · intro hle
      have hnotgt : decide (mn64 > mx64) = false := by
        apply decide_eq_false; intro hc
        have h1 := UInt64.lt_iff_toNat_lt.mp hc
        have h2 := UInt64.le_iff_toNat_le.mp hle
        omega
      unfold read_limits
      simp only [hrb, hr1, hr2, hfl_ok, h64, hhm', hnotgt, result_bind_ok, bne_self_eq_false,
        Bool.false_eq_true, Bool.true_and, ↓reduceIte, result_pure]
    · intro hgt
      have hgt' : decide (mn64 > mx64) = true := decide_eq_true hgt
      unfold read_limits
      simp only [hrb, hr1, hr2, hfl_ok, h64, hhm', hgt', result_bind_ok, bne_self_eq_false,
        Bool.false_eq_true, Bool.true_and, ↓reduceIte, result_pure]

/-! ### Theorem 9: `map_idx` universal UB-freedom & exact fallback (FIXED in `bytecode.odin:64-67`) -/

/-- Theorem 9 (`bytecode.odin:map_idx` — FIXED): universally UB-free across ALL slices
    `m : OdinSlice U32` (with `m.size ≤ i64MaxInt`) and ALL indices `idx : U32`; returns
    `m[idx]` when in bounds and falls back to `idx` when `len(m) == 0 || int(idx) >= len(m)`. -/
theorem map_idx_exact_and_ub_free_fixed :
    (∀ (m : OdinSlice U32) (idx : U32),
      (m.size : Int) ≤ i64MaxInt →
      map_idx m idx = Result.ok (m[idx.toNat]?.getD idx)) ∧
    (∀ (m : OdinSlice U32) (idx : U32),
      (m.size : Int) ≤ i64MaxInt →
      (m.size = 0 ∨ m.size ≤ idx.toNat) →
      map_idx m idx = Result.ok idx) ∧
    (∀ (m : OdinSlice U32) (idx v : U32),
      (m.size : Int) ≤ i64MaxInt → m[idx.toNat]? = some v →
      map_idx m idx = Result.ok v) ∧
    (map_idx #[(10 : U32), (20 : U32)] (2 : U32) = Result.ok (2 : U32)) := by
  have hmain : ∀ (m : OdinSlice U32) (idx : U32),
      (m.size : Int) ≤ i64MaxInt →
      map_idx m idx = Result.ok (m[idx.toNat]?.getD idx) := by
    intro m idx hsize
    unfold map_idx
    have h0 : (0 : I64).toInt = 0 := by decide
    have hlen : (Int64.ofInt (m.size : Int)).toInt = (m.size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
    have hidx : (u32ToI64 idx).toInt = (idx.toNat : Int) := u32ToI64_toInt idx
    simp only [sliceLen_eq hsize, result_bind_ok]
    by_cases hsz0 : m.size = 0
    · have heq0 : (Int64.ofInt (m.size : Int) == (0 : I64)) = true := by rw [hsz0]; decide
      have hnone : m[idx.toNat]? = none := Array.getElem?_eq_none (by omega)
      simp [heq0, hnone, result_pure, result_bind_ok]
    · have hne0 : (Int64.ofInt (m.size : Int) == (0 : I64)) = false :=
        beq_false_of_ne (fun hc => by have := congrArg Int64.toInt hc; rw [hlen, h0] at this; omega)
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, sliceLen_eq hsize, result_bind_ok, result_pure]
      by_cases hlt : idx.toNat < m.size
      · have hnotge : decide (u32ToI64 idx ≥ Int64.ofInt (m.size : Int)) = false := by
          apply decide_eq_false; intro hc
          have := Int64.le_iff_toInt_le.mp hc; rw [hlen, hidx] at this; omega
        simp only [hnotge, Bool.false_eq_true, ↓reduceIte]
        unfold sliceGetU64
        simp only [u32ToU64_toNat, hlt, ↓reduceDIte, Array.getElem?_eq_getElem hlt, Option.getD_some,
          result_bind_ok, result_pure]
      · have hge : decide (u32ToI64 idx ≥ Int64.ofInt (m.size : Int)) = true :=
          decide_eq_true (Int64.le_iff_toInt_le.mpr (by rw [hlen, hidx]; omega))
        have hnone : m[idx.toNat]? = none := Array.getElem?_eq_none (by omega)
        simp [hge, hnone, result_pure]
  refine ⟨hmain, ?_, ?_, by decide⟩
  · intro m idx hsize hfb
    rw [hmain m idx hsize]
    have hnone : m[idx.toNat]? = none := Array.getElem?_eq_none (by rcases hfb with h | h <;> omega)
    simp [hnone]
  · intro m idx v hsize hget
    rw [hmain m idx hsize, hget]; rfl

/-! ### Theorem 10: `adjust_depth` exactness, bounds, and monotonicity (`opt.odin:73-84`) -/

private theorem countRemovedBelowAux_le (fr : OdinSlice Bool) :
    ∀ (rem k : Nat), countRemovedBelowAux fr k rem ≤ rem
  | 0, _ => Nat.le_refl 0
  | rem + 1, k => by
    unfold countRemovedBelowAux
    have ih := countRemovedBelowAux_le fr rem (k + 1)
    by_cases h1 : k < fr.size
    · simp only [h1, ↓reduceIte]
      by_cases h2 : fr.size - 1 - k < fr.size
      · simp only [h2, ↓reduceDIte]
        cases fr[fr.size - 1 - k]'h2 <;> simp <;> omega
      · simp only [h2, ↓reduceDIte]; omega
    · simp only [h1, ↓reduceIte]; omega

private theorem countRemovedBelowAux_add (fr : OdinSlice Bool) :
    ∀ (a b k : Nat),
      countRemovedBelowAux fr k (a + b) =
        countRemovedBelowAux fr k a + countRemovedBelowAux fr (k + a) b
  | 0, b, k => by simp [countRemovedBelowAux]
  | a + 1, b, k => by
    rw [Nat.succ_add]
    simp only [countRemovedBelowAux]
    rw [countRemovedBelowAux_add fr a b (k + 1)]
    have : k + 1 + a = k + (a + 1) := by omega
    rw [this]; omega

private theorem countRemovedBelowAux_zero_of_all_false (fr : OdinSlice Bool)
    (hall : ∀ i : Nat, fr[i]? ≠ some true) :
    ∀ (rem k : Nat), countRemovedBelowAux fr k rem = 0
  | 0, _ => rfl
  | rem + 1, k => by
    unfold countRemovedBelowAux
    rw [countRemovedBelowAux_zero_of_all_false fr hall rem (k + 1)]
    by_cases hlt : k < fr.size
    · simp only [hlt, ↓reduceIte]
      by_cases hidx : fr.size - 1 - k < fr.size
      · simp only [hidx, ↓reduceDIte]
        have hfalse : fr[fr.size - 1 - k]'hidx = false := by
          cases hb : fr[fr.size - 1 - k]'hidx
          · rfl
          · exfalso; apply hall (fr.size - 1 - k)
            rw [Array.getElem?_eq_getElem hidx, hb]
        simp [hfalse]
      · simp [hidx]
    · simp [hlt]

private theorem adjust_depth_loop_eq (fr : OdinSlice Bool) (hsize : (fr.size : Int) ≤ i64MaxInt)
    (d : I64) (hd_lt : d.toInt < 2 ^ 32) :
    ∀ (rem k : Nat) (acc : I64),
      k + rem ≤ d.toInt.toNat →
      0 ≤ acc.toInt →
      acc.toInt ≤ (k : Int) →
      rangeLoopNat (ρ := U32) (k : Int) rem (d, Int64.ofInt (fr.size : Int), acc)
        (fun (k_i : I64) (__bst : I64 × I64 × I64) => do
          let (d', n', rb) := __bst
          let mut removed_below := rb
          let idx := (n' - (1 : I64)) - k_i
          if (← (if idx >= (0 : I64) then (do pure (← sliceGet fr idx)) else pure false)) then
            removed_below := removed_below + (1 : I64)
          return LoopStep.cont (d', n', removed_below)) =
        Result.ok (LoopOut.done
          (d, Int64.ofInt (fr.size : Int),
           Int64.ofInt (acc.toInt + (countRemovedBelowAux fr k rem : Int))))
  | 0, k, acc, _, hacc0, haccle => by
    unfold rangeLoopNat countRemovedBelowAux
    have hacc : Int64.ofInt (acc.toInt + ((0 : Nat) : Int)) = acc := by
      apply Int64.toInt_inj.mp
      rw [show acc.toInt + ((0 : Nat) : Int) = acc.toInt by omega]
      exact i64_ofInt_toInt_of_range (by omega) (by omega)
    simp [hacc]
  | rem + 1, k, acc, hkr, hacc0, haccle => by
    unfold rangeLoopNat countRemovedBelowAux
    have hk_i : (Int64.ofInt (k : Int)).toInt = (k : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by omega)
    have hn_i : (Int64.ofInt (fr.size : Int)).toInt = (fr.size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
    have h1_i : (1 : I64).toInt = 1 := by decide
    have h0_i : (0 : I64).toInt = 0 := by decide
    have hn1_i : (Int64.ofInt (fr.size : Int) - (1 : I64)).toInt = (fr.size : Int) - 1 := by
      rw [i64_sub_toInt_of_range (by rw [hn_i, h1_i]; omega)
        (by rw [hn_i, h1_i]; unfold i64MaxInt at hsize; omega), hn_i, h1_i]
    have hidx_i : ((Int64.ofInt (fr.size : Int) - (1 : I64)) - Int64.ofInt (k : Int)).toInt =
        (fr.size : Int) - 1 - (k : Int) := by
      rw [i64_sub_toInt_of_range (by rw [hn1_i, hk_i]; omega)
        (by rw [hn1_i, hk_i]; unfold i64MaxInt at hsize; omega), hn1_i, hk_i]
    by_cases hlt : k < fr.size
    · have hge0 : ((Int64.ofInt (fr.size : Int) - (1 : I64)) - Int64.ofInt (k : Int)) ≥ (0 : I64) :=
        Int64.le_iff_toInt_le.mpr (by rw [h0_i, hidx_i]; omega)
      have hidx_nat : ((Int64.ofInt (fr.size : Int) - (1 : I64)) - Int64.ofInt (k : Int)).toInt.toNat =
          fr.size - 1 - k := by rw [hidx_i]; omega
      have hidx_lt : fr.size - 1 - k < fr.size := by omega
      have hget : sliceGet fr ((Int64.ofInt (fr.size : Int) - (1 : I64)) - Int64.ofInt (k : Int)) =
          Result.ok (fr[fr.size - 1 - k]'hidx_lt) := by
        rw [sliceGet_eq (by rw [hidx_i]; omega) (by rw [hidx_nat]; exact hidx_lt)]
        congr 1; simp only [hidx_nat]
      simp only [hge0, ↓reduceIte, hget, result_bind_ok, result_pure, hlt, hidx_lt, ↓reduceDIte]
      cases hb : fr[fr.size - 1 - k]'hidx_lt
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hstep := adjust_depth_loop_eq fr hsize d hd_lt rem (k + 1) acc (by omega) hacc0 (by omega)
        rwa [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega] at hstep
      · simp only [↓reduceIte]
        have hacc1 : (acc + (1 : I64)).toInt = acc.toInt + 1 := by
          rw [i64_add_toInt_of_range (by rw [h1_i]; omega) (by rw [h1_i]; omega), h1_i]
        have hstep := adjust_depth_loop_eq fr hsize d hd_lt rem (k + 1) (acc + (1 : I64))
          (by omega) (by rw [hacc1]; omega) (by rw [hacc1]; omega)
        rw [hacc1] at hstep
        have heq : acc.toInt + 1 + (countRemovedBelowAux fr (k + 1) rem : Int) =
            acc.toInt + ((1 + countRemovedBelowAux fr (k + 1) rem : Nat) : Int) := by omega
        rw [heq] at hstep
        rwa [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega] at hstep
    · have hnotge0 : ¬ (((Int64.ofInt (fr.size : Int) - (1 : I64)) - Int64.ofInt (k : Int)) ≥ (0 : I64)) := by
        intro hc
        have := Int64.le_iff_toInt_le.mp hc
        rw [h0_i, hidx_i] at this; omega
      simp only [hnotge0, ↓reduceIte, result_pure, result_bind_ok, hlt, Bool.false_eq_true, Nat.zero_add]
      have hstep := adjust_depth_loop_eq fr hsize d hd_lt rem (k + 1) acc (by omega) hacc0 (by omega)
      rwa [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega] at hstep

/-- Theorem 10 (`opt.odin:adjust_depth`): universal UB-freedom on ALL `frame_removed` slices
    and ALL branch depths `depth : U32`, exact formula `depth - countRemovedBelow fr depth`,
    non-underflow & shrinking bound (`≤ depth`), monotonicity in `depth`, and identity when
    no frames are removed. -/
theorem adjust_depth_exact_monotone_and_bounds (fr : OdinSlice Bool)
    (hsize : (fr.size : Int) ≤ i64MaxInt) :
    (∀ depth : U32,
      adjust_depth fr depth = Result.ok (UInt32.ofNat (depth.toNat - countRemovedBelow fr depth.toNat)) ∧
      countRemovedBelow fr depth.toNat ≤ depth.toNat ∧
      (UInt32.ofNat (depth.toNat - countRemovedBelow fr depth.toNat)).toNat ≤ depth.toNat) ∧
    (∀ d1 d2 : Nat, d1 ≤ d2 →
      d1 - countRemovedBelow fr d1 ≤ d2 - countRemovedBelow fr d2) ∧
    ((∀ i : Nat, fr[i]? ≠ some true) →
      ∀ depth : U32, adjust_depth fr depth = Result.ok depth) := by
  have hmain : ∀ depth : U32,
      adjust_depth fr depth = Result.ok (UInt32.ofNat (depth.toNat - countRemovedBelow fr depth.toNat)) := by
    intro depth
    have hcr_le : countRemovedBelow fr depth.toNat ≤ depth.toNat :=
      countRemovedBelowAux_le fr depth.toNat 0
    have hlt32 : depth.toNat < 2 ^ 32 := UInt32.toNat_lt depth
    unfold adjust_depth rangeLoop
    simp only [sliceLen_eq hsize, result_bind_ok]
    have hd_i : (u32ToI64 depth).toInt = (depth.toNat : Int) := u32ToI64_toInt depth
    have h0_i : (0 : I64).toInt = (0 : Int) := by decide
    by_cases hd0 : depth.toNat = 0
    · have hnotlt : ¬ ((0 : I64).toInt < (u32ToI64 depth).toInt) := by rw [h0_i, hd_i]; omega
      simp only [hnotlt, ↓reduceIte, result_bind_ok, result_pure]
      have hsub : u32ToI64 depth - (0 : I64) = (0 : I64) := by
        apply Int64.toInt_inj.mp; rw [i64_sub_toInt_of_range (by rw [hd_i, h0_i]; omega)
          (by rw [hd_i, h0_i]; omega), hd_i, h0_i]; omega
      rw [hsub, hd0]; rfl
    · have hlt : (0 : I64).toInt < (u32ToI64 depth).toInt := by rw [h0_i, hd_i]; omega
      have hdiff : ((u32ToI64 depth).toInt - (0 : I64).toInt).toNat = depth.toNat := by
        rw [h0_i, hd_i]; omega
      simp only [hlt, ↓reduceIte, hdiff]
      rw [h0_i]
      have hloop := adjust_depth_loop_eq fr hsize (u32ToI64 depth) (by rw [hd_i]; omega)
        depth.toNat 0 (0 : I64) (by rw [hd_i]; omega) (by rw [h0_i]; omega) (by rw [h0_i]; omega)
      simp only [Int.ofNat_zero] at hloop
      rw [hloop]
      simp only [result_bind_ok, result_pure]
      have hcr_i : (Int64.ofInt ((0 : I64).toInt + (countRemovedBelowAux fr 0 depth.toNat : Int))).toInt =
          (countRemovedBelow fr depth.toNat : Int) := by
        unfold countRemovedBelow at hcr_le ⊢
        rw [h0_i, Int.zero_add]
        exact i64_ofInt_toInt_of_range (by omega) (by omega)
      have hsub_i : (u32ToI64 depth - Int64.ofInt ((0 : I64).toInt + (countRemovedBelowAux fr 0 depth.toNat : Int))).toInt =
          ((depth.toNat - countRemovedBelow fr depth.toNat : Nat) : Int) := by
        rw [i64_sub_toInt_of_range (by rw [hd_i, hcr_i]; omega) (by rw [hd_i, hcr_i]; omega), hd_i, hcr_i]
        omega
      congr 1
      apply UInt32.toNat_inj.mp
      rw [i64ToU32_toNat_of_range (by rw [hsub_i]; omega) (by rw [hsub_i]; omega),
        hsub_i, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨?_, ?_, ?_⟩
  · intro depth
    have hcr_le : countRemovedBelow fr depth.toNat ≤ depth.toNat :=
      countRemovedBelowAux_le fr depth.toNat 0
    have hlt32 : depth.toNat < 2 ^ 32 := UInt32.toNat_lt depth
    refine ⟨hmain depth, hcr_le, ?_⟩
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  · intro d1 d2 hle
    unfold countRemovedBelow
    have hsplit : d2 = d1 + (d2 - d1) := by omega
    rw [hsplit, countRemovedBelowAux_add]
    have h1 := countRemovedBelowAux_le fr d1 0
    have h2 := countRemovedBelowAux_le fr (d2 - d1) (0 + d1)
    omega
  · intro hall depth
    have h0 := countRemovedBelowAux_zero_of_all_false fr hall depth.toNat 0
    rw [hmain depth]
    unfold countRemovedBelow
    rw [h0, Nat.sub_zero]
    congr 1
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (UInt32.toNat_lt depth)]

/-! ### Theorem 11: `is_pure_zero_in_producer` exact classification + unconditional bounds fix (`opt.odin:40-54`) -/

/-- Theorem 11 (`opt.odin:is_pure_zero_in_producer` — FIXED):
    1. Exact `true` on all 8 scalar/ref zero-input producers (`i32/i64/f32/f64.const`,
       `local/global.get`, `ref.null/func`).
    2. Exact `sub == 12` (`v128.const`) on valid SIMD `0xFD` spans.
    3. Exact `false` on all other opcodes.
    4. Unconditional `false` return on ALL invalid `0xFD` spans (`sp.start < 0`,
       `sp.end_ ≤ sp.start + 1`, or `sp.end_ > expr.size` — including wrapping `i64` extremes).
    5. Unconditional UB-freedom for ALL `expr` (with `expr.size ≤ i64MaxInt`) and ALL
       arbitrary `sp : Inst_Span`, plus concrete confirmation on `start=-2, end=0`,
       `start=0, end=5`, and `start=1, end=Int64.minValue` (all returning `Result.ok false`). -/
theorem is_pure_zero_in_producer_exact_and_bounds_fixed :
    (∀ (expr : OdinSlice U8) (sp : Inst_Span),
      (sp.op = 65 ∨ sp.op = 66 ∨ sp.op = 67 ∨ sp.op = 68 ∨
       sp.op = 32 ∨ sp.op = 35 ∨ sp.op = 208 ∨ sp.op = 210) →
      is_pure_zero_in_producer expr sp = Result.ok true) ∧
    (∀ (pre tail suf : OdinSlice U8) (sub : U32),
      ((pre ++ (#[(253 : U8)] ++ encodeUleb32 sub ++ tail) ++ suf).size : Int) ≤ i64MaxInt →
      is_pure_zero_in_producer
        (pre ++ (#[(253 : U8)] ++ encodeUleb32 sub ++ tail) ++ suf)
        { start := Int64.ofInt (pre.size : Int),
          end_ := Int64.ofInt ((pre.size + 1 + (encodeUleb32 sub).size + tail.size : Nat) : Int),
          op := (253 : U8), dead := false } =
        Result.ok (sub == (12 : U32))) ∧
    (∀ (expr : OdinSlice U8) (sp : Inst_Span),
      sp.op ≠ 65 → sp.op ≠ 66 → sp.op ≠ 67 → sp.op ≠ 68 →
      sp.op ≠ 32 → sp.op ≠ 35 → sp.op ≠ 208 → sp.op ≠ 210 → sp.op ≠ 253 →
      is_pure_zero_in_producer expr sp = Result.ok false) ∧
    (∀ (expr : OdinSlice U8) (sp : Inst_Span),
      (expr.size : Int) ≤ i64MaxInt →
      sp.op = (253 : U8) →
      (sp.start.toInt < 0 ∨ sp.end_.toInt ≤ sp.start.toInt + 1 ∨ (expr.size : Int) < sp.end_.toInt) →
      is_pure_zero_in_producer expr sp = Result.ok false) ∧
    (∀ (expr : OdinSlice U8) (sp : Inst_Span),
      (expr.size : Int) ≤ i64MaxInt →
      ∃ b : Bool, is_pure_zero_in_producer expr sp = Result.ok b) ∧
    (is_pure_zero_in_producer #[(253 : U8), (12 : U8)]
      { start := (-((2 : I64))), end_ := (0 : I64), op := (253 : U8), dead := false } =
      Result.ok false ∧
     is_pure_zero_in_producer #[(253 : U8), (12 : U8)]
      { start := (0 : I64), end_ := (5 : I64), op := (253 : U8), dead := false } =
      Result.ok false ∧
     is_pure_zero_in_producer #[(253 : U8), (12 : U8)]
      { start := (1 : I64), end_ := Int64.minValue, op := (253 : U8), dead := false } =
      Result.ok false) := by
  have h253_ne : ((253 : U8) == 65 || (253 : U8) == 66 || (253 : U8) == 67 || (253 : U8) == 68 ||
      (253 : U8) == 32 || (253 : U8) == 35 || (253 : U8) == 208 || (253 : U8) == 210) = false := by decide
  have h0 : (0 : I64).toInt = 0 := by decide
  have h1 : (1 : I64).toInt = 1 := by decide
  have hinvalid_fd : ∀ (expr : OdinSlice U8) (sp : Inst_Span),
      (expr.size : Int) ≤ i64MaxInt →
      sp.op = (253 : U8) →
      (sp.start.toInt < 0 ∨ sp.end_.toInt ≤ sp.start.toInt + 1 ∨ (expr.size : Int) < sp.end_.toInt) →
      is_pure_zero_in_producer expr sp = Result.ok false := by
    intro expr sp hsize hop hbad
    unfold is_pure_zero_in_producer
    simp only [hop, h253_ne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    by_cases hpre : sp.start.toInt < 0 ∨ sp.end_.toInt ≤ sp.start.toInt
    · have hcond : (decide (sp.start ≥ (0 : I64)) && decide (sp.start < sp.end_)) = false := by
        rcases hpre with hst0 | hle
        · have h1' : decide (sp.start ≥ (0 : I64)) = false := by
            apply decide_eq_false; intro hc; have := Int64.le_iff_toInt_le.mp hc; omega
          simp [h1']
        · have h2' : decide (sp.start < sp.end_) = false := by
            apply decide_eq_false; intro hc; have := Int64.lt_iff_toInt_lt.mp hc; omega
          simp [h2']
      simp [hcond, result_pure, result_bind_ok]
    · have hst0 : 0 ≤ sp.start.toInt := by omega
      have hst_lt : sp.start.toInt < sp.end_.toInt := by omega
      have hcond : (decide (sp.start ≥ (0 : I64)) && decide (sp.start < sp.end_)) = true := by
        have h1' : decide (sp.start ≥ (0 : I64)) = true :=
          decide_eq_true (Int64.le_iff_toInt_le.mpr (by omega))
        have h2' : decide (sp.start < sp.end_) = true :=
          decide_eq_true (Int64.lt_iff_toInt_lt.mpr hst_lt)
        simp [h1', h2']
      have hlen : (Int64.ofInt (expr.size : Int)).toInt = (expr.size : Int) :=
        i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
      by_cases hendgt : (expr.size : Int) < sp.end_.toInt
      · have hnotle : decide (sp.end_ ≤ Int64.ofInt (expr.size : Int)) = false := by
          apply decide_eq_false; intro hc
          have := Int64.le_iff_toInt_le.mp hc; rw [hlen] at this; omega
        simp [hcond, sliceLen_eq hsize, hnotle, result_bind_ok, result_pure]
      · have hle_end : decide (sp.end_ ≤ Int64.ofInt (expr.size : Int)) = true :=
          decide_eq_true (Int64.le_iff_toInt_le.mpr (by rw [hlen]; omega))
        have hle1 : sp.end_.toInt ≤ sp.start.toInt + 1 := by
          rcases hbad with h | h | h <;> omega
        have hsub_i : (sp.end_ - sp.start).toInt = sp.end_.toInt - sp.start.toInt :=
          i64_sub_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
        have hnotgt1 : decide (sp.end_ - sp.start > (1 : I64)) = false := by
          apply decide_eq_false; intro hc
          have : (1 : I64).toInt < (sp.end_ - sp.start).toInt := Int64.lt_iff_toInt_lt.mp hc
          omega
        simp [hcond, sliceLen_eq hsize, hle_end, hnotgt1, result_bind_ok, result_pure]
  refine ⟨?_, ?_, ?_, hinvalid_fd, ?_, ⟨by decide, by decide, by decide⟩⟩
  · intro expr sp hop
    unfold is_pure_zero_in_producer
    rcases hop with h | h | h | h | h | h | h | h <;> simp [h, result_pure]
  · intro pre tail suf sub hsize
    have hsz_ge1 : 1 ≤ (encodeUleb32 sub).size := by
      rw [core_encodeUleb32_eq]
      exact (TinyQueryVerified.Stage32WasmShakeLebProof.write_uleb32_exact_and_len 5 (by omega) #[] sub).2.1
    have hpre : (Int64.ofInt (pre.size : Int)).toInt = (pre.size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by simp at hsize; unfold i64MaxInt at hsize; omega)
    have hend : (Int64.ofInt ((pre.size + 1 + (encodeUleb32 sub).size + tail.size : Nat) : Int)).toInt =
        ((pre.size + 1 + (encodeUleb32 sub).size + tail.size : Nat) : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by simp at hsize; unfold i64MaxInt at hsize; omega)
    have hlen : (Int64.ofInt ((pre ++ (#[(253 : U8)] ++ encodeUleb32 sub ++ tail) ++ suf).size : Int)).toInt =
        ((pre ++ (#[(253 : U8)] ++ encodeUleb32 sub ++ tail) ++ suf).size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
    have hcond : (decide (Int64.ofInt (pre.size : Int) ≥ (0 : I64)) &&
        decide (Int64.ofInt (pre.size : Int) <
          Int64.ofInt ((pre.size + 1 + (encodeUleb32 sub).size + tail.size : Nat) : Int))) = true := by
      have h1' : decide (Int64.ofInt (pre.size : Int) ≥ (0 : I64)) = true :=
        decide_eq_true (Int64.le_iff_toInt_le.mpr (by rw [h0, hpre]; omega))
      have h2' : decide (Int64.ofInt (pre.size : Int) <
          Int64.ofInt ((pre.size + 1 + (encodeUleb32 sub).size + tail.size : Nat) : Int)) = true :=
        decide_eq_true (Int64.lt_iff_toInt_lt.mpr (by rw [hpre, hend]; omega))
      rw [h1', h2']; rfl
    have hend_le : decide (Int64.ofInt ((pre.size + 1 + (encodeUleb32 sub).size + tail.size : Nat) : Int) ≤
        Int64.ofInt ((pre ++ (#[(253 : U8)] ++ encodeUleb32 sub ++ tail) ++ suf).size : Int)) = true :=
      decide_eq_true (Int64.le_iff_toInt_le.mpr (by rw [hend, hlen]; simp; omega))
    have hdiff_gt : decide ((Int64.ofInt ((pre.size + 1 + (encodeUleb32 sub).size + tail.size : Nat) : Int) -
        Int64.ofInt (pre.size : Int)) > (1 : I64)) = true :=
      decide_eq_true (Int64.lt_iff_toInt_lt.mpr (by
        rw [i64_sub_toInt_of_range (by rw [hend, hpre]; omega)
          (by rw [hend, hpre]; simp at hsize; unfold i64MaxInt at hsize; omega), hend, hpre, h1]; omega))
    have hst1 : (Int64.ofInt (pre.size : Int) + (1 : I64)).toInt = ((pre.size + 1 : Nat) : Int) := by
      rw [i64_add_toInt_of_range (by rw [hpre, h1]; omega) (by rw [hpre, h1]; simp at hsize; unfold i64MaxInt at hsize; omega),
        hpre, h1]; omega
    have hsub := sliceSub_eq
      (s := pre ++ (#[(253 : U8)] ++ encodeUleb32 sub ++ tail) ++ suf)
      (lo := Int64.ofInt (pre.size : Int) + (1 : I64))
      (hi := Int64.ofInt ((pre.size + 1 + (encodeUleb32 sub).size + tail.size : Nat) : Int))
      (by rw [hst1]; omega) (by rw [hst1, hend]; omega) (by rw [hend]; simp; omega)
    have hext : (pre ++ (#[(253 : U8)] ++ encodeUleb32 sub ++ tail) ++ suf).extract
        (Int64.ofInt (pre.size : Int) + (1 : I64)).toInt.toNat
        (Int64.ofInt ((pre.size + 1 + (encodeUleb32 sub).size + tail.size : Nat) : Int)).toInt.toNat =
        encodeUleb32 sub ++ tail := by
      rw [hst1, hend]
      have heq_arr : pre ++ (#[(253 : U8)] ++ encodeUleb32 sub ++ tail) ++ suf =
          (pre ++ #[(253 : U8)]) ++ (encodeUleb32 sub ++ tail) ++ suf := by simp [Array.append_assoc]
      rw [heq_arr]
      have hstart : ((pre.size + 1 : Nat) : Int).toNat = (pre ++ #[(253 : U8)]).size := by simp
      have hend' : ((pre.size + 1 + (encodeUleb32 sub).size + tail.size : Nat) : Int).toNat =
          (pre ++ #[(253 : U8)]).size + (encodeUleb32 sub ++ tail).size := by simp; omega
      rw [hstart, hend']
      exact array_extract_middle (pre ++ #[(253 : U8)]) (encodeUleb32 sub ++ tail) suf
    have hr := core_read_uleb32_roundtrip #[] tail sub (by simp at hsize ⊢; omega)
    simp only [Array.empty_append, Array.size_empty,
      show Int64.ofInt ((0 : Nat) : Int) = (0 : I64) from rfl] at hr
    unfold is_pure_zero_in_producer reader_init
    simp only [h253_ne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hcond, sliceLen_eq hsize,
      hend_le, hdiff_gt, Bool.true_and, hsub, hext, result_bind_ok, result_pure, hr, derefMut_some]
    cases h12 : (sub == (12 : U32))
    · simp only [Bool.false_eq_true, ↓reduceIte, result_pure, result_bind_ok]
    · simp only [↓reduceIte, result_pure, result_bind_ok]
  · intro expr sp h65 h66 h67 h68 h32 h35 h208 h210 h253
    unfold is_pure_zero_in_producer
    simp [beq_false_of_ne h65, beq_false_of_ne h66, beq_false_of_ne h67, beq_false_of_ne h68,
      beq_false_of_ne h32, beq_false_of_ne h35, beq_false_of_ne h208, beq_false_of_ne h210,
      beq_false_of_ne h253, result_pure]
  · intro expr sp hsize
    by_cases hsc : (sp.op == 65 || sp.op == 66 || sp.op == 67 || sp.op == 68 ||
        sp.op == 32 || sp.op == 35 || sp.op == 208 || sp.op == 210) = true
    · exact ⟨true, by unfold is_pure_zero_in_producer; simp [hsc, result_pure]⟩
    · by_cases hfd : sp.op = (253 : U8)
      · by_cases hok : 0 ≤ sp.start.toInt ∧ sp.start.toInt + 1 < sp.end_.toInt ∧ sp.end_.toInt ≤ (expr.size : Int)
        · have hcond : (decide (sp.start ≥ (0 : I64)) && decide (sp.start < sp.end_)) = true := by
            have h1' : decide (sp.start ≥ (0 : I64)) = true :=
              decide_eq_true (Int64.le_iff_toInt_le.mpr (by omega))
            have h2' : decide (sp.start < sp.end_) = true :=
              decide_eq_true (Int64.lt_iff_toInt_lt.mpr (by omega))
            simp [h1', h2']
          have hlen : (Int64.ofInt (expr.size : Int)).toInt = (expr.size : Int) :=
            i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
          have hend_le : decide (sp.end_ ≤ Int64.ofInt (expr.size : Int)) = true :=
            decide_eq_true (Int64.le_iff_toInt_le.mpr (by rw [hlen]; omega))
          have hsub_i : (sp.end_ - sp.start).toInt = sp.end_.toInt - sp.start.toInt :=
            i64_sub_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
          have hdiff_gt : decide (sp.end_ - sp.start > (1 : I64)) = true :=
            decide_eq_true (Int64.lt_iff_toInt_lt.mpr (by omega))
          have hst1 : (sp.start + (1 : I64)).toInt = sp.start.toInt + 1 :=
            i64_add_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
          have hsub := sliceSub_eq (s := expr) (lo := sp.start + (1 : I64)) (hi := sp.end_)
            (by rw [hst1]; omega) (by rw [hst1]; omega) (by omega)
          have hv : validReader { data := expr.extract (sp.start + (1 : I64)).toInt.toNat sp.end_.toInt.toNat, pos := (0 : I64) } :=
            ⟨by simp; omega, by show 0 ≤ (0 : I64).toInt; omega, by show (0 : I64).toInt ≤ _; omega⟩
          obtain ⟨sub, err, r', hr, _⟩ := core_read_uleb32_ub_free _ hv
          unfold is_pure_zero_in_producer reader_init
          simp only [hfd, h253_ne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hcond,
            sliceLen_eq hsize, hend_le, hdiff_gt, Bool.true_and, hsub, result_bind_ok, result_pure,
            hr, derefMut_some]
          by_cases h12 : ((err == Error.None) && (sub == (12 : U32))) = true
          · exact ⟨true, by simp [h12, result_pure]⟩
          · exact ⟨false, by simp [h12, result_pure]⟩
        · exact ⟨false, hinvalid_fd expr sp hsize hfd (by omega)⟩
      · exact ⟨false, by unfold is_pure_zero_in_producer; simp [hsc, beq_false_of_ne hfd, result_pure]⟩

/-! ### Theorem 12: `eval_const_i32_expr` exact constant evaluation & fail-closed (`bytecode.odin`) -/

private abbrev evalConstCond : (Reader × I64 × Vector I32 32) → Result Bool :=
  fun (__cst : Reader × I64 × Vector I32 32) => do
    let (__cst_r, __cst_sp, __cst_stack) := __cst
    let r : Reader := __cst_r
    let sp : I64 := __cst_sp
    let stack : Vector I32 32 := __cst_stack
    pure true

private abbrev evalConstBody (expr : OdinSlice U8) :
    (Reader × I64 × Vector I32 32) → Result (LoopStep (Reader × I64 × Vector I32 32) (I32 × OdinBool)) :=
  fun (__bst : Reader × I64 × Vector I32 32) => do
    let (__bst_r, __bst_sp, __bst_stack) := __bst
    let mut r : Reader := __bst_r
    let mut sp : I64 := __bst_sp
    let mut stack : Vector I32 32 := __bst_stack
    let __mcall_93 := (← read_byte (some r))
    r := (← derefMut __mcall_93.2)
    let __tup_94 := __mcall_93.1
    let mut op : U8 := __tup_94.1
    let mut err : Error := __tup_94.2
    if (err != Error.None) then do
      return LoopStep.ret ((0 : I32), false)
    let __sw_95 : U8 := op
    if (__sw_95 == (11 : U8)) then do
      if ((r.pos != (← sliceLen expr)) || (sp != (1 : I64))) then do
        return LoopStep.ret ((0 : I32), false)
      return LoopStep.ret ((← fixedGetI64 stack (0 : I64)), true)
    else if (__sw_95 == (65 : U8)) then do
      let __mcall_111 := (← read_sleb32 (some r))
      r := (← derefMut __mcall_111.2)
      let __tup_112 := __mcall_111.1
      let mut v : I32 := __tup_112.1
      let mut e : Error := __tup_112.2
      if ((e != Error.None) || (sp >= (32 : I64))) then do
        return LoopStep.ret ((0 : I32), false)
      let __set_115 : Vector I32 32 := (← fixedSetI64 stack sp v)
      stack := __set_115
      sp := sp + (1 : I64)
    else if (__sw_95 == (106 : U8)) then do
      if (sp < (2 : I64)) then do
        return LoopStep.ret ((0 : I32), false)
      let __asgn_118 : I32 := u32ToI32 (i32ToU32 (← fixedGetI64 stack (sp - (2 : I64))) + i32ToU32 (← fixedGetI64 stack (sp - (1 : I64))))
      let __set_120 : Vector I32 32 := (← fixedSetI64 stack (sp - (2 : I64)) __asgn_118)
      stack := __set_120
      sp := sp - (1 : I64)
    else if (__sw_95 == (107 : U8)) then do
      if (sp < (2 : I64)) then do
        return LoopStep.ret ((0 : I32), false)
      let __asgn_123 : I32 := u32ToI32 (i32ToU32 (← fixedGetI64 stack (sp - (2 : I64))) - i32ToU32 (← fixedGetI64 stack (sp - (1 : I64))))
      let __set_125 : Vector I32 32 := (← fixedSetI64 stack (sp - (2 : I64)) __asgn_123)
      stack := __set_125
      sp := sp - (1 : I64)
    else if (__sw_95 == (108 : U8)) then do
      if (sp < (2 : I64)) then do
        return LoopStep.ret ((0 : I32), false)
      let __asgn_128 : I32 := u32ToI32 (i32ToU32 (← fixedGetI64 stack (sp - (2 : I64))) * i32ToU32 (← fixedGetI64 stack (sp - (1 : I64))))
      let __set_130 : Vector I32 32 := (← fixedSetI64 stack (sp - (2 : I64)) __asgn_128)
      stack := __set_130
      sp := sp - (1 : I64)
    else do
      return LoopStep.ret ((0 : I32), false)
    return LoopStep.cont (r, sp, stack)

private theorem eval_const_step_push {f : Nat} (pre suf : OdinSlice U8) (v : I32)
    (sp : I64) (stk : Vector I32 32)
    (hsp0 : 0 ≤ sp.toInt) (hsp32 : sp.toInt < 32)
    (hsize : ((pre ++ #[(65 : U8)] ++ encodeSleb32 v ++ suf).size : Int) ≤ i64MaxInt) :
    let expr := pre ++ #[(65 : U8)] ++ encodeSleb32 v ++ suf
    whileLoop (f + 1) evalConstCond (evalConstBody expr)
      ({ data := expr, pos := Int64.ofInt (pre.size : Int) }, sp, stk) =
      whileLoop f evalConstCond (evalConstBody expr)
        ({ data := expr, pos := Int64.ofInt ((pre.size + 1 + (encodeSleb32 v).size : Nat) : Int) },
         sp + (1 : I64), stk.set sp.toInt.toNat v (by omega)) := by
  intro expr
  have hdata1 : expr = pre ++ #[(65 : U8)] ++ (encodeSleb32 v ++ suf) := by
    dsimp only [expr]; simp [Array.append_assoc]
  have hrb := core_read_byte_at pre (65 : U8) (encodeSleb32 v ++ suf) (by rw [← hdata1]; exact hsize)
  have hrs := core_read_sleb32_roundtrip (pre ++ #[(65 : U8)]) suf v hsize
  rw [← hdata1] at hrb
  have hsz1 : (pre ++ #[(65 : U8)]).size = pre.size + 1 := by simp
  rw [hsz1] at hrs
  have hnotge : ¬ (sp ≥ (32 : I64)) := by
    intro hc; have := Int64.le_iff_toInt_le.mp hc
    have h32 : (32 : I64).toInt = 32 := by decide
    rw [h32] at this; omega
  have hset := fixedSetI64_ok (v := stk) (idx := sp) v hsp0 (by omega)
  rw [whileLoop]
  simp only [evalConstCond, evalConstBody, result_pure, result_bind_ok, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hrb, derefMut_some, bne_self_eq_false,
    show ((65 : U8) == (11 : U8)) = false by decide, beq_self_eq_true]
  dsimp only [expr]
  simp only [hrs, derefMut_some, result_bind_ok, bne_self_eq_false,
    decide_eq_false hnotge, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hset]

private theorem eval_const_step_end {f : Nat} (pre : OdinSlice U8) (stk : Vector I32 32)
    (hsize : ((pre ++ #[(11 : U8)]).size : Int) ≤ i64MaxInt) :
    let expr := pre ++ #[(11 : U8)]
    whileLoop (f + 1) evalConstCond (evalConstBody expr)
      ({ data := expr, pos := Int64.ofInt (pre.size : Int) }, (1 : I64), stk) =
      Result.ok (LoopOut.ret (stk[0], true)) := by
  intro expr
  have hdata : expr = pre ++ #[(11 : U8)] ++ #[] := by dsimp only [expr]; simp
  have hrb := core_read_byte_at pre (11 : U8) #[] (by rw [← hdata]; exact hsize)
  rw [← hdata] at hrb
  have hlen := sliceLen_eq (s := expr) hsize
  have hsz : expr.size = pre.size + 1 := by dsimp only [expr]; simp
  rw [hsz] at hlen
  have hget0 := fixedGetI64_ok (v := stk) (idx := (0 : I64)) (by decide) (by decide)
  rw [whileLoop]
  simp only [evalConstCond, evalConstBody, result_pure, result_bind_ok, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte, hrb, derefMut_some, bne_self_eq_false, beq_self_eq_true,
    hlen, Bool.false_or, hget0]
  rfl

private theorem eval_const_step_binop {f : Nat} (pre suf : OdinSlice U8) (op : U8) (a b : I32)
    (stk : Vector I32 32)
    (h0 : stk[0] = a) (h1 : stk[1] = b)
    (hop : op = (106 : U8) ∨ op = (107 : U8) ∨ op = (108 : U8))
    (hsize : ((pre ++ #[op] ++ suf).size : Int) ≤ i64MaxInt) :
    let expr := pre ++ #[op] ++ suf
    let res : I32 :=
      if op == (106 : U8) then u32ToI32 (i32ToU32 a + i32ToU32 b)
      else if op == (107 : U8) then u32ToI32 (i32ToU32 a - i32ToU32 b)
      else u32ToI32 (i32ToU32 a * i32ToU32 b)
    whileLoop (f + 1) evalConstCond (evalConstBody expr)
      ({ data := expr, pos := Int64.ofInt (pre.size : Int) }, (2 : I64), stk) =
      whileLoop f evalConstCond (evalConstBody expr)
        ({ data := expr, pos := Int64.ofInt ((pre.size + 1 : Nat) : Int) },
         (1 : I64), stk.set 0 res (by decide)) := by
  intro expr res
  have hrb := core_read_byte_at pre op suf hsize
  have hg0 := fixedGetI64_ok (v := stk) (idx := (2 : I64) - (2 : I64)) (by decide) (by decide)
  have hg1 := fixedGetI64_ok (v := stk) (idx := (1 : I64)) (by decide) (by decide)
  have hidx0 : ((2 : I64) - (2 : I64)).toInt.toNat = 0 := by decide
  have hidx1 : (1 : I64).toInt.toNat = 1 := by decide
  have h21 : (2 : I64) - (1 : I64) = (1 : I64) := by decide
  have hlt2 : ¬ ((2 : I64) < (2 : I64)) := by decide
  rw [whileLoop]
  dsimp only [expr]
  rcases hop with rfl | rfl | rfl
  · have hs0 := fixedSetI64_ok (v := stk) (idx := (2 : I64) - (2 : I64)) (u32ToI32 (i32ToU32 a + i32ToU32 b)) (by decide) (by decide)
    simp only [evalConstCond, evalConstBody, res, result_pure, result_bind_ok, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hrb, derefMut_some, bne_self_eq_false, beq_self_eq_true,
      hlt2, h21, hg0, hg1, hidx0, hidx1, h0, h1, hs0,
      show ((106 : U8) == 11) = false by decide, show ((106 : U8) == 65) = false by decide]
  · have hs0 := fixedSetI64_ok (v := stk) (idx := (2 : I64) - (2 : I64)) (u32ToI32 (i32ToU32 a - i32ToU32 b)) (by decide) (by decide)
    simp only [evalConstCond, evalConstBody, res, result_pure, result_bind_ok, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hrb, derefMut_some, bne_self_eq_false, beq_self_eq_true,
      hlt2, h21, hg0, hg1, hidx0, hidx1, h0, h1, hs0,
      show ((107 : U8) == 11) = false by decide, show ((107 : U8) == 65) = false by decide,
      show ((107 : U8) == 106) = false by decide]
  · have hs0 := fixedSetI64_ok (v := stk) (idx := (2 : I64) - (2 : I64)) (u32ToI32 (i32ToU32 a * i32ToU32 b)) (by decide) (by decide)
    simp only [evalConstCond, evalConstBody, res, result_pure, result_bind_ok, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hrb, derefMut_some, bne_self_eq_false, beq_self_eq_true,
      hlt2, h21, hg0, hg1, hidx0, hidx1, h0, h1, hs0,
      show ((108 : U8) == 11) = false by decide, show ((108 : U8) == 65) = false by decide,
      show ((108 : U8) == 106) = false by decide, show ((108 : U8) == 107) = false by decide]

/-- Theorem 12 (`bytecode.odin:eval_const_i32_expr`): universal exact evaluation of all
    `i32.const v; end` and all binary constant expressions `i32.const a; i32.const b;
    {i32.add | i32.sub | i32.mul}; end` for ALL `a, b, v : I32`, plus fail-closed rejection
    on empty, truncated, trailing, underflow, leftover-stack, and unknown-opcode inputs. -/
theorem eval_const_i32_expr_exact_and_fail_closed :
    (∀ (fuel : Nat), 2 ≤ fuel → ∀ (v : I32),
      eval_const_i32_expr fuel (#[(65 : U8)] ++ encodeSleb32 v ++ #[(11 : U8)]) =
        Result.ok (v, true)) ∧
    (∀ (fuel : Nat), 4 ≤ fuel → ∀ (a b : I32),
      eval_const_i32_expr fuel (#[(65 : U8)] ++ encodeSleb32 a ++ #[(65 : U8)] ++ encodeSleb32 b ++ #[(106 : U8), (11 : U8)]) =
        Result.ok (u32ToI32 (i32ToU32 a + i32ToU32 b), true) ∧
      eval_const_i32_expr fuel (#[(65 : U8)] ++ encodeSleb32 a ++ #[(65 : U8)] ++ encodeSleb32 b ++ #[(107 : U8), (11 : U8)]) =
        Result.ok (u32ToI32 (i32ToU32 a - i32ToU32 b), true) ∧
      eval_const_i32_expr fuel (#[(65 : U8)] ++ encodeSleb32 a ++ #[(65 : U8)] ++ encodeSleb32 b ++ #[(108 : U8), (11 : U8)]) =
        Result.ok (u32ToI32 (i32ToU32 a * i32ToU32 b), true)) ∧
    (eval_const_i32_expr 8 #[] = Result.ok ((0 : I32), false) ∧
     eval_const_i32_expr 8 #[(11 : U8)] = Result.ok ((0 : I32), false) ∧
     eval_const_i32_expr 8 #[(65 : U8), (5 : U8)] = Result.ok ((0 : I32), false) ∧
     eval_const_i32_expr 8 #[(65 : U8), (5 : U8), (11 : U8), (11 : U8)] = Result.ok ((0 : I32), false) ∧
     eval_const_i32_expr 8 #[(65 : U8), (5 : U8), (106 : U8), (11 : U8)] = Result.ok ((0 : I32), false) ∧
     eval_const_i32_expr 8 #[(65 : U8), (1 : U8), (65 : U8), (2 : U8), (11 : U8)] = Result.ok ((0 : I32), false) ∧
     eval_const_i32_expr 8 #[(1 : U8), (11 : U8)] = Result.ok ((0 : I32), false)) := by
  have hsz_s32 : ∀ x : I32, (encodeSleb32 x).size ≤ 5 := fun x => by
    rw [core_encodeSleb32_eq]
    obtain ⟨_, _, _, _, hle5, _, _⟩ :=
      TinyQueryVerified.Stage32WasmShakeLebProof.read_sleb32_write_sleb32_roundtrip 5 (by omega) #[] #[] x
        (by have h10 := (TinyQueryVerified.Stage32WasmShakeLebProof.write_sleb64_exact_and_len 10 (by omega) #[] (i32ToI64 x)).2.2.1
            simp only [TinyQueryVerified.Stage32WasmShakeLebSpec.encodeSleb32,
              TinyQueryVerified.Stage32WasmShakeLebSpec.encodeSleb64] at h10 ⊢
            simp only [Array.size_append, Array.size_empty, Nat.zero_add, Nat.add_zero]
            unfold i64MaxInt; omega)
    exact hle5
  refine ⟨?_, ?_, ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩⟩
  · intro fuel hfuel v
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 2 := ⟨fuel - 2, by omega⟩
    have hv5 := hsz_s32 v
    have hsize : ((#[(65 : U8)] ++ encodeSleb32 v ++ #[(11 : U8)]).size : Int) ≤ i64MaxInt := by
      simp; unfold i64MaxInt; omega
    unfold eval_const_i32_expr reader_init
    simp only [result_pure, result_bind_ok]
    have hp1 := eval_const_step_push (f := f + 1) #[] #[(11 : U8)] v (0 : I64) (Vector.replicate 32 (0 : I32))
      (by decide) (by decide) (by simpa using hsize)
    have hp2 := eval_const_step_end (f := f) (#[(65 : U8)] ++ encodeSleb32 v)
      ((Vector.replicate 32 (0 : I32)).set 0 v (by decide)) hsize
    simp only [Array.empty_append, Array.size_empty, Nat.zero_add,
      show ((0 : I64) + (1 : I64)) = (1 : I64) by decide,
      show (0 : I64).toInt.toNat = 0 by decide,
      show Int64.ofInt ((0 : Nat) : Int) = (0 : I64) from rfl] at hp1
    simp only [Array.size_append, show (#[(65 : U8)] : OdinSlice U8).size = 1 from rfl] at hp2
    change (whileLoop (f + 2) evalConstCond
      (evalConstBody (#[(65 : U8)] ++ encodeSleb32 v ++ #[(11 : U8)]))
      ({ data := #[(65 : U8)] ++ encodeSleb32 v ++ #[(11 : U8)], pos := (0 : I64) }, (0 : I64), Vector.replicate 32 (0 : I32)) >>=
      fun x => match x with | .ret r => return r | .done _ => Result.ub "unreachable end of procedure") = Result.ok (v, true)
    rw [hp1, hp2]
    simp [result_bind_ok, result_pure]
  · intro fuel hfuel a b
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 4 := ⟨fuel - 4, by omega⟩
    have ha5 := hsz_s32 a
    have hb5 := hsz_s32 b
    have hbin : ∀ (op : U8), (op = (106 : U8) ∨ op = (107 : U8) ∨ op = (108 : U8)) →
        eval_const_i32_expr (f + 4)
          (#[(65 : U8)] ++ encodeSleb32 a ++ #[(65 : U8)] ++ encodeSleb32 b ++ #[op, (11 : U8)]) =
        Result.ok ((if op == (106 : U8) then u32ToI32 (i32ToU32 a + i32ToU32 b)
                    else if op == (107 : U8) then u32ToI32 (i32ToU32 a - i32ToU32 b)
                    else u32ToI32 (i32ToU32 a * i32ToU32 b)), true) := by
      intro op hop
      let expr := #[(65 : U8)] ++ encodeSleb32 a ++ #[(65 : U8)] ++ encodeSleb32 b ++ #[op, (11 : U8)]
      have hsize : (expr.size : Int) ≤ i64MaxInt := by dsimp only [expr]; simp; unfold i64MaxInt; omega
      have h1 : expr = #[] ++ #[(65 : U8)] ++ encodeSleb32 a ++ (#[(65 : U8)] ++ encodeSleb32 b ++ #[op, (11 : U8)]) := by
        dsimp only [expr]; simp [Array.append_assoc]
      have h2 : expr = (#[(65 : U8)] ++ encodeSleb32 a) ++ #[(65 : U8)] ++ encodeSleb32 b ++ #[op, (11 : U8)] := rfl
      have hpair : (#[op, (11 : U8)] : OdinSlice U8) = #[op] ++ #[(11 : U8)] := by
        apply Array.toList_inj.mp; rfl
      have h3 : expr = (#[(65 : U8)] ++ encodeSleb32 a ++ #[(65 : U8)] ++ encodeSleb32 b) ++ #[op] ++ #[(11 : U8)] := by
        dsimp only [expr]; rw [hpair, ← Array.append_assoc]
      have h4 : expr = (#[(65 : U8)] ++ encodeSleb32 a ++ #[(65 : U8)] ++ encodeSleb32 b ++ #[op]) ++ #[(11 : U8)] := by
        dsimp only [expr]; rw [hpair, ← Array.append_assoc]
      let stk0 := Vector.replicate 32 (0 : I32)
      let stk1 := stk0.set 0 a (by decide)
      let stk2 := stk1.set 1 b (by decide)
      have hp1 := eval_const_step_push (f := f + 3) #[] (#[(65 : U8)] ++ encodeSleb32 b ++ #[op, (11 : U8)])
        a (0 : I64) stk0 (by decide) (by decide) (by rw [← h1]; exact hsize)
      have hp2 := eval_const_step_push (f := f + 2) (#[(65 : U8)] ++ encodeSleb32 a) #[op, (11 : U8)]
        b (1 : I64) stk1 (by decide) (by decide) (by rw [← h2]; exact hsize)
      have hp3 := eval_const_step_binop (f := f + 1)
        (#[(65 : U8)] ++ encodeSleb32 a ++ #[(65 : U8)] ++ encodeSleb32 b) #[(11 : U8)]
        op a b stk2 (by simp [stk2, stk1]) (by simp [stk2]) hop (by rw [← h3]; exact hsize)
      let res := if op == (106 : U8) then u32ToI32 (i32ToU32 a + i32ToU32 b)
                 else if op == (107 : U8) then u32ToI32 (i32ToU32 a - i32ToU32 b)
                 else u32ToI32 (i32ToU32 a * i32ToU32 b)
      have hp4 := eval_const_step_end (f := f)
        (#[(65 : U8)] ++ encodeSleb32 a ++ #[(65 : U8)] ++ encodeSleb32 b ++ #[op])
        (stk2.set 0 res (by decide)) (by rw [← h4]; exact hsize)
      rw [← h1] at hp1
      rw [← h2] at hp2
      rw [← h3] at hp3
      rw [← h4] at hp4
      simp only [Array.size_empty, Nat.zero_add, Array.size_append,
        show (#[(65 : U8)] : OdinSlice U8).size = 1 from rfl,
        show (#[op] : OdinSlice U8).size = 1 from rfl,
        show (0 : I64).toInt.toNat = 0 by decide,
        show (1 : I64).toInt.toNat = 1 by decide,
        show ((0 : I64) + (1 : I64)) = (1 : I64) by decide,
        show ((1 : I64) + (1 : I64)) = (2 : I64) by decide,
        show Int64.ofInt ((0 : Nat) : Int) = (0 : I64) from rfl] at hp1 hp2 hp3 hp4
      unfold eval_const_i32_expr reader_init
      simp only [result_pure, result_bind_ok]
      change (whileLoop (f + 4) evalConstCond (evalConstBody expr)
        ({ data := expr, pos := (0 : I64) }, (0 : I64), stk0) >>=
        fun x => match x with | .ret r => return r | .done _ => Result.ub "unreachable end of procedure") = Result.ok (res, true)
      rw [hp1, hp2, hp3, hp4]
      simp [result_bind_ok, result_pure]
    refine ⟨?_, ?_, ?_⟩
    · have h := hbin (106 : U8) (Or.inl rfl)
      simp only [beq_self_eq_true, ↓reduceIte] at h; exact h
    · have h := hbin (107 : U8) (Or.inr (Or.inl rfl))
      simp only [show ((107 : U8) == (106 : U8)) = false by decide, Bool.false_eq_true,
        beq_self_eq_true, ↓reduceIte] at h; exact h
    · have h := hbin (108 : U8) (Or.inr (Or.inr rfl))
      simp only [show ((108 : U8) == (106 : U8)) = false by decide,
        show ((108 : U8) == (107 : U8)) = false by decide, Bool.false_eq_true, ↓reduceIte] at h; exact h

/-! ### Theorem 13: `func_param_count` exactness & fail-closed validation (`icf.odin:73-80`) -/

/-- Theorem 13 (`icf.odin:func_param_count`): universal UB-freedom on all `Func_Type` values,
    fail-closed `.Invalid_Type` rejection for `< 3` bytes or non-`0x60` tag, and exact
    `uleb32` parameter count extraction on any valid `0x60 ++ uleb32(n) ++ rest` encoding. -/
theorem func_param_count_exact :
    (∀ ft : Func_Type, (ft.raw.size : Int) ≤ i64MaxInt →
      ∃ n : U32, ∃ err : Error, func_param_count ft = Result.ok (n, err)) ∧
    (∀ ft : Func_Type, (ft.raw.size : Int) ≤ i64MaxInt →
      (ft.raw.size < 3 ∨ ft.raw[0]? ≠ some (96 : U8)) →
      func_param_count ft = Result.ok ((0 : U32), Error.Invalid_Type)) ∧
    (∀ (n : U32) (rest : OdinSlice U8),
      3 ≤ (#[(96 : U8)] ++ encodeUleb32 n ++ rest).size →
      ((#[(96 : U8)] ++ encodeUleb32 n ++ rest).size : Int) ≤ i64MaxInt →
      func_param_count { raw := #[(96 : U8)] ++ encodeUleb32 n ++ rest, params := #[], results := #[] } =
        Result.ok (n, Error.None)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ft hsize
    unfold func_param_count
    simp only [sliceLen_eq hsize, result_bind_ok]
    have h3 : (3 : I64).toInt = 3 := by decide
    have h1 : (1 : I64).toInt = 1 := by decide
    have h0 : (0 : I64).toInt = 0 := by decide
    have hlen : (Int64.ofInt (ft.raw.size : Int)).toInt = (ft.raw.size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
    by_cases hlt3 : ft.raw.size < 3
    · have hc : Int64.ofInt (ft.raw.size : Int) < (3 : I64) :=
        Int64.lt_iff_toInt_lt.mpr (by rw [hlen, h3]; omega)
      exact ⟨0, Error.Invalid_Type, by simp [hc, result_pure, result_bind_ok]⟩
    · have hnotlt3 : ¬ (Int64.ofInt (ft.raw.size : Int) < (3 : I64)) := by
        intro hc; have := Int64.lt_iff_toInt_lt.mp hc; rw [hlen, h3] at this; omega
      have hget0 := sliceGet_eq (s := ft.raw) (idx := (0 : I64)) (by rw [h0]; omega) (by rw [h0]; omega)
      simp only [hnotlt3, ↓reduceIte, hget0, result_bind_ok, result_pure]
      by_cases h96 : (ft.raw[(0 : I64).toInt.toNat]'(by rw [h0]; omega) != (96 : U8)) = true
      · exact ⟨0, Error.Invalid_Type, by simp only [h96, ↓reduceIte, result_pure]⟩
      · simp only [h96, Bool.false_eq_true, ↓reduceIte]
        have hsub := sliceSub_eq (s := ft.raw) (lo := (1 : I64)) (hi := Int64.ofInt (ft.raw.size : Int))
          (by rw [h1]; omega) (by rw [hlen, h1]; omega) (by rw [hlen]; omega)
        simp only [hsub, result_bind_ok, reader_init, result_pure]
        have hv : validReader { data := ft.raw.extract 1 ft.raw.size, pos := (0 : I64) } := by
          refine ⟨?_, by show 0 ≤ (0 : I64).toInt; omega, by show (0 : I64).toInt ≤ _; omega⟩
          simp; omega
        obtain ⟨n, err, r', hr, _⟩ := core_read_uleb32_ub_free _ hv
        have h1_nat : (1 : I64).toInt.toNat = 1 := by decide
        have hl_nat : (Int64.ofInt (ft.raw.size : Int)).toInt.toNat = ft.raw.size := by rw [hlen]; omega
        rw [h1_nat, hl_nat, hr]
        exact ⟨n, err, rfl⟩
  · intro ft hsize hbad
    unfold func_param_count
    simp only [sliceLen_eq hsize, result_bind_ok]
    have h3 : (3 : I64).toInt = 3 := by decide
    have h0 : (0 : I64).toInt = 0 := by decide
    have hlen : (Int64.ofInt (ft.raw.size : Int)).toInt = (ft.raw.size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
    by_cases hlt3 : ft.raw.size < 3
    · have hc : Int64.ofInt (ft.raw.size : Int) < (3 : I64) :=
        Int64.lt_iff_toInt_lt.mpr (by rw [hlen, h3]; omega)
      simp [hc, result_pure, result_bind_ok]
    · have hnotlt3 : ¬ (Int64.ofInt (ft.raw.size : Int) < (3 : I64)) := by
        intro hc; have := Int64.lt_iff_toInt_lt.mp hc; rw [hlen, h3] at this; omega
      have hne96 : ft.raw[0]'(by omega) ≠ (96 : U8) := by
        rcases hbad with h | h
        · omega
        · intro heq; apply h; rw [Array.getElem?_eq_getElem (by omega), heq]
      have hget0 := sliceGet_eq (s := ft.raw) (idx := (0 : I64)) (by rw [h0]; omega) (by rw [h0]; omega)
      simp only [hnotlt3, ↓reduceIte, hget0, result_bind_ok, result_pure,
        show (0 : I64).toInt.toNat = 0 by decide, bne_iff_ne.mpr hne96]
  · intro n rest hge3 hsize
    have h3 : (3 : I64).toInt = 3 := by decide
    have h1 : (1 : I64).toInt = 1 := by decide
    have h0 : (0 : I64).toInt = 0 := by decide
    let raw := #[(96 : U8)] ++ encodeUleb32 n ++ rest
    change func_param_count { raw := raw, params := #[], results := #[] } = Result.ok (n, Error.None)
    have hraw_ge3 : 3 ≤ raw.size := hge3
    have hraw_sz : (raw.size : Int) ≤ i64MaxInt := hsize
    have hlen : (Int64.ofInt (raw.size : Int)).toInt = (raw.size : Int) :=
      i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hraw_sz; omega)
    have hnotlt3 : ¬ (Int64.ofInt (raw.size : Int) < (3 : I64)) := by
      intro hc; have := Int64.lt_iff_toInt_lt.mp hc; rw [hlen, h3] at this; omega
    have hget0 := sliceGet_eq (s := raw) (idx := (0 : I64)) (by rw [h0]; omega) (by rw [h0]; omega)
    have h0val : raw[0]'(by omega) = (96 : U8) := by
      have hmid := array_getElem_middle #[] #[(96 : U8)] (encodeUleb32 n ++ rest) 0 (by decide)
      have heq : raw = #[] ++ #[(96 : U8)] ++ (encodeUleb32 n ++ rest) := by dsimp only [raw]; simp [Array.append_assoc]
      simpa [heq] using hmid
    have hsub := sliceSub_eq (s := raw) (lo := (1 : I64)) (hi := Int64.ofInt (raw.size : Int))
      (by rw [h1]; omega) (by rw [hlen, h1]; omega) (by rw [hlen]; omega)
    have hext : raw.extract (1 : I64).toInt.toNat (Int64.ofInt (raw.size : Int)).toInt.toNat =
        encodeUleb32 n ++ rest := by
      rw [show (1 : I64).toInt.toNat = 1 by decide, show (Int64.ofInt (raw.size : Int)).toInt.toNat = raw.size by rw [hlen]; omega]
      have heq : raw = #[(96 : U8)] ++ (encodeUleb32 n ++ rest) ++ #[] := by dsimp only [raw]; simp [Array.append_assoc]
      have hsz : raw.size = (#[(96 : U8)] : OdinSlice U8).size + (encodeUleb32 n ++ rest).size := by
        dsimp only [raw]; simp
      rw [hsz, heq]
      exact array_extract_middle #[(96 : U8)] (encodeUleb32 n ++ rest) #[]
    have hr := core_read_uleb32_roundtrip #[] rest n (by simp at hsize ⊢; omega)
    simp only [Array.empty_append, Array.size_empty,
      show Int64.ofInt ((0 : Nat) : Int) = (0 : I64) from rfl] at hr
    unfold func_param_count reader_init
    simp only [sliceLen_eq hraw_sz, result_bind_ok, hnotlt3, ↓reduceIte, hget0,
      show (0 : I64).toInt.toNat = 0 by decide, h0val, bne_self_eq_false, Bool.false_eq_true,
      result_pure, hsub, hext, hr, derefMut_some]

/-! ### Theorem 14: `is_data_addr_hot` universal UB-freedom & conservative safety (`compact.odin:256`) -/

/-- Theorem 14 (`compact.odin:is_data_addr_hot`): universal UB-freedom across all `u32`
    addresses/bounds/block sizes and `hot_blocks` slices, exact match with `isDataAddrHotSpec`,
    and conservative `true` fallback whenever the hot mask is absent or out-of-range (so
    data compaction never drops a live address). -/
theorem is_data_addr_hot_ub_free_and_conservative
    (addr data_min block_size : U32) (hot_blocks : OdinSlice Bool)
    (hsize : (hot_blocks.size : Int) ≤ i64MaxInt) :
    is_data_addr_hot addr data_min block_size hot_blocks =
      Result.ok (isDataAddrHotSpec addr data_min block_size hot_blocks) ∧
    ((block_size = (0 : U32) ∨ hot_blocks.size = 0 ∨ addr < data_min ∨
      hot_blocks.size ≤ (addr - data_min).toNat / block_size.toNat) →
      is_data_addr_hot addr data_min block_size hot_blocks = Result.ok true) := by
  have hmain : is_data_addr_hot addr data_min block_size hot_blocks =
      Result.ok (isDataAddrHotSpec addr data_min block_size hot_blocks) := by
    unfold is_data_addr_hot isDataAddrHotSpec
    by_cases hbs0 : (block_size == (0 : U32)) = true
    · simp [hbs0, result_pure, result_bind_ok]
    · have hbs_ne : block_size ≠ (0 : U32) := fun hc => by simp [hc] at hbs0
      simp only [hbs0, Bool.false_eq_true, ↓reduceIte, Bool.false_or, sliceLen_eq hsize, result_bind_ok, result_pure]
      have hlen : (Int64.ofInt (hot_blocks.size : Int)).toInt = (hot_blocks.size : Int) :=
        i64_ofInt_toInt_of_range (by omega) (by unfold i64MaxInt at hsize; omega)
      by_cases hsz0 : hot_blocks.size = 0
      · have heq0 : (Int64.ofInt (hot_blocks.size : Int) == (0 : I64)) = true := by
          rw [hsz0]; decide
        simp [hsz0, heq0, result_pure]
      · have h0 : (0 : I64).toInt = 0 := by decide
        have hne0 : (Int64.ofInt (hot_blocks.size : Int) == (0 : I64)) = false :=
          beq_false_of_ne (fun hc => by have := congrArg Int64.toInt hc; rw [hlen, h0] at this; omega)
        simp only [hne0, beq_false_of_ne hsz0, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : addr < data_min
        · simp [hlt, result_pure]
        · simp only [hlt, ↓reduceIte, u32Div_ok hbs_ne, result_bind_ok]
          have hblk_i : (u32ToI64 ((addr - data_min) / block_size)).toInt =
              (((addr - data_min).toNat / block_size.toNat : Nat) : Int) := by
            rw [u32ToI64_toInt, UInt32.toNat_div]
          have hblk_nn : 0 ≤ (u32ToI64 ((addr - data_min) / block_size)).toInt := by
            rw [hblk_i]; exact Int.natCast_nonneg _
          have hnotneg : ¬ (u32ToI64 ((addr - data_min) / block_size) < (0 : I64)) := by
            intro hc; have := Int64.lt_iff_toInt_lt.mp hc
            rw [h0] at this; exact Int.not_lt.mpr hblk_nn this
          simp only [hnotneg, ↓reduceIte, sliceLen_eq hsize, result_bind_ok, result_pure]
          by_cases hoob : (addr - data_min).toNat / block_size.toNat < hot_blocks.size
          · have hnotge : ¬ (u32ToI64 ((addr - data_min) / block_size) ≥ Int64.ofInt (hot_blocks.size : Int)) := by
              intro hc
              have := Int64.le_iff_toInt_le.mp hc
              rw [hlen, hblk_i] at this
              exact Nat.not_le.mpr hoob (Int.ofNat_le.mp this)
            have hnat : (u32ToI64 ((addr - data_min) / block_size)).toInt.toNat =
                (addr - data_min).toNat / block_size.toNat := by
              rw [hblk_i]; rfl
            have hget := sliceGet_eq (s := hot_blocks) (idx := u32ToI64 ((addr - data_min) / block_size))
              hblk_nn (by rw [hnat]; exact hoob)
            simp only [hnotge, decide_false, Bool.false_eq_true, ↓reduceIte, hget, result_bind_ok,
              result_pure, hoob, ↓reduceDIte]
            congr 1
            have hcongr : ∀ (a b : Nat) (ha : a < hot_blocks.size) (hb : b < hot_blocks.size),
                a = b → hot_blocks[a]'ha = hot_blocks[b]'hb := fun _ _ _ _ h => by cases h; rfl
            exact hcongr _ _ _ _ hnat
          · have hge : u32ToI64 ((addr - data_min) / block_size) ≥ Int64.ofInt (hot_blocks.size : Int) :=
              Int64.le_iff_toInt_le.mpr (by rw [hlen, hblk_i]; exact Int.ofNat_le.mpr (Nat.le_of_not_lt hoob))
            simp [hge, hoob, result_pure, result_bind_ok]
  refine ⟨hmain, fun hcons => ?_⟩
  rw [hmain]; congr 1
  unfold isDataAddrHotSpec
  rcases hcons with rfl | h0 | hlt | hoob
  · simp
  · simp [h0]
  · by_cases hb : (block_size == (0 : U32) || hot_blocks.size == 0) = true <;> simp [hb, hlt]
  · by_cases hb : (block_size == (0 : U32) || hot_blocks.size == 0) = true
    · simp [hb]
    · by_cases hlt : addr < data_min
      · simp [hb, hlt]
      · simp [hb, hlt, show ¬ ((addr - data_min).toNat / block_size.toNat < hot_blocks.size) by omega]

/-! ### Theorem 15: `choose_data_block_params` invariants + signed-truncation bugs (`compact.odin:232`) -/

private abbrev chooseLoop1Cond : (U32 × U32 × I64 × I64 × U32 × U32 × U32) → Result Bool :=
  fun (__cst : U32 × U32 × I64 × I64 × U32 × U32 × U32) => do
    let (_, bs, _, _, p, _, _) := __cst
    pure (← (if p < bs then (do pure (decide (p < (← u32Shl (1 : U32) (20 : U32))))) else pure false))

private abbrev chooseLoop1Body :
    (U32 × U32 × I64 × I64 × U32 × U32 × U32) → Result (LoopStep (U32 × U32 × I64 × I64 × U32 × U32 × U32) (U32 × U32 × I64 × I64)) :=
  fun (__bst : U32 × U32 × I64 × I64 × U32 × U32 × U32) => do
    let (block_size, bs, num_blocks, num_words, p, sh, shift) := __bst
    let p := (← u32Shl p (1 : U32))
    let sh := sh + (1 : U32)
    return LoopStep.cont (block_size, bs, num_blocks, num_words, p, sh, shift)

private abbrev chooseLoop2Cond : (U32 × U32 × I64 × I64 × U32 × U32 × U32 × U64) → Result Bool :=
  fun _ => pure true

private abbrev chooseLoop2Body :
    (U32 × U32 × I64 × I64 × U32 × U32 × U32 × U64) → Result (LoopStep (U32 × U32 × I64 × I64 × U32 × U32 × U32 × U64) (U32 × U32 × I64 × I64)) :=
  fun (__bst : U32 × U32 × I64 × I64 × U32 × U32 × U32 × U64) => do
    let (block_size, bs, num_blocks, num_words, p, sh, shift, span) := __bst
    let nb : I64 := u64ToI64 (← u64Div ((span + u32ToU64 p) - (1 : U64)) (u32ToU64 p))
    let nw : I64 := (← i64Div (nb + (63 : I64)) (64 : I64))
    if (← (if nw <= (4096 : I64) then pure true else (do pure (p >= (← u32Shl (1 : U32) (20 : U32)))))) then
      return LoopStep.ret (p, sh, nb, nw)
    let p := (← u32Shl p (1 : U32))
    let sh := sh + (1 : U32)
    return LoopStep.cont (block_size, bs, num_blocks, num_words, p, sh, shift, span)

private theorem u32_pow2_shl1 {p : U32} {sh : Nat} (hsh : sh < 20) (hp : p.toNat = 2 ^ sh) :
    (p <<< (1 : U32)).toNat = 2 ^ (sh + 1) := by
  rw [UInt32.toNat_shiftLeft]
  have h1 : (1 : U32).toNat % 32 = 1 := by decide
  rw [h1, Nat.shiftLeft_eq, hp, Nat.pow_succ]
  have hlt : 2 ^ sh * 2 < 2 ^ 32 := by
    have : 2 ^ sh < 2 ^ 20 := Nat.pow_lt_pow_right (by omega) hsh
    omega
  exact Nat.mod_eq_of_lt hlt

private theorem choose_loop1_inv :
    ∀ (k : Nat) (fuel : Nat) (bs p sh : U32),
      4 ≤ sh.toNat → sh.toNat ≤ 20 →
      k = 20 - sh.toNat →
      k + 1 ≤ fuel →
      p.toNat = 2 ^ sh.toNat →
      ∃ p' sh' : U32,
        whileLoop fuel chooseLoop1Cond chooseLoop1Body ((0 : U32), bs, (0 : I64), (0 : I64), p, sh, (0 : U32)) =
          Result.ok (LoopOut.done ((0 : U32), bs, (0 : I64), (0 : I64), p', sh', (0 : U32))) ∧
        4 ≤ sh'.toNat ∧ sh'.toNat ≤ 20 ∧ p'.toNat = 2 ^ sh'.toNat ∧
        (bs.toNat ≤ 1048576 → bs.toNat ≤ p'.toNat) := by
  intro k
  induction k with
  | zero =>
    intro fuel bs p sh hsh4 hsh20 hk hfuel hp
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hsh_eq : sh.toNat = 20 := by omega
    have hp_eq : p.toNat = 1048576 := by rw [hp, hsh_eq]
    have hshl20 : u32Shl (1 : U32) (20 : U32) = Result.ok (1048576 : U32) := by decide
    have hnotlt : decide (p < (1048576 : U32)) = false := by
      apply decide_eq_false; intro hc; have := UInt32.lt_iff_toNat_lt.mp hc
      have h20 : (1048576 : U32).toNat = 1048576 := by decide
      rw [h20] at this; omega
    refine ⟨p, sh, ?_, hsh4, hsh20, hp, fun hbs => by omega⟩
    rw [whileLoop]
    by_cases hltbs : p < bs
    · simp [chooseLoop1Cond, hltbs, hshl20, hnotlt, result_bind_ok, result_pure]
    · simp [chooseLoop1Cond, hltbs, result_pure, result_bind_ok]
  | succ k ih =>
    intro fuel bs p sh hsh4 hsh20 hk hfuel hp
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hshl20 : u32Shl (1 : U32) (20 : U32) = Result.ok (1048576 : U32) := by decide
    have hplt20 : p < (1048576 : U32) := by
      apply UInt32.lt_iff_toNat_lt.mpr
      have : 2 ^ sh.toNat < 2 ^ 20 := Nat.pow_lt_pow_right (by omega) (by omega)
      have h20 : (1048576 : U32).toNat = 2 ^ 20 := by decide
      rw [hp, h20]; exact this
    by_cases hltbs : p < bs
    · have hstep : whileLoop (f + 1) chooseLoop1Cond chooseLoop1Body
          ((0 : U32), bs, (0 : I64), (0 : I64), p, sh, (0 : U32)) =
        whileLoop f chooseLoop1Cond chooseLoop1Body
          ((0 : U32), bs, (0 : I64), (0 : I64), p <<< (1 : U32), sh + (1 : U32), (0 : U32)) := by
        rw [whileLoop]
        simp only [chooseLoop1Cond, chooseLoop1Body, hltbs, ↓reduceIte, hshl20, result_bind_ok,
          result_pure, decide_eq_true hplt20, Bool.not_true, Bool.false_eq_true,
          u32Shl_ok (show (1 : U32).toNat < 32 by decide)]
      have hsh1_nat : (sh + (1 : U32)).toNat = sh.toNat + 1 := by
        rw [UInt32.toNat_add]
        have h1 : (1 : U32).toNat = 1 := by decide
        rw [h1]; exact Nat.mod_eq_of_lt (by omega)
      have hp1 := u32_pow2_shl1 (p := p) (sh := sh.toNat) (by omega) hp
      obtain ⟨p', sh', hrec, h4', h20', hp', hbs'⟩ := ih f bs (p <<< (1 : U32)) (sh + (1 : U32))
        (by rw [hsh1_nat]; omega) (by rw [hsh1_nat]; omega)
        (by rw [hsh1_nat]; omega) (by omega) (by rw [hsh1_nat]; exact hp1)
      exact ⟨p', sh', hstep.trans hrec, h4', h20', hp', hbs'⟩
    · have hgebs : bs.toNat ≤ p.toNat := by
        have : ¬ (p.toNat < bs.toNat) := fun hc => hltbs (UInt32.lt_iff_toNat_lt.mpr hc)
        omega
      refine ⟨p, sh, ?_, hsh4, hsh20, hp, fun _ => hgebs⟩
      rw [whileLoop]
      simp [chooseLoop1Cond, hltbs, result_pure, result_bind_ok]

private theorem choose_loop2_inv (span : U64) (hspan_lo : 1 ≤ span.toNat) (hspan_hi : span.toNat < 2 ^ 32) :
    ∀ (k : Nat) (fuel : Nat) (bs p sh : U32),
      4 ≤ sh.toNat → sh.toNat ≤ 20 →
      k = 20 - sh.toNat →
      k + 1 ≤ fuel →
      p.toNat = 2 ^ sh.toNat →
      ∃ p' sh' : U32, ∃ nb' nw' : I64,
        whileLoop fuel chooseLoop2Cond chooseLoop2Body
          ((0 : U32), bs, (0 : I64), (0 : I64), p, sh, (0 : U32), span) =
          Result.ok (LoopOut.ret (p', sh', nb', nw')) ∧
        4 ≤ sh'.toNat ∧ sh'.toNat ≤ 20 ∧
        p'.toNat = 2 ^ sh'.toNat ∧
        p.toNat ≤ p'.toNat ∧
        nb'.toInt = (((span.toNat + p'.toNat - 1) / p'.toNat : Nat) : Int) ∧
        nw'.toInt = (((nb'.toInt.toNat + 63) / 64 : Nat) : Int) ∧
        (nw'.toInt ≤ 4096 ∨ p' = (1048576 : U32)) := by
  intro k
  induction k with
  | zero =>
    intro fuel bs p sh hsh4 hsh20 hk hfuel hp
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hsh_eq : sh.toNat = 20 := by omega
    have hp_eq : p.toNat = 1048576 := by rw [hp, hsh_eq]
    have hp_u32 : p = (1048576 : U32) := UInt32.toNat_inj.mp hp_eq
    have hp_ne0 : u32ToU64 p ≠ (0 : U64) := fun hc => by
      have := congrArg UInt64.toNat hc
      rw [u32ToU64_toNat] at this
      have h0 : (0 : U64).toNat = 0 := by decide
      omega
    have hadd : (span + u32ToU64 p).toNat = span.toNat + p.toNat := by
      rw [UInt64.toNat_add, u32ToU64_toNat]; exact Nat.mod_eq_of_lt (by omega)
    have hle1 : (1 : U64) ≤ span + u32ToU64 p := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [hadd]
      have h1 : (1 : U64).toNat = 1 := by decide
      omega
    have hnum_nat : ((span + u32ToU64 p) - (1 : U64)).toNat = span.toNat + p.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le (span + u32ToU64 p) (1 : U64) hle1, hadd]; rfl
    have hdiv_nat : (((span + u32ToU64 p) - (1 : U64)) / u32ToU64 p).toNat =
        (span.toNat + p.toNat - 1) / p.toNat := by
      rw [UInt64.toNat_div, hnum_nat, u32ToU64_toNat]
    have hdiv_lt : (span.toNat + p.toNat - 1) / p.toNat < 2 ^ 30 := by
      apply Nat.div_lt_of_lt_mul; omega
    let nb : I64 := u64ToI64 (((span + u32ToU64 p) - (1 : U64)) / u32ToU64 p)
    have hnb_i : nb.toInt = (((span.toNat + p.toNat - 1) / p.toNat : Nat) : Int) := by
      dsimp only [nb]
      rw [u64ToI64_toInt_of_lt (by rw [hdiv_nat]; omega), hdiv_nat]
    have hnb63_i : (nb + (63 : I64)).toInt = nb.toInt + 63 := by
      have h63 : (63 : I64).toInt = 63 := by decide
      rw [i64_add_toInt_of_range (by rw [hnb_i, h63]; omega) (by rw [hnb_i, h63]; omega), h63]
    let nw : I64 := Int64.ofInt ((nb + (63 : I64)).toInt.tdiv (64 : I64).toInt)
    have hnw_i : nw.toInt = (((nb.toInt.toNat + 63) / 64 : Nat) : Int) := by
      dsimp only [nw]
      have h64 : (64 : I64).toInt = 64 := by decide
      rw [hnb63_i, h64]
      have htdiv : (nb.toInt + 63).tdiv 64 = (((nb.toInt.toNat + 63) / 64 : Nat) : Int) := by
        rw [Int.tdiv_eq_ediv_of_nonneg (by rw [hnb_i]; omega)]
        have : nb.toInt + 63 = ((nb.toInt.toNat + 63 : Nat) : Int) := by rw [hnb_i]; omega
        rw [this]; rfl
      rw [htdiv]
      exact i64_ofInt_toInt_of_range (by omega) (by rw [hnb_i]; omega)
    have hshl20 : u32Shl (1 : U32) (20 : U32) = Result.ok (1048576 : U32) := by decide
    have hge20 : p ≥ (1048576 : U32) := by rw [hp_u32]; decide
    refine ⟨p, sh, nb, nw, ?_, hsh4, hsh20, hp, Nat.le_refl _, hnb_i, hnw_i, Or.inr hp_u32⟩
    rw [whileLoop]
    simp only [chooseLoop2Cond, chooseLoop2Body, result_pure, result_bind_ok, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, u64Div_ok hp_ne0, i64Div_ok_64]
    by_cases hle : nw ≤ (4096 : I64)
    · simp only [nb, nw, hle, ↓reduceIte, result_pure, result_bind_ok]
    · simp only [nb, nw, hle, ↓reduceIte, hshl20, decide_eq_true hge20, result_bind_ok, result_pure]
  | succ k ih =>
    intro fuel bs p sh hsh4 hsh20 hk hfuel hp
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have hp_ge16 : 16 ≤ p.toNat := by
      have : 2 ^ 4 ≤ 2 ^ sh.toNat := Nat.pow_le_pow_right (by omega) hsh4
      omega
    have hp_lt20 : p.toNat < 2 ^ 20 := by
      have : 2 ^ sh.toNat < 2 ^ 20 := Nat.pow_lt_pow_right (by omega) (by omega)
      omega
    have hp_ne0 : u32ToU64 p ≠ (0 : U64) := fun hc => by
      have := congrArg UInt64.toNat hc
      rw [u32ToU64_toNat] at this
      have h0 : (0 : U64).toNat = 0 := by decide
      omega
    have hadd : (span + u32ToU64 p).toNat = span.toNat + p.toNat := by
      rw [UInt64.toNat_add, u32ToU64_toNat]; exact Nat.mod_eq_of_lt (by omega)
    have hle1 : (1 : U64) ≤ span + u32ToU64 p := by
      apply UInt64.le_iff_toNat_le.mpr
      rw [hadd]
      have h1 : (1 : U64).toNat = 1 := by decide
      omega
    have hnum_nat : ((span + u32ToU64 p) - (1 : U64)).toNat = span.toNat + p.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le (span + u32ToU64 p) (1 : U64) hle1, hadd]; rfl
    have hdiv_nat : (((span + u32ToU64 p) - (1 : U64)) / u32ToU64 p).toNat =
        (span.toNat + p.toNat - 1) / p.toNat := by
      rw [UInt64.toNat_div, hnum_nat, u32ToU64_toNat]
    have hdiv_lt : (span.toNat + p.toNat - 1) / p.toNat < 2 ^ 30 := by
      apply Nat.div_lt_of_lt_mul
      have hmul : 2 ^ 30 * 16 ≤ 2 ^ 30 * p.toNat := Nat.mul_le_mul_left (2 ^ 30) hp_ge16
      omega
    let nb : I64 := u64ToI64 (((span + u32ToU64 p) - (1 : U64)) / u32ToU64 p)
    have hnb_i : nb.toInt = (((span.toNat + p.toNat - 1) / p.toNat : Nat) : Int) := by
      dsimp only [nb]
      rw [u64ToI64_toInt_of_lt (by rw [hdiv_nat]; omega), hdiv_nat]
    have hnb63_i : (nb + (63 : I64)).toInt = nb.toInt + 63 := by
      have h63 : (63 : I64).toInt = 63 := by decide
      rw [i64_add_toInt_of_range (by rw [hnb_i, h63]; omega) (by rw [hnb_i, h63]; omega), h63]
    let nw : I64 := Int64.ofInt ((nb + (63 : I64)).toInt.tdiv (64 : I64).toInt)
    have hnw_i : nw.toInt = (((nb.toInt.toNat + 63) / 64 : Nat) : Int) := by
      dsimp only [nw]
      have h64 : (64 : I64).toInt = 64 := by decide
      rw [hnb63_i, h64]
      have htdiv : (nb.toInt + 63).tdiv 64 = (((nb.toInt.toNat + 63) / 64 : Nat) : Int) := by
        rw [Int.tdiv_eq_ediv_of_nonneg (by rw [hnb_i]; omega)]
        have : nb.toInt + 63 = ((nb.toInt.toNat + 63 : Nat) : Int) := by rw [hnb_i]; omega
        rw [this]; rfl
      rw [htdiv]
      exact i64_ofInt_toInt_of_range (by omega) (by rw [hnb_i]; omega)
    have hshl20 : u32Shl (1 : U32) (20 : U32) = Result.ok (1048576 : U32) := by decide
    have hnotge20 : ¬ (p ≥ (1048576 : U32)) := by
      intro hc; have := UInt32.le_iff_toNat_le.mp hc
      have h20 : (1048576 : U32).toNat = 2 ^ 20 := by decide
      rw [h20] at this; omega
    by_cases hle : nw ≤ (4096 : I64)
    · have hnw4096 : nw.toInt ≤ 4096 := by
        have := Int64.le_iff_toInt_le.mp hle
        have h4096 : (4096 : I64).toInt = 4096 := by decide
        omega
      refine ⟨p, sh, nb, nw, ?_, hsh4, hsh20, hp, Nat.le_refl _, hnb_i, hnw_i, Or.inl hnw4096⟩
      rw [whileLoop]
      simp only [chooseLoop2Cond, chooseLoop2Body, result_pure, result_bind_ok, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, u64Div_ok hp_ne0, i64Div_ok_64, nb, nw, hle]
    · have hstep : whileLoop (f + 1) chooseLoop2Cond chooseLoop2Body
          ((0 : U32), bs, (0 : I64), (0 : I64), p, sh, (0 : U32), span) =
        whileLoop f chooseLoop2Cond chooseLoop2Body
          ((0 : U32), bs, (0 : I64), (0 : I64), p <<< (1 : U32), sh + (1 : U32), (0 : U32), span) := by
        rw [whileLoop]
        simp only [chooseLoop2Cond, chooseLoop2Body, result_pure, result_bind_ok, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, u64Div_ok hp_ne0, i64Div_ok_64, nb, nw, hle, hshl20,
          decide_eq_false hnotge20, u32Shl_ok (show (1 : U32).toNat < 32 by decide)]
      have hsh1_nat : (sh + (1 : U32)).toNat = sh.toNat + 1 := by
        rw [UInt32.toNat_add]
        have h1 : (1 : U32).toNat = 1 := by decide
        rw [h1]; exact Nat.mod_eq_of_lt (by omega)
      have hp1 := u32_pow2_shl1 (p := p) (sh := sh.toNat) (by omega) hp
      obtain ⟨p', sh', nb', nw', hrec, h4', h20', hp', hple', hnb', hnw', hbud'⟩ :=
        ih f bs (p <<< (1 : U32)) (sh + (1 : U32))
          (by rw [hsh1_nat]; omega) (by rw [hsh1_nat]; omega)
          (by rw [hsh1_nat]; omega) (by omega) (by rw [hsh1_nat]; exact hp1)
      have hp_le_p1 : p.toNat ≤ (p <<< (1 : U32)).toNat := by
        rw [hp1, hp, Nat.pow_succ]; omega
      exact ⟨p', sh', nb', nw', hstep.trans hrec, h4', h20', hp', Nat.le_trans hp_le_p1 hple', hnb', hnw', hbud'⟩

/-- Theorem 15 (`compact.odin:choose_data_block_params` — FIXED):
    1. Exact zero return on degenerate ranges `data_max ≤ data_min`.
    2. Universal UB-freedom, power-of-two/mask-budget invariants, AND signed-safe clamping
       across ALL `data_min < data_max` and ALL `req_block_size : I64` (`fuel ≥ 17`):
       - `req ≥ 1048576` (incl. `2^32`, `i64MaxInt`) clamps cleanly to `bs = 1048576, sh = 20`;
       - `req < 16` (incl. `-1`, `i64MinInt`) defaults to `bs0 = 256` (so `bs ≥ 256`);
       - `16 ≤ req < 1048576` converts without `u32` truncation (`req ≤ bs`).
    3. Concrete confirmation on the 2 formerly-buggy inputs: `-1 -> 256`, `2^32 -> 1048576`. -/
theorem choose_data_block_params_invariants_and_clamping_fixed :
    (∀ (fuel : Nat) (data_min data_max : U32) (req : I64),
      data_max ≤ data_min →
      choose_data_block_params fuel data_min data_max req =
        Result.ok ((0 : U32), (0 : U32), (0 : I64), (0 : I64))) ∧
    (∀ (fuel : Nat), 17 ≤ fuel → ∀ (data_min data_max : U32) (req : I64),
      data_min < data_max →
      ∃ bs sh : U32, ∃ nb nw : I64,
        choose_data_block_params fuel data_min data_max req = Result.ok (bs, sh, nb, nw) ∧
        4 ≤ sh.toNat ∧ sh.toNat ≤ 20 ∧
        bs.toNat = 2 ^ sh.toNat ∧
        nb.toInt = ((((data_max - data_min).toNat + bs.toNat - 1) / bs.toNat : Nat) : Int) ∧
        nw.toInt = (((nb.toInt.toNat + 63) / 64 : Nat) : Int) ∧
        (nw.toInt ≤ 4096 ∨ bs = (1048576 : U32)) ∧
        (1048576 ≤ req.toInt → bs = (1048576 : U32) ∧ sh = (20 : U32)) ∧
        (req.toInt < 16 → 256 ≤ bs.toNat) ∧
        (16 ≤ req.toInt → req.toInt < 1048576 → req.toInt ≤ (bs.toNat : Int))) ∧
    (choose_data_block_params 20 (0 : U32) (1000 : U32) (-((1 : I64))) =
      Result.ok ((256 : U32), (8 : U32), (4 : I64), (1 : I64)) ∧
     choose_data_block_params 20 (0 : U32) (1000 : U32) (Int64.ofInt (2 ^ 32)) =
      Result.ok ((1048576 : U32), (20 : U32), (1 : I64), (1 : I64))) := by
  refine ⟨?_, ?_, ⟨by decide, by decide⟩⟩
  · intro fuel data_min data_max req hle
    unfold choose_data_block_params
    simp [hle, result_pure]
  · intro fuel hfuel data_min data_max req hlt
    have hlt_nat : data_min.toNat < data_max.toNat := UInt32.lt_iff_toNat_lt.mp hlt
    have hnotle : ¬ (data_max ≤ data_min) := by
      intro hc; have := UInt32.le_iff_toNat_le.mp hc; omega
    have hspan_nat : (u32ToU64 (data_max - data_min)).toNat = (data_max - data_min).toNat :=
      u32ToU64_toNat _
    have hle_min : data_min ≤ data_max := UInt32.le_iff_toNat_le.mpr (by omega)
    have hsub_pos : 1 ≤ (data_max - data_min).toNat := by
      rw [UInt32.toNat_sub_of_le data_max data_min hle_min]; omega
    have hsub_lt : (data_max - data_min).toNat < 2 ^ 32 := UInt32.toNat_lt _
    have hi64_20 : i64Shl (1 : I64) (20 : I64) = Result.ok (1048576 : I64) := by decide
    have hu32_20 : u32Shl (1 : U32) (20 : U32) = Result.ok (1048576 : U32) := by decide
    have h20_i : (1048576 : I64).toInt = 1048576 := by decide
    have h16_i : (16 : I64).toInt = 16 := by decide
    let bs0 : U32 :=
      if req ≥ (1048576 : I64) then (1048576 : U32)
      else if req ≥ (16 : I64) then i64ToU32 req
      else (256 : U32)
    have hbs0_le : bs0.toNat ≤ 1048576 := by
      dsimp only [bs0]
      by_cases hhi : req ≥ (1048576 : I64)
      · simp only [hhi, ↓reduceIte]; decide
      · by_cases hlo : req ≥ (16 : I64)
        · have hge16 : 16 ≤ req.toInt := by have := Int64.le_iff_toInt_le.mp hlo; omega
          have hlt20 : req.toInt < 1048576 := by
            by_cases hc : req.toInt < 1048576
            · exact hc
            · exfalso; apply hhi; exact Int64.le_iff_toInt_le.mpr (by omega)
          simp only [hhi, hlo, ↓reduceIte]
          rw [i64ToU32_toNat_of_range (by omega) (by omega)]; omega
        · simp only [hhi, hlo, ↓reduceIte]; decide
    obtain ⟨p1, sh1, hl1, hsh1_4, hsh1_20, hp1, hbs0_p1⟩ :=
      choose_loop1_inv 16 fuel bs0 (16 : U32) (4 : U32) (by decide) (by decide) (by decide) (by omega) (by decide)
    obtain ⟨p2, sh2, nb2, nw2, hl2, hsh2_4, hsh2_20, hp2, hp1_p2, hnb2, hnw2, hbud2⟩ :=
      choose_loop2_inv (u32ToU64 (data_max - data_min))
        (by rw [hspan_nat]; exact hsub_pos) (by rw [hspan_nat]; exact hsub_lt)
        (20 - sh1.toNat) fuel bs0 p1 sh1 hsh1_4 hsh1_20 rfl (by omega) hp1
    have hbs0_p2 : bs0.toNat ≤ p2.toNat := Nat.le_trans (hbs0_p1 hbs0_le) hp1_p2
    have hp2_le20 : p2.toNat ≤ 1048576 := by
      have : 2 ^ sh2.toNat ≤ 2 ^ 20 := Nat.pow_le_pow_right (by omega) hsh2_20
      omega
    refine ⟨p2, sh2, nb2, nw2, ?_, hsh2_4, hsh2_20, hp2, ?_, hnw2, hbud2, ?_, ?_, ?_⟩
    · unfold choose_data_block_params
      simp only [hnotle, ↓reduceIte, hi64_20, result_bind_ok]
      have hbody : ∀ (b : U32), b = bs0 →
          (whileLoop fuel chooseLoop1Cond chooseLoop1Body ((0 : U32), b, (0 : I64), (0 : I64), (16 : U32), (4 : U32), (0 : U32)) >>=
            fun x => match x with
            | .ret r => return r
            | .done st =>
              whileLoop fuel chooseLoop2Cond chooseLoop2Body
                  (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2, u32ToU64 (data_max - data_min)) >>=
                fun y => match y with
                | .ret r => return r
                | .done _ => Result.ub "unreachable end of procedure") = Result.ok (p2, sh2, nb2, nw2) := by
        intro b hb; subst hb
        rw [hl1]; simp only [result_bind_ok]
        rw [hl2]; rfl
      by_cases hhi : req ≥ (1048576 : I64)
      · simp only [hhi, ↓reduceIte, hu32_20, result_bind_ok, result_pure]
        exact hbody (1048576 : U32) (by simp [bs0, hhi])
      · by_cases hlo : req ≥ (16 : I64)
        · simp only [hhi, hlo, ↓reduceIte, result_pure, result_bind_ok]
          exact hbody (i64ToU32 req) (by simp [bs0, hhi, hlo])
        · simp only [hhi, hlo, ↓reduceIte, result_pure, result_bind_ok]
          exact hbody (256 : U32) (by simp [bs0, hhi, hlo])
    · rw [hspan_nat] at hnb2; exact hnb2
    · intro hge
      have hhi : req ≥ (1048576 : I64) := Int64.le_iff_toInt_le.mpr (by omega)
      have hbs0_eq : bs0.toNat = 1048576 := by dsimp only [bs0]; simp [hhi]
      have hp2_eq : p2.toNat = 1048576 := by omega
      have hsh2_eq : sh2.toNat = 20 := by
        by_cases hne : sh2.toNat = 20
        · exact hne
        · exfalso
          have hlt20 : sh2.toNat < 20 := by omega
          have : 2 ^ sh2.toNat < 2 ^ 20 := Nat.pow_lt_pow_right (by omega) hlt20
          omega
      exact ⟨UInt32.toNat_inj.mp hp2_eq, UInt32.toNat_inj.mp hsh2_eq⟩
    · intro hlt16
      have hhi : ¬ (req ≥ (1048576 : I64)) := fun hc => by have := Int64.le_iff_toInt_le.mp hc; omega
      have hlo : ¬ (req ≥ (16 : I64)) := fun hc => by have := Int64.le_iff_toInt_le.mp hc; omega
      have hbs0_eq : bs0.toNat = 256 := by dsimp only [bs0]; simp [hhi, hlo]
      omega
    · intro hge16 hlt20
      have hhi : ¬ (req ≥ (1048576 : I64)) := fun hc => by have := Int64.le_iff_toInt_le.mp hc; omega
      have hlo : req ≥ (16 : I64) := Int64.le_iff_toInt_le.mpr (by omega)
      have hbs0_eq : bs0.toNat = req.toInt.toNat := by
        dsimp only [bs0]; simp only [hhi, hlo, ↓reduceIte]
        exact i64ToU32_toNat_of_range (by omega) (by omega)
      omega

end TinyQueryVerified.Stage32WasmShakeCoreProof
