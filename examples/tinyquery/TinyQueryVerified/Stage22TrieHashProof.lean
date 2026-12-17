import LeadinTrusted.Semantics
import TinyQueryVerified.Stage22TrieHashCaptured
import TinyQueryVerified.Stage22TrieHashSpec

open LeadinTrusted
open TinyQueryVerified.Stage22TrieHashCaptured
open TinyQueryVerified.Stage22TrieHashSpec

namespace TinyQueryVerified.Stage22TrieHashProof

/-! ### Part 1: Algebraic BitVec / UInt64 / Int64 helper lemmas -/

private theorem bv64_shiftRight_eq_zero_of_ge {x : BitVec 64} {n : Nat} (hn : 64 ≤ n) :
    x >>> n = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_zero, Nat.shiftRight_eq_div_pow]
  exact Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hn))

private theorem bv64_shiftRight_xor (a b : BitVec 64) (n : Nat) :
    (a ^^^ b) >>> n = (a >>> n) ^^^ (b >>> n) := by
  ext i hi
  simp [BitVec.getElem_ushiftRight, BitVec.getElem_xor]

private theorem bv64_shiftRight_add (a : BitVec 64) (m n : Nat) :
    (a >>> m) >>> n = a >>> (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight]
  rw [Nat.shiftRight_add]

private theorem bv64_unXorShift_left (k : Nat) (hk3 : 64 ≤ 3 * k) (x : BitVec 64) :
    let y := x ^^^ (x >>> k)
    let y1 := y ^^^ (y >>> k)
    y1 ^^^ (y1 >>> (2 * k)) = x := by
  dsimp only
  have h1 : (x ^^^ (x >>> k)) >>> k = (x >>> k) ^^^ (x >>> (2 * k)) := by
    rw [bv64_shiftRight_xor, bv64_shiftRight_add]
    have : k + k = 2 * k := by omega
    rw [this]
  have hy1 : (x ^^^ (x >>> k)) ^^^ ((x ^^^ (x >>> k)) >>> k) = x ^^^ (x >>> (2 * k)) := by
    rw [h1, ← BitVec.xor_assoc, BitVec.xor_assoc x (x >>> k) (x >>> k),
        BitVec.xor_self, BitVec.xor_zero]
  rw [hy1]
  have h2 : (x ^^^ (x >>> (2 * k))) >>> (2 * k) = (x >>> (2 * k)) ^^^ (x >>> (4 * k)) := by
    rw [bv64_shiftRight_xor, bv64_shiftRight_add]
    have : 2 * k + 2 * k = 4 * k := by omega
    rw [this]
  have h4 : x >>> (4 * k) = 0#64 := bv64_shiftRight_eq_zero_of_ge (by omega)
  rw [h2, h4, BitVec.xor_zero, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem bv64_unXorShift_right (k : Nat) (hk3 : 64 ≤ 3 * k) (y : BitVec 64) :
    let y1 := y ^^^ (y >>> k)
    let x := y1 ^^^ (y1 >>> (2 * k))
    x ^^^ (x >>> k) = y := by
  dsimp only
  have h3y : y >>> (3 * k) = 0#64 := bv64_shiftRight_eq_zero_of_ge hk3
  have hy1k : (y ^^^ (y >>> k)) >>> k = (y >>> k) ^^^ (y >>> (2 * k)) := by
    rw [bv64_shiftRight_xor, bv64_shiftRight_add]
    have : k + k = 2 * k := by omega
    rw [this]
  have hy12k : (y ^^^ (y >>> k)) >>> (2 * k) = y >>> (2 * k) := by
    rw [bv64_shiftRight_xor, bv64_shiftRight_add]
    have : k + 2 * k = 3 * k := by omega
    rw [this, h3y, BitVec.xor_zero]
  have h2k_k : (y >>> (2 * k)) >>> k = 0#64 := by
    rw [bv64_shiftRight_add]
    have : 2 * k + k = 3 * k := by omega
    rw [this, h3y]
  rw [hy12k, bv64_shiftRight_xor, hy1k, h2k_k, BitVec.xor_zero]
  rw [BitVec.xor_assoc (y ^^^ (y >>> k)) (y >>> (2 * k)),
      BitVec.xor_comm (y >>> (2 * k)) ((y >>> k) ^^^ (y >>> (2 * k))),
      BitVec.xor_assoc (y >>> k) (y >>> (2 * k)) (y >>> (2 * k)),
      BitVec.xor_self, BitVec.xor_zero,
      BitVec.xor_assoc y (y >>> k) (y >>> k),
      BitVec.xor_self, BitVec.xor_zero]

private theorem u64_shiftRight_toBitVec (x k : U64) (hk : k.toNat < 64) :
    (x >>> k).toBitVec = x.toBitVec >>> k.toNat := by
  have hmod : k.toNat % 64 = k.toNat := Nat.mod_eq_of_lt hk
  change x.toBitVec >>> (k.toBitVec % 64#64) = x.toBitVec >>> k.toNat
  simp [BitVec.ushiftRight_eq', hmod]

private theorem unXorShift64_left (k : U64) (hk2 : 2 * k.toNat < 64) (hk3 : 64 ≤ 3 * k.toNat)
    (x : U64) :
    unXorShift64 k (x ^^^ (x >>> k)) = x := by
  apply UInt64.eq_of_toBitVec_eq
  have hk : k.toNat < 64 := by omega
  have hkk : (k + k).toNat = 2 * k.toNat := by
    rw [UInt64.toNat_add]
    have : k.toNat + k.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]
    omega
  have hkk_lt : (k + k).toNat < 64 := by omega
  simp only [unXorShift64, UInt64.toBitVec_xor, u64_shiftRight_toBitVec _ k hk,
    u64_shiftRight_toBitVec _ (k + k) hkk_lt, hkk]
  exact bv64_unXorShift_left k.toNat hk3 x.toBitVec

private theorem unXorShift64_right (k : U64) (hk2 : 2 * k.toNat < 64) (hk3 : 64 ≤ 3 * k.toNat)
    (y : U64) :
    unXorShift64 k y ^^^ (unXorShift64 k y >>> k) = y := by
  apply UInt64.eq_of_toBitVec_eq
  have hk : k.toNat < 64 := by omega
  have hkk : (k + k).toNat = 2 * k.toNat := by
    rw [UInt64.toNat_add]
    have : k.toNat + k.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]
    omega
  have hkk_lt : (k + k).toNat < 64 := by omega
  simp only [unXorShift64, UInt64.toBitVec_xor, u64_shiftRight_toBitVec _ k hk,
    u64_shiftRight_toBitVec _ (k + k) hkk_lt, hkk]
  exact bv64_unXorShift_right k.toNat hk3 y.toBitVec

private theorem smC1_mul_inv : smC1 * smC1Inv = (1 : U64) := rfl
private theorem smC1Inv_mul : smC1Inv * smC1 = (1 : U64) := rfl
private theorem smC2_mul_inv : smC2 * smC2Inv = (1 : U64) := rfl
private theorem smC2Inv_mul : smC2Inv * smC2 = (1 : U64) := rfl
private theorem smGamma_mul_inv : smGamma * smGammaInv = (1 : U64) := rfl

private theorem u64_mul_cancel_right (x c ci : U64) (h : c * ci = 1) :
    (x * c) * ci = x := by
  rw [UInt64.mul_assoc, h, UInt64.mul_one]

private theorem u64_xor_cancel_right (a b : U64) : (a ^^^ b) ^^^ b = a := by
  apply UInt64.eq_of_toBitVec_eq
  simp [BitVec.xor_assoc]

private theorem i64ToU64_u64ToI64 (x : U64) : i64ToU64 (u64ToI64 x) = x := by
  apply UInt64.eq_of_toBitVec_eq
  rfl

private theorem u64ToI64_i64ToU64 (x : I64) : u64ToI64 (i64ToU64 x) = x := by
  cases x
  rfl

private theorem i64_eq_of_toBitVec_eq {a b : I64} (h : a.toBitVec = b.toBitVec) : a = b := by
  cases a with | ofUInt64 ua =>
  cases b with | ofUInt64 ub =>
  have hu : ua = ub := UInt64.eq_of_toBitVec_eq h
  exact congrArg Int64.ofUInt64 hu

private theorem i32ToU32_u32ToU64_inj {p1 p2 : I32}
    (h : u32ToU64 (i32ToU32 p1) = u32ToU64 (i32ToU32 p2)) : p1 = p2 := by
  cases p1 with | ofUInt32 u1 =>
  cases p2 with | ofUInt32 u2 =>
  have hnat : u1.toNat = u2.toNat := by
    have := congrArg UInt64.toNat h
    simpa [u32ToU64, i32ToU32] using this
  have hbv : u1.toBitVec = u2.toBitVec := BitVec.eq_of_toNat_eq hnat
  have hu : u1 = u2 := UInt32.eq_of_toBitVec_eq hbv
  exact congrArg Int32.ofUInt32 hu

private theorem i64_toInt_bounds (x : I64) : i64MinInt ≤ x.toInt ∧ x.toInt ≤ i64MaxInt := by
  have h1 := x.toBitVec.le_toInt
  have h2 := x.toBitVec.toInt_lt
  change -(2 ^ 63 : Int) ≤ x.toBitVec.toInt ∧ x.toBitVec.toInt ≤ 2 ^ 63 - 1
  omega

private theorem i64_toInt_ofInt_eq {z : Int} (hlo : i64MinInt ≤ z) (hhi : z ≤ i64MaxInt) :
    (Int64.ofInt z).toInt = z := by
  rw [Int64.toInt_ofInt]
  have hsz : (Int64.size : Int) = 2 ^ 64 := rfl
  unfold i64MinInt at hlo
  unfold i64MaxInt at hhi
  rw [Int.bmod_eq_of_le] <;> omega

private theorem i64_add_toInt {a b : I64}
    (hlo : i64MinInt ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt ≤ i64MaxInt) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]
  unfold i64MinInt at hlo
  unfold i64MaxInt at hhi
  rw [Int.bmod_eq_of_le] <;> omega

/-! ### Part 2: `splitmix64` exactness, explicit inverse, bijectivity, and golden vectors -/

theorem splitmix64_exact (x : U64) :
    splitmix64 x = .ok (splitmix64Spec x) := by
  simp [splitmix64, splitmix64Spec, smC1, smC2, u64Shr, bind, pure]

private theorem splitmix64Spec_left_inv (x : U64) :
    splitmix64Inv (splitmix64Spec x) = x := by
  simp only [splitmix64Spec, splitmix64Inv]
  rw [unXorShift64_left 31 (by decide) (by decide)]
  rw [u64_mul_cancel_right _ smC2 smC2Inv smC2_mul_inv]
  rw [unXorShift64_left 27 (by decide) (by decide)]
  rw [u64_mul_cancel_right _ smC1 smC1Inv smC1_mul_inv]
  rw [unXorShift64_left 30 (by decide) (by decide)]

private theorem splitmix64Spec_right_inv (y : U64) :
    splitmix64Spec (splitmix64Inv y) = y := by
  simp only [splitmix64Spec, splitmix64Inv]
  rw [unXorShift64_right 30 (by decide) (by decide)]
  rw [u64_mul_cancel_right _ smC1Inv smC1 smC1Inv_mul]
  rw [unXorShift64_right 27 (by decide) (by decide)]
  rw [u64_mul_cancel_right _ smC2Inv smC2 smC2Inv_mul]
  rw [unXorShift64_right 31 (by decide) (by decide)]

theorem splitmix64_left_inv (x y : U64) (h : splitmix64 x = .ok y) :
    splitmix64Inv y = x := by
  rw [splitmix64_exact] at h
  injection h with hEq
  rw [← hEq, splitmix64Spec_left_inv]

theorem splitmix64_right_inv (y : U64) :
    splitmix64 (splitmix64Inv y) = .ok y := by
  rw [splitmix64_exact, splitmix64Spec_right_inv]

theorem splitmix64_bijective :
    (∀ x y : U64, splitmix64 x = splitmix64 y → x = y) ∧
    (∀ y : U64, ∃ x : U64, splitmix64 x = .ok y) := by
  constructor
  · intro x y h
    rw [splitmix64_exact, splitmix64_exact] at h
    injection h with hEq
    have := congrArg splitmix64Inv hEq
    simpa [splitmix64Spec_left_inv] using this
  · intro y
    exact ⟨splitmix64Inv y, splitmix64_right_inv y⟩

theorem splitmix64_golden_vectors :
    splitmix64 0 = .ok 0 ∧
    splitmix64 1 = .ok 0x5692161d100b05e5 ∧
    splitmix64 smGamma = .ok 0xe220a8397b1dcdaf ∧
    splitmix64 0xffffffffffffffff = .ok 0xb4d055fcf2cbbd7b := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [splitmix64_exact] <;> rfl

/-! ### Part 3: `trie_hash` exactness, per-parent bijection in `key`, per-key injectivity in `parent` -/

theorem trie_hash_exact (parent : I32) (key : I64) :
    trie_hash parent key = .ok (trieHashSpec parent key) := by
  simp [trie_hash, trieHashSpec, smGamma, splitmix64_exact]

theorem trie_hash_bijective_in_key (parent : I32) :
    (∀ k1 k2 : I64, trie_hash parent k1 = trie_hash parent k2 → k1 = k2) ∧
    (∀ h : U64, trie_hash parent (trieHashInvKey parent h) = .ok h) ∧
    (∀ k : I64, trieHashInvKey parent (trieHashSpec parent k) = k) := by
  have hLeft : ∀ k : I64, trieHashInvKey parent (trieHashSpec parent k) = k := by
    intro k
    simp only [trieHashInvKey, trieHashSpec, splitmix64Spec_left_inv,
      u64_xor_cancel_right, u64ToI64_i64ToU64]
  have hRight : ∀ h : U64, trie_hash parent (trieHashInvKey parent h) = .ok h := by
    intro h
    rw [trie_hash_exact]
    simp only [trieHashSpec, trieHashInvKey, i64ToU64_u64ToI64,
      u64_xor_cancel_right, splitmix64Spec_right_inv]
  refine ⟨?_, hRight, hLeft⟩
  intro k1 k2 h
  rw [trie_hash_exact, trie_hash_exact] at h
  injection h with hEq
  have := congrArg (trieHashInvKey parent) hEq
  simpa [hLeft] using this

theorem trie_hash_injective_in_parent (key : I64) (p1 p2 : I32)
    (h : trie_hash p1 key = trie_hash p2 key) : p1 = p2 := by
  rw [trie_hash_exact, trie_hash_exact] at h
  injection h with hEq
  have hSm := congrArg splitmix64Inv hEq
  simp only [trieHashSpec, splitmix64Spec_left_inv] at hSm
  have hXor : u32ToU64 (i32ToU32 p1) * smGamma = u32ToU64 (i32ToU32 p2) * smGamma := by
    have hx := congrArg (fun v => i64ToU64 key ^^^ v) hSm
    have hl : ∀ a b : U64, a ^^^ (a ^^^ b) = b := by
      intro a b
      apply UInt64.eq_of_toBitVec_eq
      simp [← BitVec.xor_assoc]
    simpa [hl] using hx
  have hMul := congrArg (fun v => v * smGammaInv) hXor
  simp only [u64_mul_cancel_right _ smGamma smGammaInv smGamma_mul_inv] at hMul
  exact i32ToU32_u32ToU64_inj hMul

/-- Sharpness witness: distinct `(parent, key)` pairs can collide across different parents
    (64-bit hash space over 96-bit `(parent, key)` inputs). -/
theorem trie_hash_cross_parent_collision :
    trie_hash (0 : I32) (u64ToI64 smGamma) = trie_hash (1 : I32) (0 : I64) ∧
    ((0 : I32), u64ToI64 smGamma) ≠ ((1 : I32), (0 : I64)) := by
  constructor
  · rw [trie_hash_exact, trie_hash_exact]
    rfl
  · decide

/-! ### Part 4: `yk_hash1` & `yk_hashn` exactness and bijectivity -/

theorem yk_hash1_exact (k : I64) :
    yk_hash1 k = .ok (ykHash1Spec k) := by
  simp [yk_hash1, ykHash1Spec, smGamma, splitmix64_exact]

theorem yk_hash1_bijective :
    (∀ k1 k2 : I64, yk_hash1 k1 = yk_hash1 k2 → k1 = k2) ∧
    (∀ h : U64, yk_hash1 (ykHash1Inv h) = .ok h) ∧
    (∀ k : I64, ykHash1Inv (ykHash1Spec k) = k) := by
  have hLeft : ∀ k : I64, ykHash1Inv (ykHash1Spec k) = k := by
    intro k
    simp only [ykHash1Inv, ykHash1Spec, splitmix64Spec_left_inv]
    have hsub : (i64ToU64 k + smGamma) - smGamma = i64ToU64 k := by
      apply UInt64.eq_of_toBitVec_eq
      simp
    rw [hsub, u64ToI64_i64ToU64]
  have hRight : ∀ h : U64, yk_hash1 (ykHash1Inv h) = .ok h := by
    intro h
    rw [yk_hash1_exact]
    simp only [ykHash1Spec, ykHash1Inv, i64ToU64_u64ToI64]
    have hadd : (splitmix64Inv h - smGamma) + smGamma = splitmix64Inv h := by
      apply UInt64.eq_of_toBitVec_eq
      simp
    rw [hadd, splitmix64Spec_right_inv]
  refine ⟨?_, hRight, hLeft⟩
  intro k1 k2 h
  rw [yk_hash1_exact, yk_hash1_exact] at h
  injection h with hEq
  have := congrArg ykHash1Inv hEq
  simpa [hLeft] using this

private theorem list_drop_eq_cons_of_lt {α : Type} (xs : List α) (i : Nat) (h : i < xs.length) :
    xs.drop i = xs[i] :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a tl ih =>
    cases i with
    | zero => simp
    | succ j =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact ih j (by simpa using h)

private theorem yk_hashn_aux (ks : OdinSlice I64) (idx : Nat) (h : U64) :
    sliceLoopAux (ρ := U64) ks idx h
      (fun (k : I64) (__idx_12 : I64) (__bst_13 : U64) => do
        let mut h : U64 := __bst_13
        let __asgn_14 : U64 := (← yk_hash1 (u64ToI64 (h ^^^ i64ToU64 k)))
        h := __asgn_14
        return LoopStep.cont h) =
    .ok (.done ((ks.toList.drop idx).foldl
      (fun acc k => ykHash1Spec (u64ToI64 (acc ^^^ i64ToU64 k))) h)) := by
  unfold sliceLoopAux
  split
  · rename_i hlt
    have hdrop : ks.toList.drop idx = ks[idx] :: ks.toList.drop (idx + 1) := by
      have h1 := list_drop_eq_cons_of_lt ks.toList idx (by simpa using hlt)
      simpa using h1
    rw [hdrop]
    simp only [yk_hash1_exact, List.foldl_cons, bind, pure]
    exact yk_hashn_aux ks (idx + 1) (ykHash1Spec (u64ToI64 (h ^^^ i64ToU64 ks[idx])))
  · rename_i hge
    have hnil : ks.toList.drop idx = [] := by
      rw [List.drop_eq_nil_iff]
      simpa using Nat.le_of_not_lt hge
    rw [hnil]
    rfl
termination_by ks.size - idx

theorem yk_hashn_exact (ks : OdinSlice I64) (hsz : (ks.size : Int) ≤ i64MaxInt) :
    yk_hashn ks = .ok (ykHashnList ks.toList) := by
  unfold yk_hashn
  have hgt : ¬ ((ks.size : Int) > i64MaxInt) := by omega
  simp only [sliceLoop, hgt, ↓reduceIte]
  rw [yk_hashn_aux ks 0 (5871781006564002453 : U64)]
  simp [ykHashnList, ykSeed, bind, pure]

theorem yk_hashn_append_step (ks : OdinSlice I64) (k : I64)
    (hsz : ((ks.push k).size : Int) ≤ i64MaxInt) :
    yk_hashn (ks.push k) =
      .ok (ykHash1Spec (u64ToI64 (ykHashnList ks.toList ^^^ i64ToU64 k))) := by
  rw [yk_hashn_exact (ks.push k) hsz]
  simp [ykHashnList, Array.toList_push, List.foldl_append]

theorem yk_hashn_last_elem_injective (ks : OdinSlice I64) (k1 k2 : I64)
    (hsz1 : ((ks.push k1).size : Int) ≤ i64MaxInt)
    (hsz2 : ((ks.push k2).size : Int) ≤ i64MaxInt)
    (h : yk_hashn (ks.push k1) = yk_hashn (ks.push k2)) : k1 = k2 := by
  rw [yk_hashn_append_step ks k1 hsz1, yk_hashn_append_step ks k2 hsz2] at h
  injection h with hEq
  have h1 := congrArg ykHash1Inv hEq
  have hInv := yk_hash1_bijective.2.2
  rw [hInv, hInv] at h1
  have h2 := congrArg i64ToU64 h1
  rw [i64ToU64_u64ToI64, i64ToU64_u64ToI64] at h2
  have h3 := congrArg (fun v => ykHashnList ks.toList ^^^ v) h2
  have hl : ∀ a b : U64, a ^^^ (a ^^^ b) = b := by
    intro a b
    apply UInt64.eq_of_toBitVec_eq
    simp [← BitVec.xor_assoc]
  rw [hl, hl] at h3
  have h4 := congrArg u64ToI64 h3
  simpa [u64ToI64_i64ToU64] using h4

/-! ### Part 5: `yk_key_eq_n` (`#no_bounds_check` universal safety + exactness, patched in Stage 23) -/

private theorem yk_key_eq_n_loop (ht_keys : OdinSlice I64) (baseI sI : I64) (tup : OdinSlice I64)
    (cur : Nat) (rem : Nat)
    (hbase0 : 0 ≤ baseI.toInt)
    (hht_max : (ht_keys.size : Int) ≤ i64MaxInt)
    (htup_max : (tup.size : Int) ≤ i64MaxInt)
    (hht_bound : baseI.toInt.toNat + cur + rem ≤ ht_keys.size)
    (htup_bound : cur + rem ≤ tup.size) :
    ∃ out : LoopOut (I64 × I64) OdinBool,
      rangeLoopNat (cur : Int) rem (baseI, sI)
        (fun (t : I64) (__bst_20 : I64 × I64) => do
          let (__bst_20_base, __bst_20_s) := __bst_20
          let mut base : I64 := __bst_20_base
          let mut s : I64 := __bst_20_s
          if ((← sliceGet ht_keys (base + t)) != (← sliceGet tup t)) then do
            return LoopStep.ret false
          return LoopStep.cont (base, s)) = .ok out ∧
      ((out = .done (baseI, sI) ∧
        ∀ i : Nat, cur ≤ i → i < cur + rem →
          ∀ (h1 : baseI.toInt.toNat + i < ht_keys.size) (h2 : i < tup.size),
            ht_keys[baseI.toInt.toNat + i]'h1 = tup[i]'h2) ∨
       (out = .ret false ∧
        ¬ ∀ i : Nat, cur ≤ i → i < cur + rem →
          ∀ (h1 : baseI.toInt.toNat + i < ht_keys.size) (h2 : i < tup.size),
            ht_keys[baseI.toInt.toNat + i]'h1 = tup[i]'h2)) := by
  induction rem generalizing cur with
  | zero =>
    refine ⟨.done (baseI, sI), rfl, Or.inl ⟨rfl, fun i h1 h2 => by omega⟩⟩
  | succ k ih =>
    unfold rangeLoopNat
    have hcur_toInt : (Int64.ofInt (cur : Int)).toInt = (cur : Int) :=
      i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by omega)
    have hbt_toInt : (baseI + Int64.ofInt (cur : Int)).toInt = baseI.toInt + (cur : Int) := by
      have hsum := i64_add_toInt (a := baseI) (b := Int64.ofInt (cur : Int))
        (by unfold i64MinInt; rw [hcur_toInt]; omega)
        (by rw [hcur_toInt]; omega)
      rw [hsum, hcur_toInt]
    have h1_lt : (baseI + Int64.ofInt (cur : Int)).toInt.toNat < ht_keys.size := by
      rw [hbt_toInt]; omega
    have h2_lt : (Int64.ofInt (cur : Int)).toInt.toNat < tup.size := by
      rw [hcur_toInt]; omega
    have hget1 : sliceGet ht_keys (baseI + Int64.ofInt (cur : Int)) =
        .ok (ht_keys[baseI.toInt.toNat + cur]'(by omega)) := by
      unfold sliceGet
      have hnn : ¬ ((baseI + Int64.ofInt (cur : Int)).toInt < 0) := by rw [hbt_toInt]; omega
      simp only [hnn, ↓reduceDIte, h1_lt]
      congr 2
      rw [hbt_toInt]; omega
    have hget2 : sliceGet tup (Int64.ofInt (cur : Int)) =
        .ok (tup[cur]'(by omega)) := by
      unfold sliceGet
      have hnn : ¬ ((Int64.ofInt (cur : Int)).toInt < 0) := by rw [hcur_toInt]; omega
      simp only [hnn, ↓reduceDIte, h2_lt]
      congr 2
      rw [hcur_toInt]; omega
    simp only [hget1, hget2, bind, pure]
    by_cases heq : ht_keys[baseI.toInt.toNat + cur]'(by omega) = tup[cur]'(by omega)
    · have hne : (ht_keys[baseI.toInt.toNat + cur]'(by omega) != tup[cur]'(by omega)) = false := by
        rw [heq]; simp
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hcast : ((cur : Int) + 1) = ((cur + 1 : Nat) : Int) := by omega
      rw [hcast]
      rcases ih (cur + 1) (by omega) (by omega) with ⟨out, hout, hspec⟩
      refine ⟨out, hout, ?_⟩
      rcases hspec with ⟨hd, hall⟩ | ⟨hr, hnot⟩
      · left
        refine ⟨hd, fun i hlo hhi h1 h2 => ?_⟩
        by_cases hic : i = cur
        · subst hic
          exact heq
        · exact hall i (by omega) (by omega) h1 h2
      · right
        refine ⟨hr, fun hAll => hnot (fun i hlo hhi h1 h2 => hAll i (by omega) (by omega) h1 h2)⟩
    · have hne : (ht_keys[baseI.toInt.toNat + cur]'(by omega) != tup[cur]'(by omega)) = true := by
        rw [bne_iff_ne]; exact heq
      simp only [hne, ↓reduceIte]
      refine ⟨.ret false, rfl, Or.inr ⟨rfl, fun hAll =>
        heq (hAll cur (Nat.le_refl _) (by omega) (by omega) (by omega))⟩⟩

private theorem sliceLen_ok_trie {α : Type} (a : Array α) (hmax : (a.size : Int) ≤ i64MaxInt) :
    sliceLen a = .ok (Int64.ofInt (a.size : Int)) := by
  unfold sliceLen
  have hgt : ¬ ((a.size : Int) > i64MaxInt) := by omega
  simp only [hgt, ↓reduceIte]

private theorem i64Div_pos_ok (a b : I64) (_ha : 0 ≤ a.toInt) (hb : 0 < b.toInt) :
    i64Div a b = .ok (Int64.ofInt (a.toInt.tdiv b.toInt)) := by
  unfold i64Div
  have hb0 : (b == (0 : I64)) = false := by
    apply beq_false_of_ne
    intro h; subst h; exact absurd hb (by decide)
  have hbm1 : (b.toInt == -1) = false := by
    apply beq_false_of_ne; omega
  simp only [hb0, hbm1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem i64_sub_nat_toInt (a b : I64) (ha0 : 0 ≤ a.toInt) (hb0 : 0 ≤ b.toInt)
    (hle : b.toInt ≤ a.toInt) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]
  have ha_hi := (i64_toInt_bounds a).2
  unfold i64MaxInt at ha_hi
  rw [Int.bmod_eq_of_le (by omega) (by omega)]

/-- Universal UB-freedom and exact specification of patched `#no_bounds_check` `yk_key_eq_n`:
    for EVERY `ht_keys`, `slot : U64`, `nk : I64`, `tup`, `yk_key_eq_n` NEVER hits OOB or
    signed overflow; returns `false` on invalid `nk ≤ 0`, negative `int(slot)`, or OOB bounds,
    and matches `ykKeyEqProp` exactly whenever in-bounds. -/
theorem yk_key_eq_n_safe_and_exact (ht_keys : OdinSlice I64) (slot : U64) (nk : I64)
    (tup : OdinSlice I64)
    (hht_max : (ht_keys.size : Int) ≤ i64MaxInt)
    (htup_max : (tup.size : Int) ≤ i64MaxInt) :
    ∃ res : OdinBool,
      yk_key_eq_n ht_keys slot nk tup = .ok res ∧
      (res = true ↔
        0 < nk.toInt ∧
        0 ≤ (u64ToI64 slot).toInt ∧
        (u64ToI64 slot).toInt.toNat * nk.toInt.toNat + nk.toInt.toNat ≤ ht_keys.size ∧
        nk.toInt.toNat ≤ tup.size ∧
        ykKeyEqProp ht_keys ((u64ToI64 slot).toInt.toNat * nk.toInt.toNat) nk.toInt.toNat tup) := by
  unfold yk_key_eq_n
  have h0i : (0 : I64).toInt = 0 := rfl
  by_cases hnk_le : nk ≤ (0 : I64)
  · have hnk_le_int : nk.toInt ≤ 0 := by
      have := Int64.le_iff_toInt_le.mp hnk_le; omega
    simp only [hnk_le, ↓reduceIte, bind, pure]
    exact ⟨false, rfl, ⟨fun h => Bool.noConfusion h, fun h => by omega⟩⟩
  · have hnk_pos : 0 < nk.toInt := by
      have : ¬ (nk.toInt ≤ 0) := fun h => hnk_le (Int64.le_iff_toInt_le.mpr h)
      omega
    simp only [hnk_le, ↓reduceIte, sliceLen_ok_trie tup htup_max, sliceLen_ok_trie ht_keys hht_max,
      bind, pure]
    have htup_len_i : (Int64.ofInt (tup.size : Int)).toInt = (tup.size : Int) :=
      i64_toInt_ofInt_eq (by unfold i64MinInt; omega) htup_max
    have hht_len_i : (Int64.ofInt (ht_keys.size : Int)).toInt = (ht_keys.size : Int) :=
      i64_toInt_ofInt_eq (by unfold i64MinInt; omega) hht_max
    by_cases hgt_tup : nk > Int64.ofInt (tup.size : Int)
    · have hgt_tup_int : (tup.size : Int) < nk.toInt := by
        have := Int64.lt_iff_toInt_lt.mp hgt_tup; omega
      simp only [hgt_tup, ↓reduceIte]
      exact ⟨false, rfl, ⟨fun h => Bool.noConfusion h, fun h => by omega⟩⟩
    · have hle_tup : nk.toInt ≤ (tup.size : Int) := by
        have : ¬ ((tup.size : Int) < nk.toInt) := fun h =>
          hgt_tup (Int64.lt_iff_toInt_lt.mpr (by rw [htup_len_i]; exact h))
        omega
      simp only [hgt_tup, ↓reduceIte]
      by_cases hlt_ht : Int64.ofInt (ht_keys.size : Int) < nk
      · have hlt_ht_int : (ht_keys.size : Int) < nk.toInt := by
          have := Int64.lt_iff_toInt_lt.mp hlt_ht; omega
        simp only [hlt_ht, ↓reduceIte]
        exact ⟨false, rfl, ⟨fun h => Bool.noConfusion h, fun h => by omega⟩⟩
      · have hge_ht : nk.toInt ≤ (ht_keys.size : Int) := by
          have : ¬ ((ht_keys.size : Int) < nk.toInt) := fun h =>
            hlt_ht (Int64.lt_iff_toInt_lt.mpr (by rw [hht_len_i]; exact h))
          omega
        simp only [hlt_ht, ↓reduceIte, decide_false, Bool.false_eq_true]
        generalize u64ToI64 slot = sI
        by_cases hs_neg : sI < (0 : I64)
        · have hs_neg_int : sI.toInt < 0 := by
            have := Int64.lt_iff_toInt_lt.mp hs_neg; omega
          simp only [hs_neg, ↓reduceIte]
          exact ⟨false, rfl, ⟨fun h => Bool.noConfusion h, fun h => by omega⟩⟩
        · have hs_nn : 0 ≤ sI.toInt := by
            have : ¬ (sI.toInt < 0) := fun h => hs_neg (Int64.lt_iff_toInt_lt.mpr h)
            omega
          simp only [hs_neg, ↓reduceIte]
          have hsub_toInt : (Int64.ofInt (ht_keys.size : Int) - nk).toInt = (ht_keys.size : Int) - nk.toInt := by
            rw [i64_sub_nat_toInt _ _ (by rw [hht_len_i]; omega) (by omega) (by rw [hht_len_i]; omega), hht_len_i]
          have hdiv := i64Div_pos_ok (Int64.ofInt (ht_keys.size : Int) - nk) nk
            (by rw [hsub_toInt]; omega) hnk_pos
          rw [hdiv]
          simp only [bind, pure]
          have hq_nat : ((Int64.ofInt (ht_keys.size : Int) - nk).toInt.tdiv nk.toInt) =
              (((ht_keys.size - nk.toInt.toNat) / nk.toInt.toNat : Nat) : Int) := by
            rw [hsub_toInt]
            have h1 : (ht_keys.size : Int) - nk.toInt = ((ht_keys.size - nk.toInt.toNat : Nat) : Int) := by omega
            have h2 : nk.toInt = (nk.toInt.toNat : Int) := by omega
            rw [h1, h2, Int.tdiv_eq_ediv_of_nonneg (Int.natCast_nonneg _)]
            exact (Int.natCast_ediv _ _).symm
          have hq_le : ((ht_keys.size - nk.toInt.toNat) / nk.toInt.toNat : Nat) ≤ ht_keys.size :=
            Nat.le_trans (Nat.div_le_self _ _) (Nat.sub_le _ _)
          have hq_toInt : (Int64.ofInt ((Int64.ofInt (ht_keys.size : Int) - nk).toInt.tdiv nk.toInt)).toInt =
              (((ht_keys.size - nk.toInt.toNat) / nk.toInt.toNat : Nat) : Int) := by
            rw [hq_nat]
            exact i64_toInt_ofInt_eq
              (by unfold i64MinInt; exact Int.le_trans (by decide) (Int.natCast_nonneg _))
              (by have : (((ht_keys.size - nk.toInt.toNat) / nk.toInt.toNat : Nat) : Int) ≤ (ht_keys.size : Int) := Int.ofNat_le.mpr hq_le; omega)
          by_cases hs_gt : sI > Int64.ofInt ((Int64.ofInt (ht_keys.size : Int) - nk).toInt.tdiv nk.toInt)
          · have hs_gt_nat : (ht_keys.size - nk.toInt.toNat) / nk.toInt.toNat < sI.toInt.toNat := by
              have hlt := Int64.lt_iff_toInt_lt.mp hs_gt
              rw [hq_toInt] at hlt
              omega
            simp only [hs_gt, ↓reduceIte]
            refine ⟨false, rfl, ⟨fun h => Bool.noConfusion h, fun h => ?_⟩⟩
            have hmul_le : sI.toInt.toNat * nk.toInt.toNat ≤ ht_keys.size - nk.toInt.toNat := by omega
            have hdiv_le : sI.toInt.toNat ≤ (ht_keys.size - nk.toInt.toNat) / nk.toInt.toNat :=
              (Nat.le_div_iff_mul_le (by omega)).mpr hmul_le
            omega
          · have hs_le_nat : sI.toInt.toNat ≤ (ht_keys.size - nk.toInt.toNat) / nk.toInt.toNat := by
              have : ¬ ((((ht_keys.size - nk.toInt.toNat) / nk.toInt.toNat : Nat) : Int) < sI.toInt) := fun h =>
                hs_gt (Int64.lt_iff_toInt_lt.mpr (by rw [hq_toInt]; exact h))
              omega
            have hmul_le : sI.toInt.toNat * nk.toInt.toNat ≤ ht_keys.size - nk.toInt.toNat :=
              (Nat.le_div_iff_mul_le (by omega)).mp hs_le_nat
            have hht_bound : sI.toInt.toNat * nk.toInt.toNat + nk.toInt.toNat ≤ ht_keys.size :=
              Nat.add_le_of_le_sub (by omega) hmul_le
            have hbase_toInt : (sI * nk).toInt = ((sI.toInt.toNat * nk.toInt.toNat : Nat) : Int) := by
              rw [Int64.toInt_mul]
              have hs_eq : sI.toInt = (sI.toInt.toNat : Int) := by omega
              have hnk_eq : nk.toInt = (nk.toInt.toNat : Int) := by omega
              rw [hs_eq, hnk_eq]
              have hmul_cast : (sI.toInt.toNat : Int) * (nk.toInt.toNat : Int) = ((sI.toInt.toNat * nk.toInt.toNat : Nat) : Int) := rfl
              rw [hmul_cast]
              have hprod_le : ((sI.toInt.toNat * nk.toInt.toNat : Nat) : Int) ≤ i64MaxInt := by omega
              unfold i64MaxInt at hprod_le
              rw [Int.bmod_eq_of_le (by omega) (by omega)]
              simp only [Int.toNat_natCast]
            have hbase_toNat : (sI * nk).toInt.toNat = sI.toInt.toNat * nk.toInt.toNat := by
              rw [hbase_toInt]; omega
            simp only [hs_gt, decide_false, Bool.false_eq_true, ↓reduceIte, bind, pure]
            unfold rangeLoop
            have hpos : (0 : I64).toInt < nk.toInt := by omega
            simp only [hpos, ↓reduceIte]
            have hrem : (nk.toInt - (0 : I64).toInt).toNat = nk.toInt.toNat := by simp
            have hzero : (0 : I64).toInt = ((0 : Nat) : Int) := rfl
            rcases yk_key_eq_n_loop ht_keys (sI * nk) sI tup 0 nk.toInt.toNat
              (by rw [hbase_toInt]; omega) hht_max htup_max
              (by rw [hbase_toNat]; omega) (by omega) with ⟨out, hout, hspec⟩
            simp only [bind, pure] at hout
            rw [hrem, hzero, hout]
            simp only [bind, pure]
            rcases hspec with ⟨rfl, hall⟩ | ⟨rfl, hnot⟩
            · refine ⟨true, rfl, ⟨fun _ => ⟨hnk_pos, hs_nn, hht_bound, by omega, ?_⟩, fun _ => rfl⟩⟩
              intro i hi h1 h2
              have htmp := hall i (Nat.zero_le _) (by omega) (by rw [hbase_toNat]; exact h1) h2
              simp only [hbase_toNat] at htmp
              exact htmp
            · refine ⟨false, rfl, ⟨fun h => Bool.noConfusion h, fun hprop => False.elim (hnot ?_)⟩⟩
              intro i _ hi h1 h2
              have htmp := hprop.2.2.2.2 i (by omega) (by rw [← hbase_toNat]; exact h1) h2
              simp only [← hbase_toNat] at htmp
              exact htmp

/-- Machine-checked Stage 23 fix theorem for `#no_bounds_check` `yk_key_eq_n`:
    the former negative-slot OOB witness (`slot = 0xffffffffffffffff`), as well as every
    negative `int(slot)` or non-positive `nk`, now returns `.ok false` cleanly with zero UB. -/
theorem yk_key_eq_n_negative_slot_fixed :
    yk_key_eq_n #[10, 20] (0xffffffffffffffff : U64) 1 #[10] = .ok false ∧
    (∀ (ht_keys tup : OdinSlice I64) (slot : U64) (nk : I64),
      (ht_keys.size : Int) ≤ i64MaxInt →
      (tup.size : Int) ≤ i64MaxInt →
      ((u64ToI64 slot).toInt < 0 ∨ nk.toInt ≤ 0) →
      yk_key_eq_n ht_keys slot nk tup = .ok false) := by
  refine ⟨by decide, ?_⟩
  intro ht_keys tup slot nk hht htup hbad
  rcases yk_key_eq_n_safe_and_exact ht_keys slot nk tup hht htup with ⟨res, hok, hiff⟩
  cases res with
  | false => exact hok
  | true =>
    have h := hiff.mp rfl
    rcases hbad with hs | hnk <;> omega

/-! ### Part 6: `pow2_cap` power-of-two exactness, bounds, monotonicity, and 3 real bugs -/

private theorem i64_shl_one_safe {c : I64} (hc0 : 0 ≤ c.toInt) (hc_lt : c.toInt < 2 ^ 62) :
    i64Shl c (1 : I64) = .ok (Int64.ofInt (2 * c.toInt)) := by
  unfold i64Shl
  have h1 : (1 : I64).toInt = 1 := rfl
  simp only [h1]
  have hcond : (decide ((1 : Int) < 0) || decide ((1 : Int) ≥ 64)) = false := by decide
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  congr 1
  apply i64_eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hnat : (c <<< (1 : I64)).toBitVec.toNat = (2 * c.toInt).toNat := by
    change (c.toBitVec <<< (1 : Nat)).toNat = (2 * c.toInt).toNat
    rw [BitVec.toNat_shiftLeft]
    have hcn : c.toBitVec.toNat = c.toInt.toNat := by
      have hcond2 : 2 * c.toBitVec.toNat < 2 ^ 64 := by
        have hlt := c.toBitVec.toInt_eq_toNat_cond
        change c.toBitVec.toInt ≥ 0 at hc0
        change c.toBitVec.toInt < 2 ^ 62 at hc_lt
        omega
      have hti : c.toBitVec.toInt = (c.toBitVec.toNat : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]
        simp [hcond2]
      change c.toBitVec.toNat = c.toBitVec.toInt.toNat
      omega
    rw [hcn]
    have hlt2 : c.toInt.toNat * 2 < 2 ^ 64 := by omega
    rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt hlt2]
    omega
  have h1of : Int64.ofInt 1 = (1 : I64) := rfl
  rw [h1of, hnat]
  change (2 * c.toInt).toNat = (BitVec.ofInt 64 (2 * c.toInt)).toNat
  rw [BitVec.toNat_ofInt]
  have hpow64 : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by norm_cast
  have hlt2 : 2 * c.toInt < ((2 ^ 64 : Nat) : Int) := by omega
  have hnn2 : 0 ≤ 2 * c.toInt := by omega
  rw [Int.emod_eq_of_lt hnn2 hlt2]

private theorem pow2_cap_loop_safe (fuel : Nat) (k : Nat) (target : I64)
    (hk_lo : 3 ≤ k) (hk_hi : k ≤ 62)
    (ht_hi : target.toInt ≤ (2 ^ 62 : Int))
    (hfuel : 62 - k + 1 ≤ fuel) :
    whileLoop (ρ := I64) fuel
      (fun (__cst_4 : I64) => do
        let cap : I64 := __cst_4
        pure (cap < target))
      (fun (__bst_5 : I64) => do
        let mut cap : I64 := __bst_5
        let __asgn_6 : I64 := (1 : I64)
        let __upd_7 : I64 := (← i64Shl cap __asgn_6)
        cap := __upd_7
        return LoopStep.cont cap)
      (Int64.ofInt ((2 ^ k : Nat) : Int)) =
    .ok (.done (Int64.ofInt (pow2CapNatAux (62 - k) (2 ^ k) target.toInt.toNat))) := by
  induction hk_rem : (62 - k) generalizing fuel k with
  | zero =>
    have hk62 : k = 62 := by omega
    subst hk62
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold whileLoop
      have hc_toInt : (Int64.ofInt ((2 ^ 62 : Nat) : Int)).toInt = (2 ^ 62 : Int) :=
        i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
      have hlt : ¬ ((Int64.ofInt ((2 ^ 62 : Nat) : Int)) < target) := by
        intro h
        have : (Int64.ofInt ((2 ^ 62 : Nat) : Int)).toInt < target.toInt := Int64.lt_iff_toInt_lt.mp h
        omega
      simp only [hlt, decide_false, Bool.not_false, ↓reduceIte, pow2CapNatAux, bind, pure]
  | succ rem ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold whileLoop pow2CapNatAux
      have hpow_nn : (0 : Int) ≤ ((2 ^ k : Nat) : Int) := Int.natCast_nonneg _
      have hpow_le : ((2 ^ k : Nat) : Int) ≤ 2 ^ 61 := by
        have hk_le : k ≤ 61 := by omega
        have : 2 ^ k ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) hk_le
        omega
      have hc_toInt : (Int64.ofInt ((2 ^ k : Nat) : Int)).toInt = ((2 ^ k : Nat) : Int) :=
        i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
      by_cases hlt : (Int64.ofInt ((2 ^ k : Nat) : Int)) < target
      · have hlt_int : ((2 ^ k : Nat) : Int) < target.toInt := by
          rw [← hc_toInt]; exact Int64.lt_iff_toInt_lt.mp hlt
        have hlt_nat : 2 ^ k < target.toInt.toNat := by omega
        have hshl : i64Shl (Int64.ofInt ((2 ^ k : Nat) : Int)) (1 : I64) =
            .ok (Int64.ofInt ((2 ^ (k + 1) : Nat) : Int)) := by
          rw [i64_shl_one_safe (by rw [hc_toInt]; omega) (by rw [hc_toInt]; omega)]
          rw [hc_toInt]
          congr 2
          rw [Nat.pow_succ]
          omega
        simp only [hlt, hlt_nat, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          hshl, bind, pure]
        have hrec := ih fuel' (k + 1) (by omega) (by omega) (by omega) (by omega)
        have hmul : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [Nat.pow_succ]
        rw [hmul]
        exact hrec
      · have hge_int : target.toInt ≤ ((2 ^ k : Nat) : Int) := by
          have : ¬ ((Int64.ofInt ((2 ^ k : Nat) : Int)).toInt < target.toInt) := fun h =>
            hlt (Int64.lt_iff_toInt_lt.mpr h)
          omega
        have hge_nat : ¬ (2 ^ k < target.toInt.toNat) := by omega
        simp only [hlt, hge_nat, decide_false, Bool.not_false, ↓reduceIte, bind, pure]

private theorem pow2CapNatAux_le_self (r c t : Nat) : c ≤ pow2CapNatAux r c t := by
  induction r generalizing c with
  | zero => simp [pow2CapNatAux]
  | succ r' ih =>
    unfold pow2CapNatAux
    split
    · have := ih (c * 2); omega
    · exact Nat.le_refl _

private theorem pow2CapNatAux_step_eq (r k t : Nat) (ht : t ≤ 2 ^ (k + r)) :
    pow2CapNatAux (r + 1) (2 ^ k) t = pow2CapNatAux r (2 ^ k) t := by
  induction r generalizing k with
  | zero =>
    simp only [pow2CapNatAux, Nat.add_zero] at ht ⊢
    have hnot : ¬ (2 ^ k < t) := by omega
    simp [hnot]
  | succ r' ih =>
    unfold pow2CapNatAux
    by_cases hlt : 2 ^ k < t
    · simp only [hlt, ↓reduceIte]
      have hmul : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [Nat.pow_succ]
      rw [hmul]
      have hsum : k + 1 + r' = k + (r' + 1) := by omega
      exact ih (k + 1) (by rw [hsum]; exact ht)
    · simp [hlt]

private theorem pow2CapNatAux_props (rem k target : Nat) (hk : 3 ≤ k) (ht : target ≤ 2 ^ (k + rem)) :
    let m := pow2CapNatAux rem (2 ^ k) target
    IsPow2AtLeast8 m ∧
    2 ^ k ≤ m ∧
    m ≤ 2 ^ (k + rem) ∧
    target ≤ m ∧
    (2 ^ k < m → m / 2 < target) := by
  induction rem generalizing k with
  | zero =>
    simp only [pow2CapNatAux, Nat.add_zero]
    refine ⟨⟨k, hk, rfl⟩, Nat.le_refl _, Nat.le_refl _, ht, fun h => by omega⟩
  | succ r ih =>
    unfold pow2CapNatAux
    by_cases hlt : 2 ^ k < target
    · simp only [hlt, ↓reduceIte]
      have hmul : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [Nat.pow_succ]
      rw [hmul]
      have hsum : k + 1 + r = k + (r + 1) := by omega
      have hrec := ih (k + 1) (by omega) (by rw [hsum]; exact ht)
      rcases hrec with ⟨hpow, hlo, hhi, hge, hmin⟩
      refine ⟨hpow, ?_, by rw [← hsum]; exact hhi, hge, ?_⟩
      · have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · intro _
        by_cases heq : pow2CapNatAux r (2 ^ (k + 1)) target = 2 ^ (k + 1)
        · rw [heq, Nat.pow_succ]
          omega
        · exact hmin (by omega)
    · simp only [hlt, ↓reduceIte]
      have hle : 2 ^ k ≤ 2 ^ (k + (r + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
      refine ⟨⟨k, hk, rfl⟩, Nat.le_refl _, hle, by omega, fun h => by omega⟩

private theorem pow2CapNatAux_mono (rem k t1 t2 : Nat) (h12 : t1 ≤ t2) :
    pow2CapNatAux rem (2 ^ k) t1 ≤ pow2CapNatAux rem (2 ^ k) t2 := by
  induction rem generalizing k with
  | zero => simp [pow2CapNatAux]
  | succ r ih =>
    unfold pow2CapNatAux
    by_cases h1 : 2 ^ k < t1
    · have h2 : 2 ^ k < t2 := by omega
      simp only [h1, h2, ↓reduceIte]
      have hmul : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [Nat.pow_succ]
      rw [hmul]
      exact ih (k + 1)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : 2 ^ k < t2
      · simp only [h2, ↓reduceIte]
        have hmul : 2 ^ k * 2 = 2 ^ (k + 1) := by rw [Nat.pow_succ]
        rw [hmul]
        have := pow2CapNatAux_le_self r (2 ^ (k + 1)) t2
        have : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      · simp [h2]

private theorem i64_shr_maxcap_1 :
    i64Shr (4611686018427387904 : I64) (1 : I64) = .ok (Int64.ofInt (2 ^ 61 : Int)) := by
  decide

private theorem i64_maxcap_eq :
    (4611686018427387904 : I64) = Int64.ofInt (2 ^ 62 : Int) := by
  decide

/-- Universal exactness of patched `pow2_cap` across the ENTIRE signed `I64` domain (no overflow precondition). -/
theorem pow2_cap_exact_all (fuel : Nat) (n : I64) (hfuel : fuel ≥ 60) :
    pow2_cap fuel n = .ok (Int64.ofInt (pow2CapSpec n.toInt)) := by
  unfold pow2_cap
  have h4i : (4 : I64).toInt = 4 := rfl
  by_cases hle4 : n ≤ (4 : I64)
  · have hle4_int : n.toInt ≤ 4 := by have := Int64.le_iff_toInt_le.mp hle4; omega
    simp only [hle4, ↓reduceIte, pow2CapSpec, hle4_int]
    rfl
  · have hgt4 : 4 < n.toInt := by
      have : ¬ (n.toInt ≤ 4) := fun h => hle4 (Int64.le_iff_toInt_le.mpr h)
      omega
    have hnot_le4 : ¬ (n.toInt ≤ 4) := by omega
    simp only [hle4, ↓reduceIte, i64_shr_maxcap_1, bind, pure]
    have h61i : (Int64.ofInt (2 ^ 61 : Int)).toInt = (2 ^ 61 : Int) :=
      i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
    by_cases hge61 : n ≥ Int64.ofInt (2 ^ 61 : Int)
    · have hge61_int : (2 ^ 61 : Int) ≤ n.toInt := by
        have := Int64.le_iff_toInt_le.mp hge61; rw [h61i] at this; exact this
      simp only [hge61, ↓reduceIte, i64_maxcap_eq, pow2CapSpec, hnot_le4, hge61_int]
      rfl
    · have hlt61 : n.toInt < (2 ^ 61 : Int) := by
        have : ¬ ((2 ^ 61 : Int) ≤ n.toInt) := fun h =>
          hge61 (Int64.le_iff_toInt_le.mpr (by rw [h61i]; exact h))
        omega
      have hnot_ge61 : ¬ ((2 ^ 61 : Int) ≤ n.toInt) := by omega
      simp only [hge61, ↓reduceIte]
      have h2n_toInt : (n * (2 : I64)).toInt = 2 * n.toInt := by
        rw [Int64.toInt_mul]
        have h2 : (2 : I64).toInt = 2 := rfl
        rw [h2, Int.bmod_eq_of_le] <;> omega
      have hloop := pow2_cap_loop_safe fuel 3 (n * (2 : I64)) (by omega) (by omega)
        (by rw [h2n_toInt]; omega) (by omega)
      simp only [bind, pure] at hloop
      change (do
        let __do_lift ← whileLoop (ρ := I64) fuel _ _ (Int64.ofInt ((2 ^ 3 : Nat) : Int))
        match __do_lift with
        | .ret v => pure v
        | .done v => pure v) = _
      rw [hloop]
      simp only [bind, pure]
      congr 2
      unfold pow2CapSpec
      simp only [hnot_le4, hnot_ge61, ↓reduceIte]
      have htn : (n * (2 : I64)).toInt.toNat = 2 * n.toInt.toNat := by
        rw [h2n_toInt]; omega
      rw [htn]
      have h60 : pow2CapNatAux 60 8 (2 * n.toInt.toNat) =
          pow2CapNatAux 59 8 (2 * n.toInt.toNat) :=
        pow2CapNatAux_step_eq 59 3 (2 * n.toInt.toNat) (by omega)
      rw [h60]

private theorem pow2CapSpec_le_pow62 (n : I64) :
    pow2CapSpec n.toInt ≤ 2 ^ 62 := by
  unfold pow2CapSpec
  split
  · omega
  · split
    · exact Nat.le_refl _
    · rw [pow2CapNatAux_step_eq 59 3 (2 * n.toInt.toNat) (by omega)]
      exact (pow2CapNatAux_props 59 3 (2 * n.toInt.toNat) (Nat.le_refl 3) (by omega)).2.2.1

/-- Universal structural invariants of patched `pow2_cap` for ALL `n : I64`:
    always terminates cleanly with an exact power of two `cap ∈ [8, 2^62]`, satisfies
    `2 * n ≤ cap` whenever `n ≤ 2^61` (and saturates to `2^62` for `n ≥ 2^61`), and is minimal. -/
theorem pow2_cap_properties_all (fuel : Nat) (n : I64) (hfuel : fuel ≥ 60) :
    ∃ cap : I64,
      pow2_cap fuel n = .ok cap ∧
      IsPow2AtLeast8 cap.toInt.toNat ∧
      8 ≤ cap.toInt ∧
      cap.toInt ≤ 2 ^ 62 ∧
      (n.toInt ≤ 2 ^ 61 → 2 * n.toInt ≤ cap.toInt) ∧
      (2 ^ 61 ≤ n.toInt → cap.toInt = 2 ^ 62) ∧
      (8 < cap.toInt → n.toInt ≤ 2 ^ 61 → cap.toInt / 2 < 2 * n.toInt) := by
  refine ⟨Int64.ofInt (pow2CapSpec n.toInt), pow2_cap_exact_all fuel n hfuel, ?_⟩
  unfold pow2CapSpec
  by_cases hle4 : n.toInt ≤ 4
  · simp only [hle4, ↓reduceIte]
    have h8 : (Int64.ofInt (8 : Nat)).toInt = 8 := rfl
    rw [h8]
    refine ⟨⟨3, Nat.le_refl 3, rfl⟩, by omega, by omega, fun _ => by omega,
      fun h => by omega, fun h => by omega⟩
  · simp only [hle4, ↓reduceIte]
    by_cases hge61 : (2 ^ 61 : Int) ≤ n.toInt
    · simp only [hge61, ↓reduceIte]
      have h62 : (Int64.ofInt ((2 ^ 62 : Nat) : Int)).toInt = (2 ^ 62 : Int) :=
        i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
      rw [h62]
      refine ⟨⟨62, by omega, by simp⟩, by omega, by omega, fun h => by omega,
        fun _ => rfl, fun _ h => by omega⟩
    · simp only [hge61, ↓reduceIte]
      rw [pow2CapNatAux_step_eq 59 3 (2 * n.toInt.toNat) (by omega)]
      have hprops := pow2CapNatAux_props 59 3 (2 * n.toInt.toNat) (Nat.le_refl 3) (by omega)
      rcases hprops with ⟨hpow, hge8, hle62, hge2n, hmin⟩
      change IsPow2AtLeast8 (pow2CapNatAux 59 8 (2 * n.toInt.toNat)) at hpow
      change 8 ≤ pow2CapNatAux 59 8 (2 * n.toInt.toNat) at hge8
      change pow2CapNatAux 59 8 (2 * n.toInt.toNat) ≤ 2 ^ 62 at hle62
      change 2 * n.toInt.toNat ≤ pow2CapNatAux 59 8 (2 * n.toInt.toNat) at hge2n
      change 8 < pow2CapNatAux 59 8 (2 * n.toInt.toNat) →
        pow2CapNatAux 59 8 (2 * n.toInt.toNat) / 2 < 2 * n.toInt.toNat at hmin
      have hm_toInt : (Int64.ofInt (pow2CapNatAux 59 8 (2 * n.toInt.toNat) : Nat)).toInt =
          (pow2CapNatAux 59 8 (2 * n.toInt.toNat) : Int) :=
        i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
      rw [hm_toInt]
      refine ⟨by simpa using hpow, by omega, by omega, fun _ => by omega,
        fun h => False.elim h, fun h8 _ => ?_⟩
      have hmin' := hmin (by omega)
      have hdiv_eq : (pow2CapNatAux 59 8 (2 * n.toInt.toNat) : Int) / 2 =
          ((pow2CapNatAux 59 8 (2 * n.toInt.toNat) / 2 : Nat) : Int) := by omega
      rw [hdiv_eq]
      omega

/-- Universal small-input fast path: for EVERY `n ≤ 4` (including `min(i64)` and `-2^62 - 1`),
    `pow2_cap` returns `.ok 8` immediately for ANY `fuel : Nat` (no multiplication wraparound!). -/
theorem pow2_cap_small_returns_eight (fuel : Nat) (n : I64) (hhi : n.toInt ≤ 4) :
    pow2_cap fuel n = .ok 8 := by
  unfold pow2_cap
  have hle : n ≤ (4 : I64) := Int64.le_iff_toInt_le.mpr hhi
  simp only [hle, ↓reduceIte]
  rfl

/-- Global monotonicity of patched `pow2_cap` across ALL pairs `n1 ≤ n2 : I64`. -/
theorem pow2_cap_monotone_all (fuel : Nat) (n1 n2 : I64)
    (h12 : n1.toInt ≤ n2.toInt) (hfuel : fuel ≥ 60) :
    ∃ c1 c2 : I64,
      pow2_cap fuel n1 = .ok c1 ∧
      pow2_cap fuel n2 = .ok c2 ∧
      c1.toInt ≤ c2.toInt := by
  refine ⟨Int64.ofInt (pow2CapSpec n1.toInt), Int64.ofInt (pow2CapSpec n2.toInt),
    pow2_cap_exact_all fuel n1 hfuel, pow2_cap_exact_all fuel n2 hfuel, ?_⟩
  have h1_le := pow2CapSpec_le_pow62 n1
  have h2_le := pow2CapSpec_le_pow62 n2
  have h1_eq : (Int64.ofInt (pow2CapSpec n1.toInt)).toInt = (pow2CapSpec n1.toInt : Int) :=
    i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have h2_eq : (Int64.ofInt (pow2CapSpec n2.toInt)).toInt = (pow2CapSpec n2.toInt : Int) :=
    i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  rw [h1_eq, h2_eq]
  have hle_spec : pow2CapSpec n1.toInt ≤ pow2CapSpec n2.toInt := by
    unfold pow2CapSpec
    by_cases h1 : n1.toInt ≤ 4
    · simp only [h1, ↓reduceIte]
      by_cases h2 : n2.toInt ≤ 4
      · simp [h2]
      · simp only [h2, ↓reduceIte]
        by_cases h2hi : (2 ^ 61 : Int) ≤ n2.toInt
        · simp only [h2hi, ↓reduceIte]; omega
        · simp only [h2hi, ↓reduceIte]
          exact pow2CapNatAux_le_self 60 8 (2 * n2.toInt.toNat)
    · have h2 : ¬ (n2.toInt ≤ 4) := by omega
      simp only [h1, h2, ↓reduceIte]
      by_cases h1hi : (2 ^ 61 : Int) ≤ n1.toInt
      · have h2hi : (2 ^ 61 : Int) ≤ n2.toInt := by omega
        simp only [h1hi, h2hi, ↓reduceIte]
        exact Nat.le_refl _
      · simp only [h1hi, ↓reduceIte]
        by_cases h2hi : (2 ^ 61 : Int) ≤ n2.toInt
        · simp only [h2hi, ↓reduceIte]
          rw [pow2CapNatAux_step_eq 59 3 (2 * n1.toInt.toNat) (by omega)]
          exact (pow2CapNatAux_props 59 3 (2 * n1.toInt.toNat) (Nat.le_refl 3) (by omega)).2.2.1
        · simp only [h2hi, ↓reduceIte]
          exact pow2CapNatAux_mono 60 3 (2 * n1.toInt.toNat) (2 * n2.toInt.toNat) (by omega)
  omega

/-! ### Part 7: Machine-checked Stage 23 fix theorems eliminating all 3 `pow2_cap` bugs -/

/-- All 3 Stage 22 `pow2_cap` bugs are eliminated:
    1. Every `n ≥ 2^61` (previously infinite-looping on `(2^61, 2^62)` and undersizing to `8` on `[2^62, i64Max]`)
       now terminates immediately for ANY `fuel : Nat` returning `2^62`.
    2. `n = -2^62 - 1` (previously infinite-looping via negative `n * 2` wraparound) now
       returns `8` immediately for ANY `fuel : Nat`. -/
theorem pow2_cap_overflow_and_negative_fixed (fuel : Nat) :
    (∀ n : I64, (2 ^ 61 : Int) ≤ n.toInt → pow2_cap fuel n = .ok (Int64.ofInt (2 ^ 62 : Int))) ∧
    pow2_cap fuel (Int64.ofInt (-(2 ^ 62 : Int) - 1)) = .ok 8 := by
  refine ⟨?_, pow2_cap_small_returns_eight fuel _ (by decide)⟩
  intro n hge
  unfold pow2_cap
  have hnot4 : ¬ (n ≤ (4 : I64)) := by
    intro h
    have := Int64.le_iff_toInt_le.mp h
    have h4i : (4 : I64).toInt = 4 := rfl
    omega
  have h61i : (Int64.ofInt (2 ^ 61 : Int)).toInt = (2 ^ 61 : Int) :=
    i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
  have hge61 : n ≥ Int64.ofInt (2 ^ 61 : Int) :=
    Int64.le_iff_toInt_le.mpr (by rw [h61i]; exact hge)
  simp only [hnot4, ↓reduceIte, i64_shr_maxcap_1, bind, pure, hge61]
  exact congrArg Result.ok i64_maxcap_eq

end TinyQueryVerified.Stage22TrieHashProof
