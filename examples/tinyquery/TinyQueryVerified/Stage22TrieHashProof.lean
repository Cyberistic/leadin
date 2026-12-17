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

/-! ### Part 5: `yk_key_eq_n` (`#no_bounds_check` safety + exactness + OOB witness) -/

private theorem yk_key_eq_n_loop (ht_keys : OdinSlice I64) (baseI : I64) (tup : OdinSlice I64)
    (cur : Nat) (rem : Nat)
    (hbase0 : 0 ≤ baseI.toInt)
    (hht_max : (ht_keys.size : Int) ≤ i64MaxInt)
    (htup_max : (tup.size : Int) ≤ i64MaxInt)
    (hht_bound : baseI.toInt.toNat + cur + rem ≤ ht_keys.size)
    (htup_bound : cur + rem ≤ tup.size) :
    ∃ out : LoopOut I64 OdinBool,
      rangeLoopNat (cur : Int) rem baseI
        (fun (t : I64) (__bst_19 : I64) => do
          let mut base : I64 := __bst_19
          if ((← sliceGet ht_keys (base + t)) != (← sliceGet tup t)) then do
            return LoopStep.ret false
          return LoopStep.cont base) = .ok out ∧
      ((out = .done baseI ∧
        ∀ i : Nat, cur ≤ i → i < cur + rem →
          ∀ (h1 : baseI.toInt.toNat + i < ht_keys.size) (h2 : i < tup.size),
            ht_keys[baseI.toInt.toNat + i]'h1 = tup[i]'h2) ∨
       (out = .ret false ∧
        ¬ ∀ i : Nat, cur ≤ i → i < cur + rem →
          ∀ (h1 : baseI.toInt.toNat + i < ht_keys.size) (h2 : i < tup.size),
            ht_keys[baseI.toInt.toNat + i]'h1 = tup[i]'h2)) := by
  induction rem generalizing cur with
  | zero =>
    refine ⟨.done baseI, rfl, Or.inl ⟨rfl, fun i h1 h2 => by omega⟩⟩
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

theorem yk_key_eq_n_safe_and_exact (ht_keys : OdinSlice I64) (slot : U64) (nk : I64)
    (tup : OdinSlice I64)
    (hnk0 : 0 ≤ nk.toInt)
    (hslot : (slot.toNat : Int) ≤ i64MaxInt)
    (hht_max : (ht_keys.size : Int) ≤ i64MaxInt)
    (htup_max : (tup.size : Int) ≤ i64MaxInt)
    (hht_bound : slot.toNat * nk.toInt.toNat + nk.toInt.toNat ≤ ht_keys.size)
    (htup_bound : nk.toInt.toNat ≤ tup.size) :
    ∃ res : OdinBool,
      yk_key_eq_n ht_keys slot nk tup = .ok res ∧
      (res = true ↔ ykKeyEqProp ht_keys (slot.toNat * nk.toInt.toNat) nk.toInt.toNat tup) := by
  unfold yk_key_eq_n
  have hslot_i64 : (u64ToI64 slot).toInt = (slot.toNat : Int) := by
    have hlt : slot.toNat < 2 ^ 63 := by unfold i64MaxInt at hslot; omega
    change slot.toBitVec.toInt = (slot.toBitVec.toNat : Int)
    rw [BitVec.toInt_eq_toNat_cond]
    have hlt' : 2 * slot.toBitVec.toNat < 2 ^ 64 := by
      change 2 * slot.toNat < 2 ^ 64; omega
    have hge : ¬ (2 ^ 64 ≤ 2 * slot.toBitVec.toNat) := by omega
    simp only [hlt', ↓reduceIte]
  have hprod_nat_int : (slot.toNat : Int) * nk.toInt = ((slot.toNat * nk.toInt.toNat : Nat) : Int) := by
    have hnk_eq : nk.toInt = (nk.toInt.toNat : Int) := by omega
    rw [hnk_eq]
    rfl
  have hprod_bound : (slot.toNat : Int) * nk.toInt ≤ i64MaxInt := by
    rw [hprod_nat_int]; omega
  have hbase_toInt : ((u64ToI64 slot) * nk).toInt = ((slot.toNat * nk.toInt.toNat : Nat) : Int) := by
    rw [Int64.toInt_mul, hslot_i64, hprod_nat_int]
    unfold i64MaxInt at hprod_bound
    rw [Int.bmod_eq_of_le] <;> omega
  have hbase_toNat : ((u64ToI64 slot) * nk).toInt.toNat = slot.toNat * nk.toInt.toNat := by
    rw [hbase_toInt]; omega
  unfold rangeLoop
  by_cases hpos : (0 : I64).toInt < nk.toInt
  · simp only [hpos, ↓reduceIte]
    have hrem : (nk.toInt - (0 : I64).toInt).toNat = nk.toInt.toNat := by simp
    have hzero : (0 : I64).toInt = ((0 : Nat) : Int) := rfl
    rcases yk_key_eq_n_loop ht_keys ((u64ToI64 slot) * nk) tup 0 nk.toInt.toNat
      (by rw [hbase_toInt]; omega) hht_max htup_max
      (by rw [hbase_toNat]; omega) (by omega) with ⟨out, hout, hspec⟩
    change ∃ res, (do
      let __do_lift ← rangeLoopNat ((0 : I64).toInt) (nk.toInt - (0 : I64).toInt).toNat
        ((u64ToI64 slot) * nk) _
      match __do_lift with
      | .ret r => pure r
      | .done _ => pure true) = Result.ok res ∧ _
    rw [hrem, hzero, hout]
    simp only [bind, pure]
    rcases hspec with ⟨rfl, hall⟩ | ⟨rfl, hnot⟩
    · refine ⟨true, rfl, ⟨fun _ => ?_, fun _ => rfl⟩⟩
      intro i hi h1 h2
      have htmp := hall i (Nat.zero_le _) (by omega) (by rw [hbase_toNat]; exact h1) h2
      simp only [hbase_toNat] at htmp
      exact htmp
    · refine ⟨false, rfl, ⟨fun h => Bool.noConfusion h, fun hprop => False.elim (hnot ?_)⟩⟩
      intro i _ hi h1 h2
      have htmp := hprop i (by omega) (by rw [← hbase_toNat]; exact h1) h2
      simp only [← hbase_toNat] at htmp
      exact htmp
  · simp only [hpos, ↓reduceIte]
    have hnkz : nk.toInt.toNat = 0 := by
      have : (0 : I64).toInt = 0 := rfl
      omega
    refine ⟨true, rfl, ⟨fun _ i hi => by omega, fun _ => rfl⟩⟩

/-- Machine-checked OOB bug witness for `#no_bounds_check` `yk_key_eq_n`:
    if `slot` is out of range (or wraps negative via `int(slot)`), `ht_keys[base + t]` hits UB. -/
theorem yk_key_eq_n_oob_negative_slot_bug :
    yk_key_eq_n #[10, 20] (0xffffffffffffffff : U64) 1 #[10] =
      .ub "slice index negative" := by
  decide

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

theorem pow2_cap_exact_safe (fuel : Nat) (n : I64)
    (hsafe : Pow2CapSafe n) (hfuel : fuel ≥ 60) :
    pow2_cap fuel n = .ok (Int64.ofInt (pow2CapSpec n.toInt)) := by
  unfold pow2_cap
  rcases hsafe with ⟨hlo, hhi⟩
  have h2n_toInt : (n * (2 : I64)).toInt = 2 * n.toInt := by
    rw [Int64.toInt_mul]
    have h2 : (2 : I64).toInt = 2 := rfl
    rw [h2, Int.bmod_eq_of_le] <;> omega
  by_cases hle4 : n.toInt ≤ 4
  · cases fuel with
    | zero => omega
    | succ fuel' =>
      unfold whileLoop
      have hlt : ¬ ((8 : I64) < n * (2 : I64)) := by
        intro h
        have h' := Int64.lt_iff_toInt_lt.mp h
        have h8i : (8 : I64).toInt = 8 := rfl
        omega
      simp [hlt, pow2CapSpec, hle4, bind, pure]
  · have hloop := pow2_cap_loop_safe fuel 3 (n * (2 : I64)) (by omega) (by omega)
      (by rw [h2n_toInt]; omega) (by omega)
    change (do
      let __do_lift ← whileLoop (ρ := I64) fuel _ _ (Int64.ofInt ((2 ^ 3 : Nat) : Int))
      match __do_lift with
      | .ret v => pure v
      | .done v => pure v) = _
    rw [hloop]
    simp only [bind, pure]
    congr 2
    unfold pow2CapSpec
    simp only [hle4, ↓reduceIte]
    have htn : (n * (2 : I64)).toInt.toNat = 2 * n.toInt.toNat := by
      rw [h2n_toInt]; omega
    rw [htn]
    have h60 : pow2CapNatAux 60 8 (2 * n.toInt.toNat) =
        pow2CapNatAux 59 8 (2 * n.toInt.toNat) :=
      pow2CapNatAux_step_eq 59 3 (2 * n.toInt.toNat) (by omega)
    rw [h60]

private theorem pow2CapSpec_le_pow62 {n : I64} (hsafe : Pow2CapSafe n) :
    pow2CapSpec n.toInt ≤ 2 ^ 62 := by
  rcases hsafe with ⟨_, hhi⟩
  unfold pow2CapSpec
  split
  · omega
  · rw [pow2CapNatAux_step_eq 59 3 (2 * n.toInt.toNat) (by omega)]
    exact (pow2CapNatAux_props 59 3 (2 * n.toInt.toNat) (Nat.le_refl 3) (by omega)).2.2.1

theorem pow2_cap_properties_safe (fuel : Nat) (n : I64)
    (hsafe : Pow2CapSafe n) (hfuel : fuel ≥ 60) :
    ∃ cap : I64,
      pow2_cap fuel n = .ok cap ∧
      IsPow2AtLeast8 cap.toInt.toNat ∧
      8 ≤ cap.toInt ∧
      cap.toInt ≤ 2 ^ 62 ∧
      2 * n.toInt ≤ cap.toInt ∧
      (8 < cap.toInt → cap.toInt / 2 < 2 * n.toInt) := by
  refine ⟨Int64.ofInt (pow2CapSpec n.toInt), pow2_cap_exact_safe fuel n hsafe hfuel, ?_⟩
  rcases hsafe with ⟨hlo, hhi⟩
  unfold pow2CapSpec
  by_cases hle4 : n.toInt ≤ 4
  · simp only [hle4, ↓reduceIte]
    have h8 : (Int64.ofInt (8 : Nat)).toInt = 8 := rfl
    rw [h8]
    refine ⟨⟨3, Nat.le_refl 3, rfl⟩, by omega, by omega, by omega, fun h => by omega⟩
  · simp only [hle4, ↓reduceIte]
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
    refine ⟨by simpa using hpow, by omega, by omega, by omega, fun h8 => ?_⟩
    have hmin' := hmin (by omega)
    omega

theorem pow2_cap_small_returns_eight (fuel : Nat) (n : I64)
    (hlo : -(2 ^ 62 : Int) ≤ n.toInt) (hhi : n.toInt ≤ 4) (hfuel : fuel ≥ 1) :
    pow2_cap fuel n = .ok 8 := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
    unfold pow2_cap whileLoop
    have h2n : (n * (2 : I64)).toInt = 2 * n.toInt := by
      rw [Int64.toInt_mul]
      have h2 : (2 : I64).toInt = 2 := rfl
      rw [h2, Int.bmod_eq_of_le] <;> omega
    have hlt : ¬ ((8 : I64) < n * (2 : I64)) := by
      intro h
      have h' := Int64.lt_iff_toInt_lt.mp h
      have h8i : (8 : I64).toInt = 8 := rfl
      omega
    simp [hlt, bind, pure]

theorem pow2_cap_monotone (fuel : Nat) (n1 n2 : I64)
    (hs1 : Pow2CapSafe n1) (hs2 : Pow2CapSafe n2)
    (h12 : n1.toInt ≤ n2.toInt) (hfuel : fuel ≥ 60) :
    ∃ c1 c2 : I64,
      pow2_cap fuel n1 = .ok c1 ∧
      pow2_cap fuel n2 = .ok c2 ∧
      c1.toInt ≤ c2.toInt := by
  refine ⟨Int64.ofInt (pow2CapSpec n1.toInt), Int64.ofInt (pow2CapSpec n2.toInt),
    pow2_cap_exact_safe fuel n1 hs1 hfuel, pow2_cap_exact_safe fuel n2 hs2 hfuel, ?_⟩
  have h1_le := pow2CapSpec_le_pow62 hs1
  have h2_le := pow2CapSpec_le_pow62 hs2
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
        exact pow2CapNatAux_le_self 60 8 (2 * n2.toInt.toNat)
    · have h2 : ¬ (n2.toInt ≤ 4) := by omega
      simp only [h1, h2, ↓reduceIte]
      exact pow2CapNatAux_mono 60 3 (2 * n1.toInt.toNat) (2 * n2.toInt.toNat) (by omega)
  omega

/-! ### Part 7: Machine-checked real bugs in `pow2_cap` -/

private theorem whileLoop_zero_loops_forever (fuel : Nat) (target : I64) (ht : 0 < target.toInt) :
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
      (0 : I64) = .ub "loop fuel exhausted" := by
  induction fuel with
  | zero => rfl
  | succ f ih =>
    unfold whileLoop
    have hlt : (0 : I64) < target := Int64.lt_iff_toInt_lt.mpr ht
    have hshl : i64Shl (0 : I64) (1 : I64) = .ok (0 : I64) := rfl
    simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hshl, bind, pure]
    exact ih

private theorem whileLoop_reaches_zero_loops_forever (fuel : Nat) (k : Nat) (target : I64)
    (hk : k ≤ 62) (ht : (2 ^ 62 : Int) < target.toInt) :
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
      (Int64.ofInt ((2 ^ k : Nat) : Int)) = .ub "loop fuel exhausted" := by
  induction hrem : (62 - k) generalizing fuel k with
  | zero =>
    have hk62 : k = 62 := by omega
    subst hk62
    cases fuel with
    | zero => rfl
    | succ fuel1 =>
      unfold whileLoop
      have hc62 : (Int64.ofInt ((2 ^ 62 : Nat) : Int)).toInt = (2 ^ 62 : Int) :=
        i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
      have hlt1 : Int64.ofInt ((2 ^ 62 : Nat) : Int) < target :=
        Int64.lt_iff_toInt_lt.mpr (by rw [hc62]; omega)
      have hshl1 : i64Shl (Int64.ofInt ((2 ^ 62 : Nat) : Int)) (1 : I64) =
          .ok (Int64.ofInt i64MinInt) := rfl
      simp only [hlt1, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hshl1, bind, pure]
      cases fuel1 with
      | zero => rfl
      | succ fuel2 =>
        unfold whileLoop
        have hcmin : (Int64.ofInt i64MinInt).toInt = i64MinInt := rfl
        have hlt2 : Int64.ofInt i64MinInt < target :=
          Int64.lt_iff_toInt_lt.mpr (by rw [hcmin]; unfold i64MinInt; omega)
        have hshl2 : i64Shl (Int64.ofInt i64MinInt) (1 : I64) = .ok (0 : I64) := rfl
        simp only [hlt2, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hshl2, bind]
        exact whileLoop_zero_loops_forever fuel2 target (by omega)
  | succ r ih =>
    cases fuel with
    | zero => rfl
    | succ fuel' =>
      unfold whileLoop
      have hpow_nn : (0 : Int) ≤ ((2 ^ k : Nat) : Int) := Int.natCast_nonneg _
      have hpow_le : ((2 ^ k : Nat) : Int) ≤ 2 ^ 61 := by
        have : 2 ^ k ≤ 2 ^ 61 := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hck : (Int64.ofInt ((2 ^ k : Nat) : Int)).toInt = ((2 ^ k : Nat) : Int) :=
        i64_toInt_ofInt_eq (by unfold i64MinInt; omega) (by unfold i64MaxInt; omega)
      have hlt : Int64.ofInt ((2 ^ k : Nat) : Int) < target :=
        Int64.lt_iff_toInt_lt.mpr (by rw [hck]; omega)
      have hshl : i64Shl (Int64.ofInt ((2 ^ k : Nat) : Int)) (1 : I64) =
          .ok (Int64.ofInt ((2 ^ (k + 1) : Nat) : Int)) := by
        rw [i64_shl_one_safe (by rw [hck]; omega) (by rw [hck]; omega)]
        rw [hck]; congr 2; rw [Nat.pow_succ]; omega
      simp only [hlt, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hshl, bind, pure]
      exact ih fuel' (k + 1) (by omega) (by omega)

/-- REAL BUG 1 in unmodified `wcoj.odin:105` (`pow2_cap`):
    For EVERY `n` with `2^61 < n < 2^62`, `n * 2 ∈ (2^62, 2^63 - 1]` is positive and
    strictly larger than `2^62`. When `cap` reaches `2^62`, `cap <<= 1` overflows signed
    `i64` to `-2^63`, then `0`, then stays at `0 < n * 2` forever — a true infinite loop
    (diverging for EVERY `fuel : Nat`)! -/
theorem pow2_cap_overflow_infinite_loop_bug (fuel : Nat) (n : I64)
    (hlo : (2 ^ 61 : Int) < n.toInt) (hhi : n.toInt < (2 ^ 62 : Int)) :
    pow2_cap fuel n = .ub "loop fuel exhausted" := by
  unfold pow2_cap
  have h2n : (n * (2 : I64)).toInt = 2 * n.toInt := by
    rw [Int64.toInt_mul]
    have h2 : (2 : I64).toInt = 2 := rfl
    rw [h2, Int.bmod_eq_of_le] <;> omega
  have hdiv := whileLoop_reaches_zero_loops_forever fuel 3 (n * (2 : I64)) (by omega)
    (by rw [h2n]; omega)
  change (do
    let __do_lift ← whileLoop (ρ := I64) fuel _ _ (Int64.ofInt ((2 ^ 3 : Nat) : Int))
    match __do_lift with
    | .ret v => pure v
    | .done v => pure v) = _
  rw [hdiv]
  rfl

/-- REAL BUG 2 in unmodified `wcoj.odin:105` (`pow2_cap`):
    For EVERY `n ≥ 2^62` (all the way to `i64Max`), `n * 2` overflows signed `i64`
    into a negative value `[-2^63, -2]`, so `8 < n * 2` is immediately false and
    `pow2_cap` silently returns `8` (drastically undersizing the hash table instead of `≥ 2*n`). -/
theorem pow2_cap_signed_mul_wrap_undersize_bug (fuel : Nat) (n : I64)
    (hlo : (2 ^ 62 : Int) ≤ n.toInt) (hfuel : fuel ≥ 1) :
    pow2_cap fuel n = .ok 8 := by
  cases fuel with
  | zero => omega
  | succ fuel' =>
    unfold pow2_cap whileLoop
    have hhi : n.toInt ≤ 2 ^ 63 - 1 := by
      have := (i64_toInt_bounds n).2
      unfold i64MaxInt at this
      exact this
    have h2n_neg : (n * (2 : I64)).toInt < 0 := by
      rw [Int64.toInt_mul]
      have h2 : (2 : I64).toInt = 2 := rfl
      rw [h2]
      have hsub : (n.toInt * 2).bmod (2 ^ 64) = n.toInt * 2 - 2 ^ 64 := by
        have h1 : (n.toInt * 2 - 2 ^ 64).bmod (2 ^ 64) = n.toInt * 2 - 2 ^ 64 := by
          rw [Int.bmod_eq_of_le] <;> omega
        have h2' : (n.toInt * 2).bmod (2 ^ 64) = (n.toInt * 2 - 2 ^ 64).bmod (2 ^ 64) := by
          simp [Int.bmod]
        rw [h2', h1]
      rw [hsub]
      omega
    have hlt : ¬ ((8 : I64) < n * (2 : I64)) := by
      intro h
      have h' := Int64.lt_iff_toInt_lt.mp h
      have h8i : (8 : I64).toInt = 8 := rfl
      omega
    simp [hlt, bind, pure]

/-- REAL BUG 3 in unmodified `wcoj.odin:105` (`pow2_cap`):
    On negative input `n = -2^62 - 1`, signed multiplication `n * 2` wraps positive
    to `2^63 - 2 > 2^62`, causing `pow2_cap` to enter the same infinite loop for EVERY `fuel`. -/
theorem pow2_cap_negative_mul_wrap_infinite_loop_bug (fuel : Nat) :
    pow2_cap fuel (Int64.ofInt (-(2 ^ 62 : Int) - 1)) = .ub "loop fuel exhausted" := by
  unfold pow2_cap
  have h2n : (Int64.ofInt (-(2 ^ 62 : Int) - 1) * (2 : I64)).toInt = (2 ^ 63 - 2 : Int) := by
    decide
  have hdiv := whileLoop_reaches_zero_loops_forever fuel 3
    (Int64.ofInt (-(2 ^ 62 : Int) - 1) * (2 : I64)) (by omega) (by rw [h2n]; omega)
  change (do
    let __do_lift ← whileLoop (ρ := I64) fuel _ _ (Int64.ofInt ((2 ^ 3 : Nat) : Int))
    match __do_lift with
    | .ret v => pure v
    | .done v => pure v) = _
  rw [hdiv]
  rfl

end TinyQueryVerified.Stage22TrieHashProof
