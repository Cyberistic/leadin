import LeadinTrusted.Semantics
import TinyQueryVerified.Stage19FingerprintCaptured
import TinyQueryVerified.Stage19FingerprintSpec

open LeadinTrusted
open TinyQueryVerified.Stage19FingerprintCaptured
open TinyQueryVerified.Stage19FingerprintSpec

namespace TinyQueryVerified.Stage19FingerprintProof

-- ---- Core `sliceLoopAux` / `Array.toList` invariant for `hash_fnv64a` ----

private theorem array_toList_drop_eq_cons {α : Type u} (a : Array α) (i : Nat) (hi : i < a.size) :
    a.toList.drop i = a[i] :: a.toList.drop (i + 1) := by
  have hi' : i < a.toList.length := by simpa using hi
  rw [List.drop_eq_getElem_cons hi']
  rfl

private theorem array_toList_drop_ge_nil {α : Type u} (a : Array α) (i : Nat) (hi : ¬ i < a.size) :
    a.toList.drop i = [] := by
  apply List.drop_eq_nil_of_le
  have : a.size ≤ i := Nat.le_of_not_lt hi
  simpa using this

private theorem sliceLoopAux_fnv_exact (data : Array U8) :
    ∀ (k idx : Nat) (h : U64),
      data.size - idx = k →
      sliceLoopAux (ρ := U64) data idx h
        (fun (b : U8) (_ : I64) (st : U64) => do
          let h := st
          let __asgn_6 : U64 := (h ^^^ u8ToU64 b) * (1099511628211 : U64)
          let h := __asgn_6
          return LoopStep.cont h)
      = .ok (.done (fnv1aList h (data.toList.drop idx))) := by
  intro k
  induction k with
  | zero =>
    intro idx h hk
    have hnot : ¬ idx < data.size := by omega
    unfold sliceLoopAux
    simp only [hnot, ↓reduceDIte]
    rw [array_toList_drop_ge_nil data idx hnot]
    rfl
  | succ k' ih =>
    intro idx h hk
    have hlt : idx < data.size := by omega
    have hstep :
        sliceLoopAux (ρ := U64) data idx h
          (fun (b : U8) (_ : I64) (st : U64) => do
            let h := st
            let __asgn_6 : U64 := (h ^^^ u8ToU64 b) * (1099511628211 : U64)
            let h := __asgn_6
            return LoopStep.cont h)
        = sliceLoopAux (ρ := U64) data (idx + 1) (fnv1aStep h data[idx])
          (fun (b : U8) (_ : I64) (st : U64) => do
            let h := st
            let __asgn_6 : U64 := (h ^^^ u8ToU64 b) * (1099511628211 : U64)
            let h := __asgn_6
            return LoopStep.cont h) := by
      conv => lhs; unfold sliceLoopAux
      simp only [hlt, ↓reduceDIte, Bind.bind, Pure.pure]
      rfl
    rw [hstep, ih (idx + 1) (fnv1aStep h data[idx]) (by omega)]
    rw [array_toList_drop_eq_cons data idx hlt]
    rfl

private theorem sliceSub_full_toArray {α : Type u} {n : Nat} (v : Vector α n)
    (hn : (n : Int) ≤ i64MaxInt) :
    sliceSub v.toArray (0 : I64) (Int64.ofNat n) = .ok v.toArray := by
  unfold sliceSub
  have h0 : (0 : I64).toInt = 0 := rfl
  have hn_int : (Int64.ofNat n).toInt = (n : Int) := by
    have hbv : (Int64.ofNat n).toBitVec = BitVec.ofNat 64 n := rfl
    rw [Int64.toInt, hbv, BitVec.toInt]
    have hmod : n % 2 ^ 64 = n := Nat.mod_eq_of_lt (by unfold i64MaxInt at hn; omega)
    have hnat : (BitVec.ofNat 64 n).toNat = n := by simp [BitVec.toNat_ofNat, hmod]
    rw [hnat]
    have hlt : 2 * n < 2 ^ 64 := by unfold i64MaxInt at hn; omega
    simp [hlt]
  have hsz : v.toArray.size = n := v.size_toArray
  simp only [h0, hn_int, hsz]
  have hneg : ¬ ((0 : Int) < 0) := by omega
  have hgt : ¬ ((0 : Int) > (n : Int)) := by omega
  have hhi : ¬ ((n : Int).toNat > n) := by omega
  simp only [hneg, hgt, hhi, ↓reduceIte]
  have h0n : (0 : Int).toNat = 0 := rfl
  have hnn : (n : Int).toNat = n := Int.toNat_natCast n
  rw [h0n, hnn]
  congr 1
  exact Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, by omega⟩)

-- ---- Audited public theorems ----

/-- Exact FNV-1a 64-bit specification for captured `core:hash.fnv64a`. -/
theorem hash_fnv64a_exact (data : OdinSlice U8) (seed : U64)
    (hsize : (data.size : Int) ≤ i64MaxInt) :
    hash_fnv64a data seed = .ok (fnv1aBytes seed data) := by
  unfold hash_fnv64a sliceLoop
  have hnot : ¬ ((data.size : Int) > i64MaxInt) := by omega
  simp only [hnot, ↓reduceIte]
  have hloop := sliceLoopAux_fnv_exact data data.size 0 seed (Nat.sub_zero data.size)
  rw [hloop]
  simp only [Bind.bind, Pure.pure, List.drop_zero]
  rfl

/-- Empty-slice identity: `hash_fnv64a #[] seed = .ok seed`. -/
theorem hash_fnv64a_empty (seed : U64) :
    hash_fnv64a #[] seed = .ok seed := by
  rw [hash_fnv64a_exact #[] seed (by decide)]
  rfl

/-- Byte-by-byte compositionality: hashing `a ++ b` equals streaming `a` then `b`. -/
theorem hash_fnv64a_append (a b : OdinSlice U8) (seed : U64)
    (hsize : ((a ++ b).size : Int) ≤ i64MaxInt) :
    hash_fnv64a (a ++ b) seed = (do let h1 ← hash_fnv64a a seed; hash_fnv64a b h1) := by
  have ha : (a.size : Int) ≤ i64MaxInt := by
    have : (a ++ b).size = a.size + b.size := Array.size_append
    omega
  have hb : (b.size : Int) ≤ i64MaxInt := by
    have : (a ++ b).size = a.size + b.size := Array.size_append
    omega
  rw [hash_fnv64a_exact (a ++ b) seed hsize, hash_fnv64a_exact a seed ha]
  simp only [Bind.bind, hash_fnv64a_exact b _ hb]
  unfold fnv1aBytes fnv1aList
  rw [Array.toList_append, List.foldl_append]

/-- Single-byte FNV-1a step is bijective in state `h` (since `fnvPrime` is odd mod `2^64`). -/
theorem fnv1a_step_injective (b : U8) (h1 h2 : U64)
    (heq : fnv1aStep h1 b = fnv1aStep h2 b) : h1 = h2 := by
  have hinv : fnvPrime * (14886173955864302971 : U64) = (1 : U64) := by decide
  have hmul : (h1 ^^^ u8ToU64 b) * fnvPrime * (14886173955864302971 : U64) =
      (h2 ^^^ u8ToU64 b) * fnvPrime * (14886173955864302971 : U64) :=
    congrArg (· * (14886173955864302971 : U64)) heq
  have hassoc1 : (h1 ^^^ u8ToU64 b) * fnvPrime * (14886173955864302971 : U64) =
      (h1 ^^^ u8ToU64 b) * (fnvPrime * (14886173955864302971 : U64)) :=
    UInt64.mul_assoc _ _ _
  have hassoc2 : (h2 ^^^ u8ToU64 b) * fnvPrime * (14886173955864302971 : U64) =
      (h2 ^^^ u8ToU64 b) * (fnvPrime * (14886173955864302971 : U64)) :=
    UInt64.mul_assoc _ _ _
  rw [hassoc1, hassoc2, hinv, UInt64.mul_one, UInt64.mul_one] at hmul
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := congrArg (fun u : U64 => u.toBitVec.getLsbD i) hmul
  simp only [UInt64.toBitVec_xor, BitVec.getLsbD_xor] at hb
  cases hx1 : h1.toBitVec.getLsbD i <;> cases hx2 : h2.toBitVec.getLsbD i <;>
    cases hxb : (u8ToU64 b).toBitVec.getLsbD i <;> simp [hx1, hx2, hxb] at hb ⊢

/-- Exact specification for `fingerprint.odin:hash_str`: FNV-1a over `s` plus `0xff` delimiter. -/
theorem hash_str_exact (h : U64) (s : OdinString)
    (hsize : (s.size : Int) ≤ i64MaxInt) :
    hash_str h s = .ok (expectedHashStr h s) := by
  unfold hash_str
  have hsub : sliceSub (#v[(255 : U8)]).toArray (0 : I64) (1 : I64) = .ok #[255] := by
    have := sliceSub_full_toArray #v[(255 : U8)] (by decide)
    exact this
  rw [hash_fnv64a_exact s h hsize]
  simp only [Bind.bind, hsub]
  rw [hash_fnv64a_exact #[255] (fnv1aBytes h s) (by decide)]
  rfl

/-- Byte-by-byte compositionality for `hash_str`: `hash_str h (a ++ b)` streams `a` then `hash_str _ b`. -/
theorem hash_str_append_compose (h : U64) (a b : OdinString)
    (hsize : ((a ++ b).size : Int) ≤ i64MaxInt) :
    hash_str h (a ++ b) = (do let h1 ← hash_fnv64a a h; hash_str h1 b) := by
  have ha : (a.size : Int) ≤ i64MaxInt := by
    have : (a ++ b).size = a.size + b.size := Array.size_append
    omega
  have hb : (b.size : Int) ≤ i64MaxInt := by
    have : (a ++ b).size = a.size + b.size := Array.size_append
    omega
  rw [hash_str_exact h (a ++ b) hsize, hash_fnv64a_exact a h ha]
  simp only [Bind.bind, hash_str_exact _ b hb]
  unfold expectedHashStr fnv1aBytes fnv1aList
  rw [Array.toList_append, List.foldl_append]

/-- Empty string still mixes the `0xff` delimiter byte (never a no-op). -/
theorem hash_str_empty (h : U64) :
    hash_str h #[] = .ok (fnv1aStep h 255) := by
  rw [hash_str_exact h #[] (by decide)]
  rfl

/-- Delimiter separation witness: `hash_str` distinguishes `("ab", "c")` from `("a", "bc")`. -/
theorem hash_str_delimiter_separates_concat :
    (do let h1 ← hash_str fnvOffsetBasis #[97, 98]; hash_str h1 #[99]) ≠
    (do let h1 ← hash_str fnvOffsetBasis #[97]; hash_str h1 #[98, 99]) := by
  rw [hash_str_exact fnvOffsetBasis #[97, 98] (by decide),
      hash_str_exact fnvOffsetBasis #[97] (by decide)]
  simp only [Bind.bind, hash_str_exact _ #[99] (by decide), hash_str_exact _ #[98, 99] (by decide)]
  decide

/-- Unconditional exact specification for `fingerprint.odin:hash_u64` (8-byte little-endian FNV-1a). -/
theorem hash_u64_exact (h v : U64) :
    hash_u64 h v = .ok (expectedHashU64 h v) := by
  unfold hash_u64
  dsimp only
  have hsub : sliceSub (u64ToLEBytes v).toArray (0 : I64) (8 : I64) = .ok (u64ToLEBytes v).toArray :=
    sliceSub_full_toArray (u64ToLEBytes v) (by decide)
  rw [hsub]
  simp only [Bind.bind]
  have hsz : ((u64ToLEBytes v).toArray.size : Int) ≤ i64MaxInt := by
    have : (u64ToLEBytes v).toArray.size = 8 := (u64ToLEBytes v).size_toArray
    rw [this]; decide
  rw [hash_fnv64a_exact (u64ToLEBytes v).toArray h hsz]
  rfl

/-- Little-endian 4+4 byte compositionality for `hash_u64`: low 32 bits then high 32 bits. -/
theorem hash_u64_split_lo_hi (h v : U64) :
    hash_u64 h v =
      (do
        let hlo ← hash_fnv64a #[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8] h
        hash_fnv64a #[(v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8] hlo) := by
  rw [hash_u64_exact h v,
      hash_fnv64a_exact #[v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8] h (by simp [i64MaxInt])]
  simp only [Bind.bind,
      hash_fnv64a_exact #[(v >>> 32).toUInt8, (v >>> 40).toUInt8, (v >>> 48).toUInt8, (v >>> 56).toUInt8] _ (by simp [i64MaxInt]),
      expectedHashU64, fnv1aBytes, fnv1aList, u64LEByteList, List.foldl_cons, List.foldl_nil]

/-- Standard IETF FNV-1a 64-bit golden test vectors (`""`, `"a"`, `"foobar"`). -/
theorem hash_fnv64a_golden_vectors :
    hash_fnv64a #[] fnvOffsetBasis = .ok 14695981039346656037 ∧
    hash_fnv64a #[97] fnvOffsetBasis = .ok 12638187200555641996 ∧
    hash_fnv64a foobarBytes fnvOffsetBasis = .ok 9625390261332436968 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hash_fnv64a_exact #[] fnvOffsetBasis (by decide)]; decide
  · rw [hash_fnv64a_exact #[97] fnvOffsetBasis (by decide)]; decide
  · rw [hash_fnv64a_exact foobarBytes fnvOffsetBasis (by decide)]; decide

/-- Golden vector for TinyQuery's root plan-cache domain separator `"tinyquery-uop-v1"`. -/
theorem hash_str_golden_tinyquery_v1 :
    hash_str fnvOffsetBasis tinyqueryDomainTag = .ok 15201375352078323127 := by
  rw [hash_str_exact fnvOffsetBasis tinyqueryDomainTag (by decide)]
  decide

/-- Golden test vectors for `hash_u64` (`0` and `0x0102030405060708`). -/
theorem hash_u64_golden_vectors :
    hash_u64 fnvOffsetBasis 0 = .ok 12161962213042174405 ∧
    hash_u64 fnvOffsetBasis 0x0102030405060708 = .ok 895447315735140821 := by
  refine ⟨?_, ?_⟩
  · rw [hash_u64_exact fnvOffsetBasis 0]; decide
  · rw [hash_u64_exact fnvOffsetBasis 0x0102030405060708]; decide

end TinyQueryVerified.Stage19FingerprintProof
