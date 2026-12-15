import CryptoVerified.Ed25519Captured
import CryptoVerified.Ed25519Spec
import CryptoVerified.Curve25519Proof
import CryptoVerified.X25519Proof

namespace CryptoVerified.Ed25519Proof

open LeadinTrusted
open CryptoVerified.Ed25519Captured
open CryptoVerified.Ed25519Spec

/-! ## Core monadic, modular-arithmetic, and `SepHeap` helpers -/

private theorem bind_ok_eq {α β : Type} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := rfl

private theorem pure_bind_eq {α β : Type} (x : α) (f : α → Result β) :
    (pure x >>= f) = f x := rfl

private theorem tight_to_loose {a0 a1 a2 a3 a4 : U64}
    (ht : TightBound a0 a1 a2 a3 a4) : LooseBound a0 a1 a2 a3 a4 := by
  rcases ht with ⟨h0, h1, h2, h3, h4⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

private theorem p25519_pos : 0 < p25519 := by decide

private theorem mod_add_congr {a a' b b' m : Nat}
    (ha : a % m = a' % m) (hb : b % m = b' % m) :
    (a + b) % m = (a' + b') % m := by
  rw [Nat.add_mod, ha, hb, ← Nat.add_mod]

private theorem mod_mul_congr {a a' b b' m : Nat}
    (ha : a % m = a' % m) (hb : b % m = b' % m) :
    (a * b) % m = (a' * b') % m := by
  rw [Nat.mul_mod, ha, hb, ← Nat.mul_mod]

private theorem imod_add {a a' b b' : Int}
    (ha : a % (p25519 : Int) = a' % (p25519 : Int))
    (hb : b % (p25519 : Int) = b' % (p25519 : Int)) :
    (a + b) % (p25519 : Int) = (a' + b') % (p25519 : Int) := by
  rw [Int.add_emod, ha, hb, ← Int.add_emod]

private theorem imod_sub {a a' b b' : Int}
    (ha : a % (p25519 : Int) = a' % (p25519 : Int))
    (hb : b % (p25519 : Int) = b' % (p25519 : Int)) :
    (a - b) % (p25519 : Int) = (a' - b') % (p25519 : Int) := by
  rw [Int.sub_emod, ha, hb, ← Int.sub_emod]

private theorem imod_mul {a a' b b' : Int}
    (ha : a % (p25519 : Int) = a' % (p25519 : Int))
    (hb : b % (p25519 : Int) = b' % (p25519 : Int)) :
    (a * b) % (p25519 : Int) = (a' * b') % (p25519 : Int) := by
  rw [Int.mul_emod, ha, hb, ← Int.mul_emod]

private theorem imod_natMod (n : Nat) :
    ((n % p25519 : Nat) : Int) % (p25519 : Int) = (n : Int) % (p25519 : Int) := by
  rw [Int.natCast_emod, Int.emod_emod]

private theorem mod_eq_of_add_eq {r a b : Nat} (h : r + b = a + 2 * p25519) :
    r % p25519 = modSubP a b := by
  unfold modSubP
  have hp := p25519_pos
  have h1 : (r + b) % p25519 = a % p25519 := by
    rw [h, Nat.add_mul_mod_self_right]
  have hlt_a : a % p25519 < p25519 := Nat.mod_lt a hp
  have hlt_b : b % p25519 < p25519 := Nat.mod_lt b hp
  have hlt_r : r % p25519 < p25519 := Nat.mod_lt r hp
  have hrb : (r % p25519 + b % p25519) % p25519 = a % p25519 := by
    rw [← Nat.add_mod, h1]
  by_cases hsum : r % p25519 + b % p25519 < p25519
  · rw [Nat.mod_eq_of_lt hsum] at hrb
    have heq : a % p25519 + p25519 - b % p25519 = r % p25519 + p25519 := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_r]
  · have hsub : (r % p25519 + b % p25519) % p25519 = r % p25519 + b % p25519 - p25519 := by
      have h2 : r % p25519 + b % p25519 = (r % p25519 + b % p25519 - p25519) + p25519 := by omega
      conv => lhs; rw [h2]
      rw [Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hsub] at hrb
    have heq : a % p25519 + p25519 - b % p25519 = r % p25519 := by omega
    rw [heq, Nat.mod_eq_of_lt hlt_r]

private theorem modSubP_congr {a a' b b' : Nat}
    (ha : a % p25519 = a' % p25519) (hb : b % p25519 = b' % p25519) :
    modSubP a b = modSubP a' b' := by
  unfold modSubP; rw [ha, hb]

private theorem modSubP_lt (a b : Nat) : modSubP a b < p25519 :=
  Nat.mod_lt _ p25519_pos

private theorem modSubP_mod (a b : Nat) : modSubP a b % p25519 = modSubP a b :=
  Nat.mod_eq_of_lt (modSubP_lt a b)

private theorem modSubP_int (a b : Nat) :
    ((modSubP a b : Int) % (p25519 : Int)) = (((a : Int) - (b : Int)) % (p25519 : Int)) := by
  unfold modSubP
  have hb : b % p25519 < p25519 := Nat.mod_lt b p25519_pos
  have hsub : ((a % p25519 + p25519 - b % p25519 : Nat) : Int) =
      ((a % p25519 : Nat) : Int) + (p25519 : Int) - ((b % p25519 : Nat) : Int) := by omega
  rw [Int.natCast_emod, Int.emod_emod, hsub, Int.natCast_emod a, Int.natCast_emod b]
  have h1 : ((a : Int) % (p25519 : Int) + (p25519 : Int) - (b : Int) % (p25519 : Int)) % (p25519 : Int) =
      ((a : Int) % (p25519 : Int) - (b : Int) % (p25519 : Int)) % (p25519 : Int) := by
    have : (a : Int) % (p25519 : Int) + (p25519 : Int) - (b : Int) % (p25519 : Int) =
        ((a : Int) % (p25519 : Int) - (b : Int) % (p25519 : Int)) + (p25519 : Int) := by omega
    rw [this, Int.add_emod_right]
  rw [h1, ← Int.sub_emod]

private theorem nat_mod_eq_of_int_mod_eq {a b : Nat}
    (h : ((a : Int) % (p25519 : Int)) = ((b : Int) % (p25519 : Int))) :
    a % p25519 = b % p25519 := by
  have h1 : ((a % p25519 : Nat) : Int) = ((b % p25519 : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_emod]; exact h
  exact Int.ofNat.inj h1

private theorem int_mod_zero_of_mul_two {x : Int}
    (h : (2 * x) % (p25519 : Int) = 0) : x % (p25519 : Int) = 0 := by
  have hinv : (2 * (((p25519 + 1) / 2 : Nat) : Int)) % (p25519 : Int) = 1 := by decide
  have h1 : (2 * (((p25519 + 1) / 2 : Nat) : Int) * x) % (p25519 : Int) = x % (p25519 : Int) := by
    rw [Int.mul_emod, hinv, Int.one_mul, Int.emod_emod]
  have h2 : (2 * (((p25519 + 1) / 2 : Nat) : Int) * x) % (p25519 : Int) = 0 := by
    have hre : 2 * (((p25519 + 1) / 2 : Nat) : Int) * x = (((p25519 + 1) / 2 : Nat) : Int) * (2 * x) := by
      rw [Int.mul_comm 2, Int.mul_assoc]
    rw [hre, Int.mul_emod, h, Int.mul_zero, Int.zero_emod]
  rw [← h1, h2]

private theorem int_mod_eq_of_sub_zero {a b : Int}
    (h : (a - b) % (p25519 : Int) = 0) : a % (p25519 : Int) = b % (p25519 : Int) := by
  have h1 : (a - b + b) % (p25519 : Int) = b % (p25519 : Int) := by
    rw [Int.add_emod, h, Int.zero_add, Int.emod_emod]
  have h2 : a - b + b = a := by omega
  rw [h2] at h1; exact h1

private theorem int64_toInt_ofInt_of_range {x : Int}
    (hlo : -9223372036854775808 ≤ x) (hhi : x ≤ 9223372036854775807) :
    (Int64.ofInt x).toInt = x := by
  have h1 : -(((2 ^ 64 : Nat) : Int) / 2) ≤ x := by omega
  have h2 : x < (((2 ^ 64 : Nat) : Int) + 1) / 2 := by omega
  rw [Int64.toInt_ofInt]
  exact Int.bmod_eq_of_le h1 h2

private theorem ptrAdd_eq_ok_alloc {p q : Ptr} {delta : I64}
    (hpa : ptrAdd p delta = .ok q) : q.alloc = p.alloc := by
  unfold ptrAdd at hpa
  dsimp only at hpa
  split at hpa
  · cases hpa
  · cases hpa; rfl

private theorem ptrAdd_zero_nat (p : Ptr) (hp : p.offset = 0) (k : Nat) (hk : k < 64) :
    ptrAdd p (Int64.ofInt (k : Int)) = .ok { alloc := p.alloc, offset := Int64.ofInt (k : Int) } := by
  have hp0 : p.offset.toInt = 0 := by rw [hp]; rfl
  have hki : (Int64.ofInt (k : Int)).toInt = (k : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
  rw [ptrAdd_of_in_range (by rw [hp0, hki]; unfold i64MinInt; omega)
    (by rw [hp0, hki]; unfold i64MaxInt; omega), hp0, hki, Int.zero_add]

private theorem ptrAdd_zero_mul8 (p : Ptr) (hp : p.offset = 0) (k : Nat) (hk : k < 5) :
    ptrAdd p (Int64.ofInt ((Int64.ofInt (k : Int)).toInt * 8)) =
      .ok { alloc := p.alloc, offset := Int64.ofInt ((k * 8 : Nat) : Int) } := by
  have hp0 : p.offset.toInt = 0 := by rw [hp]; rfl
  have hki : (Int64.ofInt (k : Int)).toInt = (k : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
  have hk8 : (Int64.ofInt ((k : Int) * 8)).toInt = (k : Int) * 8 := int64_toInt_ofInt_of_range (by omega) (by omega)
  rw [hki, ptrAdd_of_in_range (by rw [hp0, hk8]; unfold i64MinInt; omega)
    (by rw [hp0, hk8]; unfold i64MaxInt; omega), hp0, hk8, Int.zero_add]
  rfl

private theorem feAlloc_of_frame {h h' : SepHeap} {p : Ptr}
    (ha : feAlloc h p) (heq : h' p.alloc = h p.alloc) : feAlloc h' p := by
  rcases ha with ⟨hp, blk, hl, hsz⟩
  exact ⟨hp, blk, by rw [heq]; exact hl, hsz⟩

private theorem readArrU64LE_of_frame {h h' : SepHeap} {p : Ptr} {n : Nat} {idx : I64}
    (heq : h' p.alloc = h p.alloc) :
    readArrU64LE h' p n idx = readArrU64LE h p n idx := by
  unfold readArrU64LE
  split
  · rfl
  · cases hpa : ptrAdd p (Int64.ofInt (idx.toInt * 8)) with
    | ub _ => rfl
    | ok q =>
      have hqa := ptrAdd_eq_ok_alloc hpa
      simp only [bind_ok_eq]
      unfold readU64LE
      rw [hqa, heq]

private theorem readArrByte_of_frame {h h' : SepHeap} {p : Ptr} {n : Nat} {idx : I64}
    (heq : h' p.alloc = h p.alloc) :
    readArrByte h' p n idx = readArrByte h p n idx := by
  unfold readArrByte
  split
  · rfl
  · cases hpa : ptrAdd p idx with
    | ub _ => rfl
    | ok q =>
      have hqa := ptrAdd_eq_ok_alloc hpa
      simp only [bind_ok_eq]
      unfold readByte
      rw [hqa, heq]

private theorem feAt_of_frame {h h' : SepHeap} {p : Ptr} {l0 l1 l2 l3 l4 : U64}
    (ha : feAt h p l0 l1 l2 l3 l4) (heq : h' p.alloc = h p.alloc) :
    feAt h' p l0 l1 l2 l3 l4 := by
  rcases ha with ⟨r0, r1, r2, r3, r4⟩
  exact ⟨by rw [readArrU64LE_of_frame heq]; exact r0,
         by rw [readArrU64LE_of_frame heq]; exact r1,
         by rw [readArrU64LE_of_frame heq]; exact r2,
         by rw [readArrU64LE_of_frame heq]; exact r3,
         by rw [readArrU64LE_of_frame heq]; exact r4⟩

private theorem feTightVal_of_frame {h h' : SepHeap} {p : Ptr} {v : Nat}
    (ha : feTightVal h p v) (heq : h' p.alloc = h p.alloc) : feTightVal h' p v := by
  rcases ha with ⟨l0, l1, l2, l3, l4, hat, htb, hev⟩
  exact ⟨l0, l1, l2, l3, l4, feAt_of_frame hat heq, htb, hev⟩

private theorem feLooseVal_of_frame {h h' : SepHeap} {p : Ptr} {v : Nat}
    (ha : feLooseVal h p v) (heq : h' p.alloc = h p.alloc) : feLooseVal h' p v := by
  rcases ha with ⟨l0, l1, l2, l3, l4, hat, hlb, hev⟩
  exact ⟨l0, l1, l2, l3, l4, feAt_of_frame hat heq, hlb, hev⟩

private theorem bytes32Alloc_of_frame {h h' : SepHeap} {p : Ptr}
    (ha : bytes32Alloc h p) (heq : h' p.alloc = h p.alloc) : bytes32Alloc h' p := by
  rcases ha with ⟨hp, blk, hl, hsz⟩
  exact ⟨hp, blk, by rw [heq]; exact hl, hsz⟩

private theorem bytes32At_of_frame {h h' : SepHeap} {p : Ptr} {bs : Fin 32 → U8}
    (ha : bytes32At h p bs) (heq : h' p.alloc = h p.alloc) : bytes32At h' p bs := fun i => by
  rw [readArrByte_of_frame heq]; exact ha i

private theorem stackFresh_of_frame {h h' : SepHeap} {base : AllocId} {n : Nat}
    (hsf : stackFresh h base n) (heq : ∀ j, j < n → h' (base + j) = h (base + j)) :
    stackFresh h' base n := fun j hj => by rw [heq j hj]; exact hsf j hj

private theorem stackFresh_shift {h : SepHeap} {base : AllocId} {n k m : Nat}
    (hsf : stackFresh h base n) (hkm : k + m ≤ n) : stackFresh h (base + k) m := fun j hj => by
  have h1 : base + k + j = base + (k + j) := Nat.add_assoc base k j
  rw [h1]; exact hsf (k + j) (by omega)

private theorem feAlloc_ne_of_none {h : SepHeap} {p : Ptr} {id : AllocId}
    (ha : feAlloc h p) (hn : h id = none) : p.alloc ≠ id := by
  intro heq; rcases ha with ⟨_, blk, hl, _⟩; rw [heq, hn] at hl; cases hl

private theorem feAt_ne_of_none {h : SepHeap} {p : Ptr} {l0 l1 l2 l3 l4 : U64} {id : AllocId}
    (ha : feAt h p l0 l1 l2 l3 l4) (hn : h id = none) : p.alloc ≠ id := by
  intro heq
  have h0 := ha.1
  unfold readArrU64LE at h0
  split at h0
  · cases h0
  · cases hpa : ptrAdd p (Int64.ofInt ((0 : I64).toInt * 8)) with
    | ub _ => rw [hpa] at h0; cases h0
    | ok q =>
      have hqa := ptrAdd_eq_ok_alloc hpa
      rw [hpa, bind_ok_eq] at h0
      unfold readU64LE at h0
      rw [hqa, heq, hn] at h0; cases h0

private theorem feTightVal_ne_of_none {h : SepHeap} {p : Ptr} {v : Nat} {id : AllocId}
    (ha : feTightVal h p v) (hn : h id = none) : p.alloc ≠ id := by
  rcases ha with ⟨_, _, _, _, _, hat, _, _⟩
  exact feAt_ne_of_none hat hn

private theorem bytes32Alloc_ne_of_none {h : SepHeap} {p : Ptr} {id : AllocId}
    (ha : bytes32Alloc h p) (hn : h id = none) : p.alloc ≠ id := by
  intro heq; rcases ha with ⟨_, blk, hl, _⟩; rw [heq, hn] at hl; cases hl

private theorem allocBlock_spec {h : SepHeap} {id : AllocId} {sz : Nat} (hn : h id = none) :
    ∃ h', allocBlock h id sz = .ok h' ∧
      (∃ blk, h' id = some blk ∧ blk.size = sz) ∧
      (∀ k ≠ id, h' k = h k) := by
  unfold allocBlock; rw [hn]
  refine ⟨fun k => if k = id then some (Array.replicate sz (0 : U8)) else h k, rfl, ?_, ?_⟩
  · exact ⟨Array.replicate sz (0 : U8), by simp, Array.size_replicate⟩
  · intro k hk; simp [hk]

private theorem freeBlock_spec {h : SepHeap} {id : AllocId} (hl : ∃ blk, h id = some blk) :
    ∃ h', freeBlock h id = .ok h' ∧ h' id = none ∧ (∀ k ≠ id, h' k = h k) := by
  rcases hl with ⟨blk, hlk⟩
  unfold freeBlock; rw [hlk]
  exact ⟨fun k => if k = id then none else h k, rfl, by simp, fun k hk => by simp [hk]⟩

private theorem zeroBytes_spec {h : SepHeap} {p : Ptr} {n : Nat}
    (hoff : p.offset = 0) (hl : ∃ blk, h p.alloc = some blk ∧ n ≤ blk.size) :
    ∃ h', zeroBytes h p n = .ok h' ∧
      (∃ blk', h' p.alloc = some blk' ∧ n ≤ blk'.size) ∧
      (∀ k ≠ p.alloc, h' k = h k) := by
  rcases hl with ⟨blk, hlk, hsz⟩
  unfold zeroBytes; rw [hlk]
  have hnotneg : ¬ (p.offset.toInt < 0) := by rw [hoff]; decide
  have honat : p.offset.toInt.toNat = 0 := by rw [hoff]; decide
  have hle : 0 + n ≤ blk.size := by omega
  simp only [hnotneg, ↓reduceIte, honat, hle]
  let blk' : Block := blk.mapIdx fun i b => if 0 ≤ i ∧ i < 0 + n then (0 : U8) else b
  refine ⟨fun k => if k = p.alloc then some blk' else h k, rfl,
    ⟨blk', by simp, by dsimp only [blk']; rw [Array.size_mapIdx]; exact hsz⟩,
    fun k hk => by simp [hk]⟩

private theorem array_getElem_eq_of_index_eq {α : Type} {a : Array α} {i j : Nat}
    (heq : i = j) (hi : i < a.size) (hj : j < a.size) : a[i]'hi = a[j]'hj := by
  subst heq; rfl

private theorem allocConstU64Arr_5_spec {h : SepHeap} {id : AllocId}
    (v0 v1 v2 v3 v4 : U64) (hnone : h id = none) :
    ∃ h', allocConstU64Arr h id #[v0, v1, v2, v3, v4] = .ok h' ∧
      feAlloc h' { alloc := id, offset := (0 : I64) } ∧
      feAt h' { alloc := id, offset := (0 : I64) } v0 v1 v2 v3 v4 ∧
      (∀ k ≠ id, h' k = h k) := by
  unfold allocConstU64Arr; rw [hnone]
  let vals : Array U64 := #[v0, v1, v2, v3, v4]
  obtain ⟨blk, hblk_def⟩ : ∃ b : Block, b = Array.ofFn (n := vals.size * 8) (fun i =>
      unpackU64LEByte (vals[i.1 / 8]'(Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.2 (Nat.mul_comm _ _)))) (i.1 % 8)) :=
    ⟨_, rfl⟩
  have hblk_sz : blk.size = 40 := by rw [hblk_def, Array.size_ofFn]; rfl
  let h' : SepHeap := fun k => if k = id then some blk else h k
  have hread : ∀ (j : Nat) (hj : j < 5),
      readArrU64LE h' { alloc := id, offset := (0 : I64) } 5 (Int64.ofInt (j : Int)) = .ok (vals[j]'hj) := by
    intro j hj
    have hj_i : (Int64.ofInt (j : Int)).toInt = (j : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
    have hcond : ¬ ((Int64.ofInt (j : Int)).toInt < 0 || (Int64.ofInt (j : Int)).toInt ≥ (5 : Nat)) := by
      rw [hj_i]; simp; omega
    have hpa := ptrAdd_zero_mul8 { alloc := id, offset := (0 : I64) } rfl j hj
    unfold readArrU64LE
    rw [ite_eq_right (fun htr => False.elim (hcond htr)), hpa, bind_ok_eq]
    let qj : Ptr := { alloc := id, offset := Int64.ofInt ((j * 8 : Nat) : Int) }
    have hqji : qj.offset.toInt = ((j * 8 : Nat) : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
    have hqjnat : qj.offset.toInt.toNat = j * 8 := by omega
    have hr := readU64LE_of_lookup (h := h') (p := qj) (blk := blk) (by dsimp [qj, h']; simp) (by omega) (by omega)
    simp only [hqjnat] at hr; dsimp only [qj] at hr; rw [hr]; congr 1
    have hbyte : ∀ (r : Nat) (hr' : r < 8),
        blk[j * 8 + r]'(by omega) = unpackU64LEByte (vals[j]'hj) r := by
      intro r hr'
      have hg : blk[j * 8 + r]'(by omega) =
          (Array.ofFn (n := vals.size * 8) (fun i =>
            unpackU64LEByte (vals[i.1 / 8]'(Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.2 (Nat.mul_comm _ _)))) (i.1 % 8)))[j * 8 + r]'(by rw [Array.size_ofFn]; show j * 8 + r < 5 * 8; omega) := by
        subst hblk_def; rfl
      rw [hg, Array.getElem_ofFn]
      have hd : (j * 8 + r) / 8 = j := by omega
      have hm : (j * 8 + r) % 8 = r := by omega
      simp only [hm]; congr 1
      exact array_getElem_eq_of_index_eq (a := vals) hd _ hj
    have hb0 : blk[j * 8]'(by omega) = unpackU64LEByte (vals[j]'hj) 0 := hbyte 0 (by decide)
    rw [hb0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
      hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]
    exact packU64LE_unpackU64LEByte (vals[j]'hj)
  refine ⟨h', by rw [← hblk_def], ⟨rfl, blk, by dsimp only [h']; simp, by omega⟩,
    ⟨hread 0 (by decide), hread 1 (by decide), hread 2 (by decide),
     hread 3 (by decide), hread 4 (by decide)⟩, fun k hk => by dsimp only [h']; simp [hk]⟩

private theorem writeArrByte_32_step {h : SepHeap} {p : Ptr} {bs : Fin 32 → U8} {j : Nat} {v : U8}
    (ha : bytes32Alloc h p) (hat : bytes32At h p bs) (hj : j < 32) :
    ∃ h', writeArrByte h p 32 (Int64.ofInt (j : Int)) v = .ok h' ∧
      bytes32Alloc h' p ∧
      bytes32At h' p (fun i => if i.val = j then v else bs i) ∧
      (∀ k ≠ p.alloc, h' k = h k) := by
  rcases ha with ⟨hp, blk, hl, hsz⟩
  have hidx : (Int64.ofInt (j : Int)).toInt = (j : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
  have hcond : ¬ ((Int64.ofInt (j : Int)).toInt < 0 || (Int64.ofInt (j : Int)).toInt ≥ (32 : Nat)) := by
    rw [hidx]; simp; omega
  have hpa := ptrAdd_zero_nat p hp j (by omega)
  have hneg : ¬ ((j : Int) < 0) := by omega
  have hlt : (j : Int).toNat < blk.size := by omega
  let blk' := blk.set (j : Int).toNat v hlt
  let h' : SepHeap := fun k => if k = p.alloc then some blk' else h k
  refine ⟨h', ?_, ⟨hp, blk', by simp [h'], by dsimp only [blk']; rw [Array.size_set]; exact hsz⟩, ?_, fun k hk => by simp [h', hk]⟩
  · unfold writeArrByte
    rw [ite_eq_right (fun htr => False.elim (hcond htr)), hpa, bind_ok_eq]
    unfold writeByte; simp only [hl, hidx, hneg, ↓reduceIte, hlt, ↓reduceDIte]; rfl
  · intro i
    have hi_idx : (Int64.ofInt (i.val : Int)).toInt = (i.val : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
    have hi_cond : ¬ ((Int64.ofInt (i.val : Int)).toInt < 0 || (Int64.ofInt (i.val : Int)).toInt ≥ (32 : Nat)) := by
      rw [hi_idx]; simp; omega
    have hi_pa := ptrAdd_zero_nat p hp i.val (by omega)
    have hi_orig := hat i
    unfold readArrByte at hi_orig ⊢
    rw [ite_eq_right (fun htr => False.elim (hi_cond htr)), hi_pa, bind_ok_eq] at hi_orig ⊢
    unfold readByte at hi_orig ⊢
    simp only [hl, h', ↓reduceIte, hi_idx] at hi_orig ⊢
    have hi_neg : ¬ ((i.val : Int) < 0) := by omega
    have hi_lt : (i.val : Int).toNat < blk.size := by omega
    have hi_lt' : (i.val : Int).toNat < blk'.size := by dsimp only [blk']; rw [Array.size_set]; exact hi_lt
    simp only [hi_neg, ↓reduceIte, hi_lt, hi_lt', ↓reduceDIte, Result.ok.injEq] at hi_orig ⊢
    by_cases hij : i.val = j
    · simp only [hij, ↓reduceIte]
      exact Array.getElem_set_self hlt
    · simp only [hij, ↓reduceIte]
      have hne : (j : Int).toNat ≠ (i.val : Int).toNat := by omega
      exact (Array.getElem_set_ne hlt hi_lt hne).trans hi_orig

/-! ## Delegated `field_curve25519` + `fiat` specs (reused by `rfl` from `Curve25519Proof`/`X25519Proof`) -/

private theorem field_fe_zero_spec (h : SepHeap) (out1 : Ptr) (hout : feAlloc h out1) :
    ∃ h', field_fe_zero h out1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1 (0 : U64) (0 : U64) (0 : U64) (0 : U64) (0 : U64) ∧
      TightBound (0 : U64) (0 : U64) (0 : U64) (0 : U64) (0 : U64) ∧
      eval51 (0 : U64) (0 : U64) (0 : U64) (0 : U64) (0 : U64) = 0 :=
  X25519Proof.field_fe_zero_spec h out1 hout

private theorem field_fe_one_spec (h : SepHeap) (out1 : Ptr) (hout : feAlloc h out1) :
    ∃ h', field_fe_one h out1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1 (1 : U64) (0 : U64) (0 : U64) (0 : U64) (0 : U64) ∧
      TightBound (1 : U64) (0 : U64) (0 : U64) (0 : U64) (0 : U64) ∧
      eval51 (1 : U64) (0 : U64) (0 : U64) (0 : U64) (0 : U64) = 1 :=
  X25519Proof.field_fe_one_spec h out1 hout

private theorem field_fe_set_spec (h : SepHeap) (out1 arg1 : Ptr) (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4) :
    ∃ h', field_fe_set h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1 a0 a1 a2 a3 a4 :=
  X25519Proof.field_fe_set_spec h out1 arg1 a0 a1 a2 a3 a4 hout ha

private theorem field_fe_add_spec (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : U64)
    (hout : feAlloc h out1)
    (ha : feAt h arg1 a0 a1 a2 a3 a4) (hb : feAt h arg2 b0 b1 b2 b3 b4)
    (hta : TightBound a0 a1 a2 a3 a4) (htb : TightBound b0 b1 b2 b3 b4) :
    ∃ h', field_fe_add h out1 arg1 arg2 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        LooseBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 = eval51 a0 a1 a2 a3 a4 + eval51 b0 b1 b2 b3 b4 :=
  Curve25519Proof.fe_add_spec h out1 arg1 arg2 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hout ha hb hta htb

private theorem field_fe_sub_spec (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : U64)
    (hout : feAlloc h out1)
    (ha : feAt h arg1 a0 a1 a2 a3 a4) (hb : feAt h arg2 b0 b1 b2 b3 b4)
    (hta : TightBound a0 a1 a2 a3 a4) (htb : TightBound b0 b1 b2 b3 b4) :
    ∃ h', field_fe_sub h out1 arg1 arg2 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        LooseBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 + eval51 b0 b1 b2 b3 b4 = eval51 a0 a1 a2 a3 a4 + 2 * p25519 :=
  Curve25519Proof.fe_sub_spec h out1 arg1 arg2 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hout ha hb hta htb

private theorem field_fe_carry_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hla : LooseBound a0 a1 a2 a3 a4) :
    ∃ h', field_fe_carry h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 % p25519 = eval51 a0 a1 a2 a3 a4 % p25519 :=
  Curve25519Proof.fe_carry_spec h out1 arg1 a0 a1 a2 a3 a4 hout ha hla

private theorem field_fe_carry_opp_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hta : TightBound a0 a1 a2 a3 a4) :
    ∃ h', field_fe_carry_opp h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        (eval51 r0 r1 r2 r3 r4 + eval51 a0 a1 a2 a3 a4) % p25519 = 0 :=
  X25519Proof.field_fe_carry_opp_spec h out1 arg1 a0 a1 a2 a3 a4 hout ha hta

private theorem field_fe_cond_assign_spec (h : SepHeap) (out1 arg1 : Ptr) (flag : I64)
    (cur0 cur1 cur2 cur3 cur4 new0 new1 new2 new3 new4 : U64)
    (hout : feAlloc h out1)
    (hcur : feAt h out1 cur0 cur1 cur2 cur3 cur4) (hnew : feAt h arg1 new0 new1 new2 new3 new4)
    (hflag : flag = (0 : I64) ∨ flag = (1 : I64)) :
    ∃ h', field_fe_cond_assign h out1 arg1 flag = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1
        (if flag == (0 : I64) then cur0 else new0)
        (if flag == (0 : I64) then cur1 else new1)
        (if flag == (0 : I64) then cur2 else new2)
        (if flag == (0 : I64) then cur3 else new3)
        (if flag == (0 : I64) then cur4 else new4) :=
  Curve25519Proof.fe_cond_assign_spec h out1 arg1 flag cur0 cur1 cur2 cur3 cur4 new0 new1 new2 new3 new4 hout hcur hnew hflag

private theorem field_fe_cond_select_spec (h : SepHeap) (out1 arg1 arg2 : Ptr) (flag : I64)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : U64)
    (hout : feAlloc h out1)
    (ha : feAt h arg1 a0 a1 a2 a3 a4) (hb : feAt h arg2 b0 b1 b2 b3 b4)
    (hflag : flag = (0 : I64) ∨ flag = (1 : I64)) :
    ∃ h', field_fe_cond_select h out1 arg1 arg2 flag = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1
        (if flag == (0 : I64) then a0 else b0)
        (if flag == (0 : I64) then a1 else b1)
        (if flag == (0 : I64) then a2 else b2)
        (if flag == (0 : I64) then a3 else b3)
        (if flag == (0 : I64) then a4 else b4) :=
  X25519Proof.field_fe_cond_select_spec h out1 arg1 arg2 flag a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hout ha hb hflag

private theorem field_fe_carry_mul_spec (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : U64)
    (hout : feAlloc h out1)
    (ha : feAt h arg1 a0 a1 a2 a3 a4) (hb : feAt h arg2 b0 b1 b2 b3 b4)
    (hla : LooseBound a0 a1 a2 a3 a4) (hlb : LooseBound b0 b1 b2 b3 b4) :
    ∃ h', field_fe_carry_mul h out1 arg1 arg2 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 % p25519 =
          (eval51 a0 a1 a2 a3 a4 * eval51 b0 b1 b2 b3 b4) % p25519 :=
  Curve25519Proof.fe_carry_mul_spec h out1 arg1 arg2 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hout ha hb hla hlb

private theorem field_fe_carry_square_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hla : LooseBound a0 a1 a2 a3 a4) :
    ∃ h', field_fe_carry_square h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 % p25519 =
          (eval51 a0 a1 a2 a3 a4 * eval51 a0 a1 a2 a3 a4) % p25519 :=
  Curve25519Proof.fe_carry_square_spec h out1 arg1 a0 a1 a2 a3 a4 hout ha hla

private theorem field_fe_to_bytes_spec (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hout : bytes32Alloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hta : TightBound a0 a1 a2 a3 a4) :
    ∃ h', field_fe_to_bytes h out1 arg1 = .ok h' ∧ bytes32Alloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ bs : Fin 32 → U8, bytes32At h' out1 bs ∧
        evalBytes32 bs = eval51 a0 a1 a2 a3 a4 % p25519 ∧
        evalBytes32 bs < p25519 :=
  X25519Proof.field_fe_to_bytes_spec h out1 arg1 a0 a1 a2 a3 a4 hout ha hta

private theorem field_fe_from_bytes_spec (h : SepHeap) (stackBase : AllocId) (out1 arg1 : Ptr)
    (bs : Fin 32 → U8)
    (hsf : stackFresh h stackBase 1)
    (hout : feAlloc h out1) (harg : bytes32Alloc h arg1) (hbytes : bytes32At h arg1 bs) :
    ∃ h', field_fe_from_bytes h stackBase out1 arg1 = .ok h' ∧
      feAlloc h' out1 ∧
      stackFresh h' stackBase 1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 = evalBytes32 (maskTopBit32 bs) :=
  X25519Proof.field_fe_from_bytes_spec h stackBase out1 arg1 bs hsf hout harg hbytes

private theorem field_fe_carry_pow2k_spec (h : SepHeap) (out1 arg1 : Ptr) (k : U64)
    (a0 a1 a2 a3 a4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4) (hla : LooseBound a0 a1 a2 a3 a4)
    (hk : 1 ≤ k.toNat) :
    ∃ h', field_fe_carry_pow2k h out1 arg1 k = .ok h' ∧ feAlloc h' out1 ∧
      (∀ id ≠ out1.alloc, h' id = h id) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧ TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 % p25519 = (eval51 a0 a1 a2 a3 a4 ^ (2 ^ k.toNat)) % p25519 :=
  X25519Proof.field_fe_carry_pow2k_spec h out1 arg1 k a0 a1 a2 a3 a4 hout ha hla hk

private theorem field_fe_equal_bytes_spec (h : SepHeap) (stackBase : AllocId) (arg1 arg2 : Ptr)
    (a0 a1 a2 a3 a4 : U64) (bs2 : Fin 32 → U8)
    (hsf : stackFresh h stackBase 1)
    (ha : feAt h arg1 a0 a1 a2 a3 a4) (hta : TightBound a0 a1 a2 a3 a4)
    (hb : bytes32Alloc h arg2) (hbs : bytes32At h arg2 bs2) :
    ∃ ret h', field_fe_equal_bytes h stackBase arg1 arg2 = .ok (ret, h') ∧
      (∀ k, h' k = h k) ∧
      ret = (if eval51 a0 a1 a2 a3 a4 % p25519 = evalBytes32 bs2 then (1 : I64) else (0 : I64)) :=
  X25519Proof.field_fe_equal_bytes_spec h stackBase arg1 arg2 a0 a1 a2 a3 a4 bs2 hsf ha hta hb hbs

private theorem field_fe_is_negative_spec (h : SepHeap) (stackBase : AllocId) (arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hsf : stackFresh h stackBase 1)
    (ha : feAt h arg1 a0 a1 a2 a3 a4) (hta : TightBound a0 a1 a2 a3 a4) :
    ∃ ret h', field_fe_is_negative h stackBase arg1 = .ok (ret, h') ∧
      (∀ k, h' k = h k) ∧
      ret = (if (eval51 a0 a1 a2 a3 a4 % p25519) % 2 = 0 then (0 : I64) else (1 : I64)) :=
  X25519Proof.field_fe_is_negative_spec h stackBase arg1 a0 a1 a2 a3 a4 hsf ha hta

private theorem field_fe_cond_negate_spec (h : SepHeap) (stackBase : AllocId) (out1 arg1 : Ptr) (ctrl : I64)
    (a0 a1 a2 a3 a4 : U64)
    (hsf : stackFresh h stackBase 1)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4) (hta : TightBound a0 a1 a2 a3 a4)
    (hctrl : ctrl = (0 : I64) ∨ ctrl = (1 : I64)) :
    ∃ h', field_fe_cond_negate h stackBase out1 arg1 ctrl = .ok h' ∧
      feAlloc h' out1 ∧
      stackFresh h' stackBase 1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        (if ctrl == (0 : I64) then
          eval51 r0 r1 r2 r3 r4 % p25519 = eval51 a0 a1 a2 a3 a4 % p25519
        else
          (eval51 r0 r1 r2 r3 r4 + eval51 a0 a1 a2 a3 a4) % p25519 = 0) :=
  X25519Proof.field_fe_cond_negate_spec h stackBase out1 arg1 ctrl a0 a1 a2 a3 a4 hsf hout ha hta hctrl

private theorem field_fe_carry_abs_spec (h : SepHeap) (stackBase : AllocId) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hsf : stackFresh h stackBase 1)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4) (hta : TightBound a0 a1 a2 a3 a4) :
    ∃ h', field_fe_carry_abs h stackBase out1 arg1 = .ok h' ∧
      feAlloc h' out1 ∧
      stackFresh h' stackBase 1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧
        TightBound r0 r1 r2 r3 r4 ∧
        (eval51 r0 r1 r2 r3 r4 * eval51 r0 r1 r2 r3 r4) % p25519 =
          (eval51 a0 a1 a2 a3 a4 * eval51 a0 a1 a2 a3 a4) % p25519 ∧
        (eval51 r0 r1 r2 r3 r4 % p25519) % 2 = 0 ∧
        (eval51 a0 a1 a2 a3 a4 % p25519 = 0 → eval51 r0 r1 r2 r3 r4 % p25519 = 0) ∧
        ((eval51 a0 a1 a2 a3 a4 % p25519) % 2 = 0 →
          eval51 r0 r1 r2 r3 r4 % p25519 = eval51 a0 a1 a2 a3 a4 % p25519) := by
  obtain ⟨ctrl, h1, hneg, f1, hctrl_eq⟩ :=
    field_fe_is_negative_spec h stackBase arg1 a0 a1 a2 a3 a4 hsf ha hta
  have hctrl : ctrl = (0 : I64) ∨ ctrl = (1 : I64) := by
    rw [hctrl_eq]; split
    · left; rfl
    · right; rfl
  obtain ⟨h2, hcneg, hout2, hsf2, f2, r0, r1, r2, r3, r4, hrAt, hrTB, hrVal⟩ :=
    field_fe_cond_negate_spec h1 stackBase out1 arg1 ctrl a0 a1 a2 a3 a4
      (stackFresh_of_frame hsf (fun _ _ => f1 _)) (feAlloc_of_frame hout (f1 _))
      (feAt_of_frame ha (f1 _)) hta hctrl
  refine ⟨h2, ?_, hout2, hsf2, fun k hk => (f2 k hk).trans (f1 k),
    r0, r1, r2, r3, r4, hrAt, hrTB, ?_, ?_, ?_, ?_⟩
  · unfold field_fe_carry_abs; simp only [Nat.add_zero, hneg, hcneg, bind_ok_eq]; rfl
  · by_cases h0 : (eval51 a0 a1 a2 a3 a4 % p25519) % 2 = 0
    · have hc0 : (ctrl == (0 : I64)) = true := by rw [hctrl_eq]; simp only [h0, ↓reduceIte]; rfl
      rw [hc0] at hrVal; simp only [↓reduceIte] at hrVal
      exact mod_mul_congr hrVal hrVal
    · have hc1 : (ctrl == (0 : I64)) = false := by rw [hctrl_eq]; simp only [h0, ↓reduceIte]; decide
      rw [hc1] at hrVal; simp only [Bool.false_eq_true, ↓reduceIte] at hrVal
      have hint : ((eval51 r0 r1 r2 r3 r4 : Int) + (eval51 a0 a1 a2 a3 a4 : Int)) % (p25519 : Int) = 0 := by
        rw [← Int.natCast_add, ← Int.natCast_emod, hrVal]; rfl
      apply nat_mod_eq_of_int_mod_eq
      apply int_mod_eq_of_sub_zero
      have hfac : ((eval51 r0 r1 r2 r3 r4 * eval51 r0 r1 r2 r3 r4 : Nat) : Int) -
          ((eval51 a0 a1 a2 a3 a4 * eval51 a0 a1 a2 a3 a4 : Nat) : Int) =
          ((eval51 r0 r1 r2 r3 r4 : Int) - (eval51 a0 a1 a2 a3 a4 : Int)) *
          ((eval51 r0 r1 r2 r3 r4 : Int) + (eval51 a0 a1 a2 a3 a4 : Int)) := by
        simp only [Int.natCast_mul]; grind
      rw [hfac, Int.mul_emod, hint, Int.mul_zero, Int.zero_emod]
  · by_cases h0 : (eval51 a0 a1 a2 a3 a4 % p25519) % 2 = 0
    · have hc0 : (ctrl == (0 : I64)) = true := by rw [hctrl_eq]; simp only [h0, ↓reduceIte]; rfl
      rw [hc0] at hrVal; simp only [↓reduceIte] at hrVal
      rw [hrVal]; exact h0
    · have hc1 : (ctrl == (0 : I64)) = false := by rw [hctrl_eq]; simp only [h0, ↓reduceIte]; decide
      rw [hc1] at hrVal; simp only [Bool.false_eq_true, ↓reduceIte] at hrVal
      have hp := p25519_pos
      have hp_odd : p25519 % 2 = 1 := by decide
      have ha_lt := Nat.mod_lt (eval51 a0 a1 a2 a3 a4) hp
      have hr_lt := Nat.mod_lt (eval51 r0 r1 r2 r3 r4) hp
      have hsum : (eval51 r0 r1 r2 r3 r4 % p25519 + eval51 a0 a1 a2 a3 a4 % p25519) % p25519 = 0 := by
        rw [← Nat.add_mod]; exact hrVal
      have ha_pos : 0 < eval51 a0 a1 a2 a3 a4 % p25519 := by omega
      have hsum_eq : eval51 r0 r1 r2 r3 r4 % p25519 + eval51 a0 a1 a2 a3 a4 % p25519 = p25519 := by
        by_cases hlt : eval51 r0 r1 r2 r3 r4 % p25519 + eval51 a0 a1 a2 a3 a4 % p25519 < p25519
        · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
        · have h2 : eval51 r0 r1 r2 r3 r4 % p25519 + eval51 a0 a1 a2 a3 a4 % p25519 =
              (eval51 r0 r1 r2 r3 r4 % p25519 + eval51 a0 a1 a2 a3 a4 % p25519 - p25519) + p25519 := by omega
          have h3 : (eval51 r0 r1 r2 r3 r4 % p25519 + eval51 a0 a1 a2 a3 a4 % p25519) % p25519 =
              eval51 r0 r1 r2 r3 r4 % p25519 + eval51 a0 a1 a2 a3 a4 % p25519 - p25519 := by
            conv => lhs; rw [h2]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h3] at hsum; omega
      omega
  · intro ha0
    have h0 : (eval51 a0 a1 a2 a3 a4 % p25519) % 2 = 0 := by rw [ha0]
    have hc0 : (ctrl == (0 : I64)) = true := by rw [hctrl_eq]; simp only [h0, ↓reduceIte]; rfl
    rw [hc0] at hrVal; simp only [↓reduceIte] at hrVal
    rw [hrVal, ha0]
  · intro h0
    have hc0 : (ctrl == (0 : I64)) = true := by rw [hctrl_eq]; simp only [h0, ↓reduceIte]; rfl
    rw [hc0] at hrVal; simp only [↓reduceIte] at hrVal
    exact hrVal

/-! ## Fast bridge lemmas for `field_fe_carry_sqrt_ratio_m1` & `field_fe_carry_inv` -/

private theorem field_fe_carry_sqrt_ratio_m1_eq_x25519 :
    Ed25519Captured.field_fe_carry_sqrt_ratio_m1 = X25519Captured.field_fe_carry_sqrt_ratio_m1 := by
  funext h sb out1 arg1 arg2
  have h1 : Ed25519Captured.field_fe_carry_mul = X25519Captured.field_fe_carry_mul := rfl
  have h2 : Ed25519Captured.field_fe_carry_pow2k = X25519Captured.field_fe_carry_pow2k := rfl
  have h3 : Ed25519Captured.field_fe_carry_square = X25519Captured.field_fe_carry_square := rfl
  have h4 : Ed25519Captured.field_fe_to_bytes = X25519Captured.field_fe_to_bytes := rfl
  have h5 : Ed25519Captured.field_fe_carry = X25519Captured.field_fe_carry := rfl
  have h6 : Ed25519Captured.field_fe_carry_opp = X25519Captured.field_fe_carry_opp := rfl
  have h7 : Ed25519Captured.field_fe_equal_bytes = X25519Captured.field_fe_equal_bytes := rfl
  have h8 : Ed25519Captured.field_fe_cond_assign = X25519Captured.field_fe_cond_assign := rfl
  have h9 : Ed25519Captured.field_fe_carry_abs = X25519Captured.field_fe_carry_abs := rfl
  have h10 : Ed25519Captured.field_fe_relax_cast = X25519Captured.field_fe_relax_cast := rfl
  unfold Ed25519Captured.field_fe_carry_sqrt_ratio_m1 X25519Captured.field_fe_carry_sqrt_ratio_m1
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem field_fe_carry_inv_eq_x25519 :
    Ed25519Captured.field_fe_carry_inv = X25519Captured.field_fe_carry_inv := by
  funext h sb out1 arg1
  have h1 : Ed25519Captured.field_fe_carry_square = X25519Captured.field_fe_carry_square := rfl
  have h2 : Ed25519Captured.field_fe_carry_mul = X25519Captured.field_fe_carry_mul := rfl
  have h3 : Ed25519Captured.field_fe_relax_cast = X25519Captured.field_fe_relax_cast := rfl
  unfold Ed25519Captured.field_fe_carry_inv X25519Captured.field_fe_carry_inv
  rw [h1, h2, h3, field_fe_carry_sqrt_ratio_m1_eq_x25519]

theorem field_fe_carry_inv_spec (h : SepHeap) (stackBase : AllocId) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 : U64)
    (hsf : stackFresh h stackBase 9)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4) (hla : LooseBound a0 a1 a2 a3 a4) :
    ∃ h', field_fe_carry_inv h stackBase out1 arg1 = .ok h' ∧
      feAlloc h' out1 ∧
      stackFresh h' stackBase 9 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧ TightBound r0 r1 r2 r3 r4 ∧
        (eval51 a0 a1 a2 a3 a4 % p25519 = 0 → eval51 r0 r1 r2 r3 r4 % p25519 = 0) ∧
        (eulerNonZeroP25519 (eval51 a0 a1 a2 a3 a4) →
          (eval51 r0 r1 r2 r3 r4 * eval51 a0 a1 a2 a3 a4) % p25519 = 1 ∧
          eval51 r0 r1 r2 r3 r4 % p25519 = (eval51 a0 a1 a2 a3 a4 ^ (p25519 - 2)) % p25519) := by
  rw [field_fe_carry_inv_eq_x25519]
  exact X25519Proof.field_fe_carry_inv_spec h stackBase out1 arg1 a0 a1 a2 a3 a4 hsf hout ha hla

/-! ## New `field_curve25519` procedures used by `_edwards25519` -/

theorem field_fe_carry_add_spec (h : SepHeap) (out1 arg1 arg2 : Ptr) (a b : Nat)
    (hout : feAlloc h out1) (ha : feTightVal h arg1 a) (hb : feTightVal h arg2 b) :
    ∃ h', field_fe_carry_add h out1 arg1 arg2 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r : Nat, feTightVal h' out1 r ∧ r % p25519 = (a + b) % p25519 := by
  rcases ha with ⟨a0, a1, a2, a3, a4, haAt, haTB, rfl⟩
  rcases hb with ⟨b0, b1, b2, b3, b4, hbAt, hbTB, rfl⟩
  obtain ⟨h1, hadd, hout1, hfr1, m0, m1, m2, m3, m4, hmAt, hmLB, hmVal⟩ :=
    field_fe_add_spec h out1 arg1 arg2 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hout haAt hbAt haTB hbTB
  obtain ⟨h2, hcar, hout2, hfr2, r0, r1, r2, r3, r4, hrAt, hrTB, hrVal⟩ :=
    field_fe_carry_spec h1 out1 out1 m0 m1 m2 m3 m4 hout1 hmAt hmLB
  refine ⟨h2, ?_, hout2, fun k hk => (hfr2 k hk).trans (hfr1 k hk),
    eval51 r0 r1 r2 r3 r4, ⟨r0, r1, r2, r3, r4, hrAt, hrTB, rfl⟩, ?_⟩
  · unfold field_fe_carry_add field_fe_relax_cast
    simp only [pure_bind_eq, hadd, hcar, bind_ok_eq]; rfl
  · rw [hrVal, hmVal]

theorem field_fe_carry_sub_spec (h : SepHeap) (out1 arg1 arg2 : Ptr) (a b : Nat)
    (hout : feAlloc h out1) (ha : feTightVal h arg1 a) (hb : feTightVal h arg2 b) :
    ∃ h', field_fe_carry_sub h out1 arg1 arg2 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      ∃ r : Nat, feTightVal h' out1 r ∧ r % p25519 = modSubP a b := by
  rcases ha with ⟨a0, a1, a2, a3, a4, haAt, haTB, rfl⟩
  rcases hb with ⟨b0, b1, b2, b3, b4, hbAt, hbTB, rfl⟩
  obtain ⟨h1, hsub, hout1, hfr1, m0, m1, m2, m3, m4, hmAt, hmLB, hmVal⟩ :=
    field_fe_sub_spec h out1 arg1 arg2 a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 hout haAt hbAt haTB hbTB
  obtain ⟨h2, hcar, hout2, hfr2, r0, r1, r2, r3, r4, hrAt, hrTB, hrVal⟩ :=
    field_fe_carry_spec h1 out1 out1 m0 m1 m2 m3 m4 hout1 hmAt hmLB
  refine ⟨h2, ?_, hout2, fun k hk => (hfr2 k hk).trans (hfr1 k hk),
    eval51 r0 r1 r2 r3 r4, ⟨r0, r1, r2, r3, r4, hrAt, hrTB, rfl⟩, ?_⟩
  · unfold field_fe_carry_sub field_fe_relax_cast
    simp only [pure_bind_eq, hsub, hcar, bind_ok_eq]; rfl
  · rw [hrVal]; exact mod_eq_of_add_eq hmVal

private theorem u8_or_eq_zero_iff (x y : U8) : (x ||| y) = (0 : U8) ↔ x = (0 : U8) ∧ y = (0 : U8) := by
  constructor
  · intro h
    have hbit : ∀ i : Nat, (x ||| y).toNat.testBit i = false := fun i => by rw [h]; simp
    have hx : x.toNat = 0 := Nat.eq_of_testBit_eq fun i => by
      have hi := hbit i; rw [UInt8.toNat_or, Nat.testBit_or] at hi
      cases hx' : x.toNat.testBit i <;> simp_all
    have hy : y.toNat = 0 := Nat.eq_of_testBit_eq fun i => by
      have hi := hbit i; rw [UInt8.toNat_or, Nat.testBit_or] at hi
      cases hy' : y.toNat.testBit i <;> simp_all
    exact ⟨UInt8.toNat_inj.mp hx, UInt8.toNat_inj.mp hy⟩
  · rintro ⟨rfl, rfl⟩; decide

private theorem u8_xor_eq_zero_iff (x y : U8) : (x ^^^ y) = (0 : U8) ↔ x = y := by
  constructor
  · intro h
    have hbit : ∀ i : Nat, (x ^^^ y).toNat.testBit i = false := fun i => by rw [h]; simp
    have heq : x.toNat = y.toNat := Nat.eq_of_testBit_eq fun i => by
      have hi := hbit i; rw [UInt8.toNat_xor, Nat.testBit_xor] at hi
      cases hx : x.toNat.testBit i <;> cases hy : y.toNat.testBit i <;> simp_all
    exact UInt8.toNat_inj.mp heq
  · rintro rfl
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_xor, Nat.xor_self]; rfl

private theorem compareBytesCTAux_eq_zero_iff (b1 b2 : Block) (o1 o2 n : Nat)
    (h1 : o1 + n ≤ b1.size) (h2 : o2 + n ≤ b2.size) (k : Nat) (hk : k ≤ n) (acc : U8) :
    compareBytesCTAux b1 b2 o1 o2 h1 h2 k hk acc = (0 : U8) ↔
      acc = (0 : U8) ∧ ∀ j : Nat, (hj1 : n - k ≤ j) → (hj2 : j < n) →
        b1[o1 + j]'(by omega) = b2[o2 + j]'(by omega) := by
  induction k generalizing acc with
  | zero =>
    unfold compareBytesCTAux
    exact ⟨fun h => ⟨h, fun _ hj1 hj2 => by omega⟩, fun h => h.1⟩
  | succ m ih =>
    unfold compareBytesCTAux
    rw [ih (by omega), u8_or_eq_zero_iff, u8_xor_eq_zero_iff]
    constructor
    · rintro ⟨⟨ha, hcur⟩, hrest⟩
      refine ⟨ha, fun j hj1 hj2 => ?_⟩
      by_cases heq : j = n - (m + 1)
      · subst heq; exact hcur
      · exact hrest j (by omega) hj2
    · rintro ⟨ha, hall⟩
      exact ⟨⟨ha, hall (n - (m + 1)) (by omega) (by omega)⟩, fun j hj1 hj2 => hall j (by omega) hj2⟩

private theorem compareBytesCT_32_spec {h : SepHeap} {p1 p2 : Ptr} {bs1 bs2 : Fin 32 → U8}
    (ha1 : bytes32Alloc h p1) (ha2 : bytes32Alloc h p2)
    (hb1 : bytes32At h p1 bs1) (hb2 : bytes32At h p2 bs2) :
    compareBytesCT h p1 p2 32 =
      .ok (if (∀ i : Fin 32, bs1 i = bs2 i) then (1 : I64) else (0 : I64)) := by
  rcases ha1 with ⟨ho1, b1, hl1, hs1⟩
  rcases ha2 with ⟨ho2, b2, hl2, hs2⟩
  have hbyte : ∀ (p : Ptr) (b : Block) (bs : Fin 32 → U8),
      p.offset = 0 → h p.alloc = some b → (hs : 32 ≤ b.size) → bytes32At h p bs →
      ∀ (j : Nat) (hj : j < 32), b[j]'(by omega) = bs ⟨j, hj⟩ := by
    intro p b bs ho hl hs hbt j hj
    have hji : (Int64.ofInt (j : Int)).toInt = (j : Int) := int64_toInt_ofInt_of_range (by omega) (by omega)
    have hrb := hbt ⟨j, hj⟩
    unfold readArrByte at hrb
    have hc : ¬ ((Int64.ofInt (j : Int)).toInt < 0 || (Int64.ofInt (j : Int)).toInt ≥ (32 : Nat)) := by
      rw [hji]; simp; omega
    rw [ite_eq_right (fun htr => False.elim (hc htr)), ptrAdd_zero_nat p ho j (by omega), bind_ok_eq] at hrb
    unfold readByte at hrb
    simp only [hl, hji] at hrb
    have hn : ¬ ((j : Int) < 0) := by omega
    have hnat : (j : Int).toNat = j := rfl
    have hlt : j < b.size := by omega
    simp only [hn, ↓reduceIte, hnat, hlt, ↓reduceDIte, Result.ok.injEq] at hrb
    exact hrb
  have heq1 := hbyte p1 b1 bs1 ho1 hl1 hs1 hb1
  have heq2 := hbyte p2 b2 bs2 ho2 hl2 hs2 hb2
  cases p1 with | mk a1 o1 =>
  cases p2 with | mk a2 o2 =>
  dsimp only at ho1 ho2 hl1 hl2 hb1 hb2 heq1 heq2
  subst ho1 ho2
  unfold compareBytesCT
  rw [hl1, hl2]
  dsimp only
  have hneg : ¬ ((decide ((0 : I64).toInt < 0) || decide ((0 : I64).toInt < 0)) = true) := by decide
  have hon : (0 : I64).toInt.toNat = 0 := by decide
  have hbnds : (0 : I64).toInt.toNat + 32 ≤ b1.size ∧ (0 : I64).toInt.toNat + 32 ≤ b2.size := by
    rw [hon]; omega
  rw [ite_eq_right (fun h => False.elim (hneg h)), dite_eq_left_of_eq_true (eq_true hbnds)]
  have hiff := compareBytesCTAux_eq_zero_iff b1 b2 (0 : I64).toInt.toNat (0 : I64).toInt.toNat 32
    hbnds.1 hbnds.2 32 (Nat.le_refl 32) (0 : U8)
  apply congrArg Result.ok
  by_cases hall : ∀ i : Fin 32, bs1 i = bs2 i
  · simp only [hall]
    have hz : compareBytesCTAux b1 b2 (0 : I64).toInt.toNat (0 : I64).toInt.toNat
        hbnds.1 hbnds.2 32 (Nat.le_refl 32) (0 : U8) = (0 : U8) := by
      apply hiff.mpr
      refine ⟨rfl, fun j _ hj2 => ?_⟩
      have he1 := heq1 j hj2
      have he2 := heq2 j hj2
      have hidx : (0 : I64).toInt.toNat + j = j := by rw [hon, Nat.zero_add]
      simp only [hidx]
      rw [he1, he2]; exact hall ⟨j, hj2⟩
    rw [hz]; rfl
  · simp only [hall, ↓reduceIte]
    have hnz : compareBytesCTAux b1 b2 (0 : I64).toInt.toNat (0 : I64).toInt.toNat
        hbnds.1 hbnds.2 32 (Nat.le_refl 32) (0 : U8) ≠ (0 : U8) := by
      intro hz; apply hall; intro ⟨j, hj⟩
      have h' := (hiff.mp hz).2 j (by omega) hj
      have hidx : (0 : I64).toInt.toNat + j = j := by rw [hon, Nat.zero_add]
      simp only [hidx] at h'
      rw [heq1 j hj, heq2 j hj] at h'; exact h'
    have hb : (compareBytesCTAux b1 b2 (0 : I64).toInt.toNat (0 : I64).toInt.toNat
        hbnds.1 hbnds.2 32 (Nat.le_refl 32) (0 : U8) == (0 : U8)) = false :=
      beq_false_of_ne hnz
    rw [hb]; rfl

private theorem evalBytes32Aux_eq_of_eq (bs1 bs2 : Fin 32 → U8) (k : Nat)
    (h : ∀ i : Fin 32, i.val < k → bs1 i = bs2 i) :
    evalBytes32Aux bs1 k = evalBytes32Aux bs2 k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    unfold evalBytes32Aux
    by_cases hm : m < 32
    · simp only [hm, ↓reduceDIte]
      rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h ⟨m, hm⟩ (Nat.lt_succ_self m)]
    · simp only [hm, ↓reduceDIte]
      exact ih (fun i hi => h i (Nat.lt_succ_of_lt hi))

private theorem evalBytes32Aux_lt (bs : Fin 32 → U8) (k : Nat) (hk : k ≤ 32) :
    evalBytes32Aux bs k < 2 ^ (8 * k) := by
  induction k with
  | zero => unfold evalBytes32Aux; decide
  | succ m ih =>
    unfold evalBytes32Aux
    have hm : m < 32 := by omega
    simp only [hm, ↓reduceDIte]
    have h1 := ih (by omega)
    have h2 : (bs ⟨m, hm⟩).toNat < 256 := (bs ⟨m, hm⟩).toNat_lt
    have hpow : 2 ^ (8 * (m + 1)) = 2 ^ (8 * m) * 256 := by
      rw [Nat.mul_succ, Nat.pow_add]
    rw [hpow]
    have h3 : (bs ⟨m, hm⟩).toNat * 2 ^ (8 * m) + 2 ^ (8 * m) = ((bs ⟨m, hm⟩).toNat + 1) * 2 ^ (8 * m) := by
      rw [Nat.add_mul, Nat.one_mul]
    have h4 : ((bs ⟨m, hm⟩).toNat + 1) * 2 ^ (8 * m) ≤ 256 * 2 ^ (8 * m) :=
      Nat.mul_le_mul_right _ h2
    rw [Nat.mul_comm 256] at h4
    omega

private theorem bytes32_eq_of_evalBytes32_eq {bs1 bs2 : Fin 32 → U8}
    (heq : evalBytes32 bs1 = evalBytes32 bs2) : ∀ i : Fin 32, bs1 i = bs2 i := by
  have haux : ∀ k : Nat, (hk : k ≤ 32) → evalBytes32Aux bs1 k = evalBytes32Aux bs2 k →
      ∀ j : Nat, (hj : j < k) → bs1 ⟨j, by omega⟩ = bs2 ⟨j, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _ _ j hj; omega
    | succ m ih =>
      intro hle he j hj
      have hm : m < 32 := by omega
      unfold evalBytes32Aux at he
      simp only [hm, ↓reduceDIte] at he
      have hl1 := evalBytes32Aux_lt bs1 m (by omega)
      have hl2 := evalBytes32Aux_lt bs2 m (by omega)
      have hdiv1 : (evalBytes32Aux bs1 m + (bs1 ⟨m, hm⟩).toNat * 2 ^ (8 * m)) / 2 ^ (8 * m) = (bs1 ⟨m, hm⟩).toNat := by
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl1, Nat.zero_add]
      have hdiv2 : (evalBytes32Aux bs2 m + (bs2 ⟨m, hm⟩).toNat * 2 ^ (8 * m)) / 2 ^ (8 * m) = (bs2 ⟨m, hm⟩).toNat := by
        rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hl2, Nat.zero_add]
      have hbm : bs1 ⟨m, hm⟩ = bs2 ⟨m, hm⟩ := UInt8.toNat_inj.mp (by rw [← hdiv1, ← hdiv2, he])
      have hlow : evalBytes32Aux bs1 m = evalBytes32Aux bs2 m := by
        have h' := he; rw [hbm] at h'; exact Nat.add_right_cancel h'
      by_cases hjm : j = m
      · subst hjm; exact hbm
      · exact ih (by omega) hlow j (by omega)
  intro ⟨j, hj⟩
  exact haux 32 (Nat.le_refl 32) heq j hj

theorem field_fe_equal_spec (h : SepHeap) (stackBase : AllocId) (arg1 arg2 : Ptr) (a b : Nat)
    (hsf : stackFresh h stackBase 2)
    (ha : feTightVal h arg1 a) (hb : feTightVal h arg2 b) :
    ∃ ret h', field_fe_equal h stackBase arg1 arg2 = .ok (ret, h') ∧
      (∀ k, h' k = h k) ∧
      ret = (if a % p25519 = b % p25519 then (1 : I64) else (0 : I64)) := by
  rcases ha with ⟨a0, a1, a2, a3, a4, haAt, haTB, rfl⟩
  rcases hb with ⟨b0, b1, b2, b3, b4, hbAt, hbTB, rfl⟩
  have hn0 := hsf 0 (by decide)
  have hn1 := hsf 1 (by decide)
  have hne_a0 := feAt_ne_of_none haAt hn0
  have hne_a1 := feAt_ne_of_none haAt hn1
  have hne_b0 := feAt_ne_of_none hbAt hn0
  have hne_b1 := feAt_ne_of_none hbAt hn1
  have h01 : stackBase + 0 ≠ stackBase + 1 := Nat.ne_of_lt (Nat.lt_succ_self _)
  obtain ⟨h1, hall0, ⟨blk0, hl0, hsz0⟩, f1⟩ := allocBlock_spec (sz := 32) hn0
  obtain ⟨h2, hall1, ⟨blk1, hl1, hsz1⟩, f2⟩ := allocBlock_spec (h := h1) (id := stackBase + 1) (sz := 32)
    (by rw [f1 _ h01.symm]; exact hn1)
  let t1 : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  let t2 : Ptr := { alloc := stackBase + 1, offset := (0 : I64) }
  have ht1A2 : bytes32Alloc h2 t1 := bytes32Alloc_of_frame ⟨rfl, blk0, hl0, Nat.le_of_eq hsz0.symm⟩ (f2 _ h01)
  have ht2A2 : bytes32Alloc h2 t2 := ⟨rfl, blk1, hl1, Nat.le_of_eq hsz1.symm⟩
  have ha2 := feAt_of_frame (feAt_of_frame haAt (f1 _ hne_a0)) (f2 _ hne_a1)
  have hb2 := feAt_of_frame (feAt_of_frame hbAt (f1 _ hne_b0)) (f2 _ hne_b1)
  obtain ⟨h3, htb1, ht1A3, f3, bs1, hbs1_3, hev1, _⟩ :=
    field_fe_to_bytes_spec h2 t1 arg1 a0 a1 a2 a3 a4 ht1A2 ha2 haTB
  have ht2A3 := bytes32Alloc_of_frame ht2A2 (f3 _ h01.symm)
  have hb3 := feAt_of_frame hb2 (f3 _ hne_b0)
  obtain ⟨h4, htb2, ht2A4, f4, bs2, hbs2_4, hev2, _⟩ :=
    field_fe_to_bytes_spec h3 t2 arg2 b0 b1 b2 b3 b4 ht2A3 hb3 hbTB
  have ht1A4 := bytes32Alloc_of_frame ht1A3 (f4 _ h01)
  have hbs1_4 := bytes32At_of_frame hbs1_3 (f4 _ h01)
  have hcmp := compareBytesCT_32_spec ht1A4 ht2A4 hbs1_4 hbs2_4
  obtain ⟨h5, hz1, ⟨blk5, hl5, _⟩, f5⟩ := zeroBytes_spec (p := t1) (n := 32) rfl ht1A4.2
  have ht2A5 := bytes32Alloc_of_frame ht2A4 (f5 _ h01.symm)
  obtain ⟨h6, hz2, ⟨blk6, hl6, _⟩, f6⟩ := zeroBytes_spec (p := t2) (n := 32) rfl ht2A5.2
  obtain ⟨h7, hfr1, hnone7, f7⟩ := freeBlock_spec (h := h6) (id := stackBase + 1) ⟨blk6, hl6⟩
  have hl5_7 : h7 (stackBase + 0) = some blk5 := by rw [f7 _ h01, f6 _ h01]; exact hl5
  obtain ⟨h8, hfr0, hnone8, f8⟩ := freeBlock_spec (h := h7) (id := stackBase + 0) ⟨blk5, hl5_7⟩
  have hiff : (∀ i : Fin 32, bs1 i = bs2 i) ↔
      eval51 a0 a1 a2 a3 a4 % p25519 = eval51 b0 b1 b2 b3 b4 % p25519 := by
    rw [← hev1, ← hev2]
    exact ⟨fun hall => evalBytes32Aux_eq_of_eq bs1 bs2 32 (fun i _ => hall i),
           bytes32_eq_of_evalBytes32_eq⟩
  refine ⟨if (∀ i : Fin 32, bs1 i = bs2 i) then (1 : I64) else (0 : I64), h8, ?_, ?_, ?_⟩
  · unfold field_fe_equal
    dsimp only [t1, t2] at htb1 htb2 hcmp hz1 hz2
    simp only [hall0, hall1, htb1, htb2, hcmp, hz1, hz2, hfr1, hfr0, bind_ok_eq]; rfl
  · intro k
    by_cases hk0 : k = stackBase + 0
    · rw [hk0, hnone8, hn0]
    · by_cases hk1 : k = stackBase + 1
      · rw [hk1, f8 _ h01.symm, hnone7, hn1]
      · rw [f8 k hk0, f7 k hk1, f6 k hk1, f5 k hk0, f4 k hk1, f3 k hk0, f2 k hk1, f1 k hk0]
  · simp only [hiff]

/-! ## Pure Edwards25519 Constants & Twisted Edwards Group Law -/

theorem ed25519_constants_spec :
    (121666 * ed25519D + 121665) % p25519 = 0 ∧
    eval51 (929955233495203 : U64) (466365720129213 : U64) (1662059464998953 : U64)
      (2033849074728123 : U64) (1442794654840575 : U64) = ed25519D ∧
    eval51 (1859910466990425 : U64) (932731440258426 : U64) (1072319116312658 : U64)
      (1815898335770999 : U64) (633789495995903 : U64) = ed25519D2 ∧
    eval51 (2251799813685228 : U64) (2251799813685247 : U64) (2251799813685247 : U64)
      (2251799813685247 : U64) (2251799813685247 : U64) = ed25519A ∧
    (5 * basepointY) % p25519 = 4 ∧
    OnEdwardsCurve basepointX basepointY ∧
    ValidExtPt extIdentity ∧
    ValidExtPt extBasepoint ∧
    rfc8032Encodes rfc8032BasepointBytes basepointX basepointY ∧
    rfc8032Encodes rfc8032IdentityBytes 0 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by unfold OnEdwardsCurve; decide,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by unfold OnEdwardsCurve; decide, rfl, rfl⟩,
    ⟨by decide, by decide, by unfold OnEdwardsCurve; decide, rfl, rfl⟩⟩

theorem extAdd_preserves_extended_rel (P Q : ExtPt) :
    ((extAdd P Q).X * (extAdd P Q).Y) % p25519 =
      ((extAdd P Q).T * (extAdd P Q).Z) % p25519 := by
  unfold extAdd; dsimp only
  let A := modSubP P.Y P.X * modSubP Q.Y Q.X % p25519
  let B := (P.Y + P.X) % p25519 * ((Q.Y + Q.X) % p25519) % p25519
  let C := P.T * (ed25519D2 * Q.T % p25519) % p25519
  let D := P.Z * (2 * Q.Z % p25519) % p25519
  let E := modSubP B A
  let F := modSubP D C
  let G := (D + C) % p25519
  let H := (B + A) % p25519
  change (E * F % p25519 * (G * H % p25519)) % p25519 =
    (E * H % p25519 * (F * G % p25519)) % p25519
  calc (E * F % p25519 * (G * H % p25519)) % p25519
      = ((E * F) * (G * H)) % p25519 := by rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((E * H) * (F * G)) % p25519 := by
      congr 1; rw [Nat.mul_assoc E F, Nat.mul_comm G H, ← Nat.mul_assoc F H, Nat.mul_comm F H, Nat.mul_assoc H F, ← Nat.mul_assoc E H]
    _ = (E * H % p25519 * (F * G % p25519)) % p25519 :=
      (by rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod] :
        (E * H % p25519 * (F * G % p25519)) % p25519 = ((E * H) * (F * G)) % p25519).symm

theorem extAdd_affine_law (P Q : ExtPt) :
    let R := extAdd P Q
    (R.X * (P.Z * Q.Z + ed25519D * (P.T * Q.T))) % p25519 =
      (R.Z * (P.X * Q.Y + P.Y * Q.X)) % p25519 ∧
    (R.Y * (P.Z * Q.Z)) % p25519 =
      (R.Y * (ed25519D * (P.T * Q.T)) + R.Z * (P.Y * Q.Y + P.X * Q.X)) % p25519 := by
  dsimp only [extAdd]
  let x1 : Int := P.X; let y1 : Int := P.Y; let z1 : Int := P.Z; let t1' : Int := P.T
  let x2 : Int := Q.X; let y2 : Int := Q.Y; let z2 : Int := Q.Z; let t2' : Int := Q.T
  let d : Int := ed25519D
  have hd2 : ((ed25519D2 : Nat) : Int) % (p25519 : Int) = (2 * d) % (p25519 : Int) := by
    have : ed25519D2 = (2 * ed25519D) % p25519 := rfl
    rw [this, imod_natMod]; rfl
  let A := modSubP P.Y P.X * modSubP Q.Y Q.X % p25519
  let B := (P.Y + P.X) % p25519 * ((Q.Y + Q.X) % p25519) % p25519
  let C := P.T * (ed25519D2 * Q.T % p25519) % p25519
  let D := P.Z * (2 * Q.Z % p25519) % p25519
  let E := modSubP B A
  let F := modSubP D C
  let G := (D + C) % p25519
  let H := (B + A) % p25519
  have hA : (A : Int) % p25519 = ((y1 - x1) * (y2 - x2)) % p25519 := by
    dsimp only [A]; rw [imod_natMod, Int.natCast_mul]
    exact imod_mul (modSubP_int P.Y P.X) (modSubP_int Q.Y Q.X)
  have hB : (B : Int) % p25519 = ((y1 + x1) * (y2 + x2)) % p25519 := by
    dsimp only [B]; rw [imod_natMod, Int.natCast_mul]
    exact imod_mul (by rw [imod_natMod]; rfl) (by rw [imod_natMod]; rfl)
  have hC : (C : Int) % p25519 = (2 * d * (t1' * t2')) % p25519 := by
    dsimp only [C]; rw [imod_natMod, Int.natCast_mul]
    have hc2 : ((ed25519D2 * Q.T % p25519 : Nat) : Int) % p25519 = (2 * d * t2') % p25519 := by
      rw [imod_natMod, Int.natCast_mul]; exact imod_mul hd2 rfl
    rw [imod_mul rfl hc2]; congr 1; grind
  have hD : (D : Int) % p25519 = (2 * (z1 * z2)) % p25519 := by
    dsimp only [D]; rw [imod_natMod, Int.natCast_mul]
    have hd' : ((2 * Q.Z % p25519 : Nat) : Int) % p25519 = (2 * z2) % p25519 := by
      rw [imod_natMod]; rfl
    rw [imod_mul rfl hd']; congr 1; grind
  have hE : (E : Int) % p25519 = (2 * (x1 * y2 + y1 * x2)) % p25519 := by
    dsimp only [E]; rw [modSubP_int, imod_sub hB hA]; congr 1; grind
  have hH : (H : Int) % p25519 = (2 * (y1 * y2 + x1 * x2)) % p25519 := by
    dsimp only [H]; rw [imod_natMod, Int.natCast_add, imod_add hB hA]; congr 1; grind
  have hF : (F : Int) % p25519 = (2 * (z1 * z2 - d * (t1' * t2'))) % p25519 := by
    dsimp only [F]; rw [modSubP_int, imod_sub hD hC]; congr 1; grind
  have hG : (G : Int) % p25519 = (2 * (z1 * z2 + d * (t1' * t2'))) % p25519 := by
    dsimp only [G]; rw [imod_natMod, Int.natCast_add, imod_add hD hC]; congr 1; grind
  have hX : ((E * F % p25519 : Nat) : Int) % p25519 = ((E : Int) * (F : Int)) % p25519 := by
    rw [imod_natMod, Int.natCast_mul]
  have hY : ((G * H % p25519 : Nat) : Int) % p25519 = ((G : Int) * (H : Int)) % p25519 := by
    rw [imod_natMod, Int.natCast_mul]
  have hZ : ((F * G % p25519 : Nat) : Int) % p25519 = ((F : Int) * (G : Int)) % p25519 := by
    rw [imod_natMod, Int.natCast_mul]
  constructor
  · apply nat_mod_eq_of_int_mod_eq
    apply int_mod_eq_of_sub_zero
    apply int_mod_zero_of_mul_two
    have hl : (2 * ((E * F % p25519 * (P.Z * Q.Z + ed25519D * (P.T * Q.T)) : Nat) : Int)) % p25519 =
        ((E : Int) * (F : Int) * (G : Int)) % p25519 := by
      have hre : 2 * ((E * F % p25519 * (P.Z * Q.Z + ed25519D * (P.T * Q.T)) : Nat) : Int) =
          ((E * F % p25519 : Nat) : Int) * (2 * (z1 * z2 + d * (t1' * t2'))) := by
        simp only [Int.natCast_mul, Int.natCast_add]; grind
      rw [hre]; exact imod_mul hX hG.symm
    have hr : (2 * ((F * G % p25519 * (P.X * Q.Y + P.Y * Q.X) : Nat) : Int)) % p25519 =
        ((F : Int) * (G : Int) * (E : Int)) % p25519 := by
      have hre : 2 * ((F * G % p25519 * (P.X * Q.Y + P.Y * Q.X) : Nat) : Int) =
          ((F * G % p25519 : Nat) : Int) * (2 * (x1 * y2 + y1 * x2)) := by
        simp only [Int.natCast_mul, Int.natCast_add]; grind
      rw [hre]; exact imod_mul hZ hE.symm
    rw [Int.mul_sub, imod_sub hl hr]
    have h0 : (E : Int) * (F : Int) * (G : Int) - (F : Int) * (G : Int) * (E : Int) = 0 := by grind
    rw [h0]; rfl
  · apply nat_mod_eq_of_int_mod_eq
    apply int_mod_eq_of_sub_zero
    apply int_mod_zero_of_mul_two
    have h1 : 2 * (((G * H % p25519 * (P.Z * Q.Z) : Nat) : Int) -
        ((G * H % p25519 * (ed25519D * (P.T * Q.T)) + F * G % p25519 * (P.Y * Q.Y + P.X * Q.X) : Nat) : Int)) =
        ((G * H % p25519 : Nat) : Int) * (2 * (z1 * z2 - d * (t1' * t2'))) -
        ((F * G % p25519 : Nat) : Int) * (2 * (y1 * y2 + x1 * x2)) := by
      simp only [Int.natCast_mul, Int.natCast_add]; grind
    rw [h1, imod_sub (imod_mul hY hF.symm) (imod_mul hZ hH.symm)]
    have h0 : (G : Int) * (H : Int) * (F : Int) - (F : Int) * (G : Int) * (H : Int) = 0 := by grind
    rw [h0]; rfl

theorem extDouble_preserves_extended_rel (P : ExtPt) :
    ((extDouble P).X * (extDouble P).Y) % p25519 =
      ((extDouble P).T * (extDouble P).Z) % p25519 := by
  unfold extDouble; dsimp only
  let A := P.X * P.X % p25519
  let B := P.Y * P.Y % p25519
  let C := 2 * (P.Z * P.Z % p25519) % p25519
  let D := ed25519A * A % p25519
  let E := modSubP (modSubP ((P.X + P.Y) % p25519 * ((P.X + P.Y) % p25519) % p25519) A) B
  let G := (D + B) % p25519
  let F := modSubP G C
  let H := modSubP D B
  change (E * F % p25519 * (G * H % p25519)) % p25519 =
    (E * H % p25519 * (F * G % p25519)) % p25519
  calc (E * F % p25519 * (G * H % p25519)) % p25519
      = ((E * F) * (G * H)) % p25519 := by rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = ((E * H) * (F * G)) % p25519 := by
      congr 1; rw [Nat.mul_assoc E F, Nat.mul_comm G H, ← Nat.mul_assoc F H, Nat.mul_comm F H, Nat.mul_assoc H F, ← Nat.mul_assoc E H]
    _ = (E * H % p25519 * (F * G % p25519)) % p25519 :=
      (by rw [Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod] :
        (E * H % p25519 * (F * G % p25519)) % p25519 = ((E * H) * (F * G)) % p25519).symm

theorem extDouble_eq_add_self (P : ExtPt) (hv : ValidExtPt P) :
    extEq (extDouble P) (extAdd P P) := by
  rcases hv with ⟨_, _, hcurve⟩
  unfold extEq extDouble extAdd; dsimp only
  let x : Int := P.X; let y : Int := P.Y; let z : Int := P.Z; let t : Int := P.T
  let d : Int := ed25519D
  have ha_neg1 : ((ed25519A : Nat) : Int) % (p25519 : Int) = (-1 : Int) % (p25519 : Int) := by decide
  have hd2 : ((ed25519D2 : Nat) : Int) % (p25519 : Int) = (2 * d) % (p25519 : Int) := by
    have : ed25519D2 = (2 * ed25519D) % p25519 := rfl
    rw [this, imod_natMod]; rfl
  have hcurv : (y * y) % (p25519 : Int) = (z * z + x * x + d * (t * t)) % (p25519 : Int) := by
    have h := congrArg (fun n : Nat => (n : Int)) hcurve
    rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul] at h
    rw [h, Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    exact imod_add rfl (imod_mul rfl (by rw [imod_natMod, Int.natCast_mul]))
  let Ad := P.X * P.X % p25519
  let Bd := P.Y * P.Y % p25519
  let Cd := 2 * (P.Z * P.Z % p25519) % p25519
  let Dd := ed25519A * Ad % p25519
  let Ed := modSubP (modSubP ((P.X + P.Y) % p25519 * ((P.X + P.Y) % p25519) % p25519) Ad) Bd
  let Gd := (Dd + Bd) % p25519
  let Fd := modSubP Gd Cd
  let Hd := modSubP Dd Bd
  have hAd : (Ad : Int) % p25519 = (x * x) % p25519 := by dsimp only [Ad]; rw [imod_natMod, Int.natCast_mul]
  have hBd : (Bd : Int) % p25519 = (y * y) % p25519 := by dsimp only [Bd]; rw [imod_natMod, Int.natCast_mul]
  have hCd : (Cd : Int) % p25519 = (2 * (z * z)) % p25519 := by
    dsimp only [Cd]; rw [imod_natMod, Int.natCast_mul]
    exact imod_mul rfl (by rw [imod_natMod, Int.natCast_mul])
  have hDd : (Dd : Int) % p25519 = (-(x * x)) % p25519 := by
    dsimp only [Dd]; rw [imod_natMod, Int.natCast_mul, imod_mul ha_neg1 hAd]; congr 1; grind
  have hEd : (Ed : Int) % p25519 = (2 * (x * y)) % p25519 := by
    dsimp only [Ed]
    have hsq : (((P.X + P.Y) % p25519 * ((P.X + P.Y) % p25519) % p25519 : Nat) : Int) % p25519 =
        ((x + y) * (x + y)) % p25519 := by
      rw [imod_natMod, Int.natCast_mul]
      exact imod_mul (by rw [imod_natMod, Int.natCast_add]) (by rw [imod_natMod, Int.natCast_add])
    have hsub1 : ((modSubP ((P.X + P.Y) % p25519 * ((P.X + P.Y) % p25519) % p25519) Ad : Nat) : Int) % p25519 =
        ((x + y) * (x + y) - x * x) % p25519 := by
      rw [modSubP_int]; exact imod_sub hsq hAd
    rw [modSubP_int, imod_sub hsub1 hBd]; congr 1; grind
  have hGd : (Gd : Int) % p25519 = (z * z + d * (t * t)) % p25519 := by
    dsimp only [Gd]
    calc ((Dd + Bd) % p25519 : Nat) % (p25519 : Int)
        = ((Dd : Int) + (Bd : Int)) % p25519 := by rw [imod_natMod, Int.natCast_add]
      _ = (-(x * x) + (z * z + x * x + d * (t * t))) % p25519 := imod_add hDd (hBd.trans hcurv)
      _ = (z * z + d * (t * t)) % p25519 := by congr 1; omega
  have hFd : (Fd : Int) % p25519 = (-(z * z - d * (t * t))) % p25519 := by
    dsimp only [Fd]; rw [modSubP_int, imod_sub hGd hCd]; congr 1; grind
  have hHd : (Hd : Int) % p25519 = (-(x * x + y * y)) % p25519 := by
    dsimp only [Hd]; rw [modSubP_int, imod_sub hDd hBd]; congr 1; grind
  let Aa := modSubP P.Y P.X * modSubP P.Y P.X % p25519
  let Ba := (P.Y + P.X) % p25519 * ((P.Y + P.X) % p25519) % p25519
  let Ca := P.T * (ed25519D2 * P.T % p25519) % p25519
  let Da := P.Z * (2 * P.Z % p25519) % p25519
  let Ea := modSubP Ba Aa
  let Fa := modSubP Da Ca
  let Ga := (Da + Ca) % p25519
  let Ha := (Ba + Aa) % p25519
  have hAa : (Aa : Int) % p25519 = ((y - x) * (y - x)) % p25519 := by
    dsimp only [Aa]; rw [imod_natMod, Int.natCast_mul]; exact imod_mul (modSubP_int P.Y P.X) (modSubP_int P.Y P.X)
  have hBa : (Ba : Int) % p25519 = ((y + x) * (y + x)) % p25519 := by
    dsimp only [Ba]; rw [imod_natMod, Int.natCast_mul]
    exact imod_mul (by rw [imod_natMod, Int.natCast_add]) (by rw [imod_natMod, Int.natCast_add])
  have hCa : (Ca : Int) % p25519 = (2 * (d * (t * t))) % p25519 := by
    dsimp only [Ca]; rw [imod_natMod, Int.natCast_mul]
    have hc2 : ((ed25519D2 * P.T % p25519 : Nat) : Int) % p25519 = (2 * d * t) % p25519 := by
      rw [imod_natMod, Int.natCast_mul]; exact imod_mul hd2 rfl
    rw [imod_mul rfl hc2]; congr 1; grind
  have hDa : (Da : Int) % p25519 = (2 * (z * z)) % p25519 := by
    dsimp only [Da]; rw [imod_natMod, Int.natCast_mul]
    have hd' : ((2 * P.Z % p25519 : Nat) : Int) % p25519 = (2 * z) % p25519 := by rw [imod_natMod]; rfl
    rw [imod_mul rfl hd']; congr 1; grind
  have hE2 : (Ea : Int) % p25519 = (2 * (Ed : Int)) % p25519 := by
    dsimp only [Ea]; rw [modSubP_int, imod_sub hBa hAa, imod_mul rfl hEd]; congr 1; grind
  have hG2 : (Ga : Int) % p25519 = (2 * (Gd : Int)) % p25519 := by
    dsimp only [Ga]; rw [imod_natMod, Int.natCast_add, imod_add hDa hCa, imod_mul rfl hGd]; congr 1; grind
  have hF2 : (Fa : Int) % p25519 = (-2 * (Fd : Int)) % p25519 := by
    dsimp only [Fa]; rw [modSubP_int, imod_sub hDa hCa, imod_mul rfl hFd]; congr 1; grind
  have hH2 : (Ha : Int) % p25519 = (-2 * (Hd : Int)) % p25519 := by
    dsimp only [Ha]; rw [imod_natMod, Int.natCast_add, imod_add hBa hAa, imod_mul rfl hHd]; congr 1; grind
  constructor
  · apply nat_mod_eq_of_int_mod_eq
    change (((Ed * Fd % p25519) * (Fa * Ga % p25519) : Nat) : Int) % p25519 =
      (((Ea * Fa % p25519) * (Fd * Gd % p25519) : Nat) : Int) % p25519
    have hl : (((Ed * Fd % p25519) * (Fa * Ga % p25519) : Nat) : Int) % p25519 =
        (((Ed : Int) * (Fd : Int)) * ((Fa : Int) * (2 * (Gd : Int)))) % p25519 := by
      rw [Int.natCast_mul]
      exact imod_mul (by rw [imod_natMod, Int.natCast_mul]) (by rw [imod_natMod, Int.natCast_mul]; exact imod_mul rfl hG2)
    have hr : (((Ea * Fa % p25519) * (Fd * Gd % p25519) : Nat) : Int) % p25519 =
        (((2 * (Ed : Int)) * (Fa : Int)) * ((Fd : Int) * (Gd : Int))) % p25519 := by
      rw [Int.natCast_mul]
      exact imod_mul (by rw [imod_natMod, Int.natCast_mul]; exact imod_mul hE2 rfl) (by rw [imod_natMod, Int.natCast_mul])
    rw [hl, hr]; congr 1; grind
  · apply nat_mod_eq_of_int_mod_eq
    change (((Gd * Hd % p25519) * (Fa * Ga % p25519) : Nat) : Int) % p25519 =
      (((Ga * Ha % p25519) * (Fd * Gd % p25519) : Nat) : Int) % p25519
    have hl : (((Gd * Hd % p25519) * (Fa * Ga % p25519) : Nat) : Int) % p25519 =
        (((Gd : Int) * (Hd : Int)) * ((-2 * (Fd : Int)) * (Ga : Int))) % p25519 := by
      rw [Int.natCast_mul]
      exact imod_mul (by rw [imod_natMod, Int.natCast_mul]) (by rw [imod_natMod, Int.natCast_mul]; exact imod_mul hF2 rfl)
    have hr : (((Ga * Ha % p25519) * (Fd * Gd % p25519) : Nat) : Int) % p25519 =
        (((Ga : Int) * (-2 * (Hd : Int))) * ((Fd : Int) * (Gd : Int))) % p25519 := by
      rw [Int.natCast_mul]
      exact imod_mul (by rw [imod_natMod, Int.natCast_mul]; exact imod_mul rfl hH2) (by rw [imod_natMod, Int.natCast_mul])
    rw [hl, hr]; congr 1; grind

theorem extAdd_identity_left (P : ExtPt) :
    extEq (extAdd extIdentity P) P := by
  unfold extEq extAdd extIdentity; dsimp only
  let x : Int := P.X; let y : Int := P.Y; let z : Int := P.Z
  have h10 : ((modSubP 1 0 : Nat) : Int) % (p25519 : Int) = (1 : Int) % (p25519 : Int) := by decide
  have h10' : (((1 + 0) % p25519 : Nat) : Int) % (p25519 : Int) = (1 : Int) % (p25519 : Int) := by decide
  let A := modSubP 1 0 * modSubP P.Y P.X % p25519
  let B := (1 + 0) % p25519 * ((P.Y + P.X) % p25519) % p25519
  let C := 0 * (ed25519D2 * P.T % p25519) % p25519
  let D := 1 * (2 * P.Z % p25519) % p25519
  have hA : (A : Int) % p25519 = (y - x) % p25519 := by
    dsimp only [A]
    calc ((modSubP 1 0 * modSubP P.Y P.X % p25519 : Nat) : Int) % p25519
        = ((modSubP 1 0 : Int) * (modSubP P.Y P.X : Int)) % p25519 := by rw [imod_natMod, Int.natCast_mul]
      _ = (1 * (y - x)) % p25519 := imod_mul h10 (modSubP_int P.Y P.X)
      _ = (y - x) % p25519 := by rw [Int.one_mul]
  have hB : (B : Int) % p25519 = (y + x) % p25519 := by
    dsimp only [B]
    calc (((1 + 0) % p25519 * ((P.Y + P.X) % p25519) % p25519 : Nat) : Int) % p25519
        = ((((1 + 0) % p25519 : Nat) : Int) * (((P.Y + P.X) % p25519 : Nat) : Int)) % p25519 := by rw [imod_natMod, Int.natCast_mul]
      _ = (1 * (y + x)) % p25519 := imod_mul h10' (by rw [imod_natMod, Int.natCast_add])
      _ = (y + x) % p25519 := by rw [Int.one_mul]
  have hC : (C : Int) % p25519 = (0 : Int) % p25519 := by simp [C]
  have hD : (D : Int) % p25519 = (2 * z) % p25519 := by
    dsimp only [D]; rw [Nat.one_mul, imod_natMod, imod_natMod]; rfl
  have hE : ((modSubP B A : Nat) : Int) % p25519 = (2 * x) % p25519 := by
    rw [modSubP_int, imod_sub hB hA]; congr 1; omega
  have hH : (((B + A) % p25519 : Nat) : Int) % p25519 = (2 * y) % p25519 := by
    rw [imod_natMod, Int.natCast_add, imod_add hB hA]; congr 1; omega
  have hF : ((modSubP D C : Nat) : Int) % p25519 = (2 * z) % p25519 := by
    rw [modSubP_int, imod_sub hD hC, Int.sub_zero]
  have hG : (((D + C) % p25519 : Nat) : Int) % p25519 = (2 * z) % p25519 := by
    rw [imod_natMod, Int.natCast_add, imod_add hD hC, Int.add_zero]
  constructor
  · apply nat_mod_eq_of_int_mod_eq
    change (((modSubP B A * modSubP D C % p25519) * P.Z : Nat) : Int) % p25519 =
      ((P.X * (modSubP D C * ((D + C) % p25519) % p25519) : Nat) : Int) % p25519
    have hl : (((modSubP B A * modSubP D C % p25519) * P.Z : Nat) : Int) % p25519 =
        (((2 * x) * (2 * z)) * z) % p25519 := by
      rw [Int.natCast_mul]
      exact imod_mul (by rw [imod_natMod, Int.natCast_mul]; exact imod_mul hE hF) rfl
    have hr : ((P.X * (modSubP D C * ((D + C) % p25519) % p25519) : Nat) : Int) % p25519 =
        (x * ((2 * z) * (2 * z))) % p25519 := by
      rw [Int.natCast_mul]
      exact imod_mul rfl (by rw [imod_natMod, Int.natCast_mul]; exact imod_mul hF hG)
    rw [hl, hr]; congr 1; grind
  · apply nat_mod_eq_of_int_mod_eq
    change ((((D + C) % p25519 * ((B + A) % p25519) % p25519) * P.Z : Nat) : Int) % p25519 =
      ((P.Y * (modSubP D C * ((D + C) % p25519) % p25519) : Nat) : Int) % p25519
    have hl : ((((D + C) % p25519 * ((B + A) % p25519) % p25519) * P.Z : Nat) : Int) % p25519 =
        (((2 * z) * (2 * y)) * z) % p25519 := by
      rw [Int.natCast_mul]
      exact imod_mul (by rw [imod_natMod, Int.natCast_mul]; exact imod_mul hG hH) rfl
    have hr : ((P.Y * (modSubP D C * ((D + C) % p25519) % p25519) : Nat) : Int) % p25519 =
        (y * ((2 * z) * (2 * z))) % p25519 := by
      rw [Int.natCast_mul]
      exact imod_mul rfl (by rw [imod_natMod, Int.natCast_mul]; exact imod_mul hF hG)
    rw [hl, hr]; congr 1; grind

theorem extAdd_comm (P Q : ExtPt) :
    extModEq (extAdd P Q) (extAdd Q P) := by
  unfold extModEq extAdd; dsimp only
  have hA : modSubP P.Y P.X * modSubP Q.Y Q.X % p25519 = modSubP Q.Y Q.X * modSubP P.Y P.X % p25519 := by
    rw [Nat.mul_comm]
  have hB : (P.Y + P.X) % p25519 * ((Q.Y + Q.X) % p25519) % p25519 =
      (Q.Y + Q.X) % p25519 * ((P.Y + P.X) % p25519) % p25519 := by
    rw [Nat.mul_comm]
  have hC : P.T * (ed25519D2 * Q.T % p25519) % p25519 = Q.T * (ed25519D2 * P.T % p25519) % p25519 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod Q.T, Nat.mod_mod, ← Nat.mul_mod]
    congr 1; rw [← Nat.mul_assoc, Nat.mul_comm P.T ed25519D2, Nat.mul_assoc, Nat.mul_comm P.T Q.T, ← Nat.mul_assoc, Nat.mul_comm ed25519D2 Q.T, Nat.mul_assoc]
  have hD : P.Z * (2 * Q.Z % p25519) % p25519 = Q.Z * (2 * P.Z % p25519) % p25519 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_mod Q.Z, Nat.mod_mod, ← Nat.mul_mod]
    congr 1; rw [← Nat.mul_assoc, Nat.mul_comm P.Z 2, Nat.mul_assoc, Nat.mul_comm P.Z Q.Z, ← Nat.mul_assoc, Nat.mul_comm 2 Q.Z, Nat.mul_assoc]
  rw [hA, hB, hC, hD]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem extAdd_neg_self (P : ExtPt) (hv : ValidExtPt P) :
    extEq (extAdd P (extNeg P)) extIdentity := by
  rcases hv with ⟨_, _, hcurve⟩
  unfold extEq extAdd extNeg extIdentity; dsimp only
  let x : Int := P.X; let y : Int := P.Y; let z : Int := P.Z; let t : Int := P.T
  let d : Int := ed25519D
  have hd2 : ((ed25519D2 : Nat) : Int) % (p25519 : Int) = (2 * d) % (p25519 : Int) := by
    have : ed25519D2 = (2 * ed25519D) % p25519 := rfl
    rw [this, imod_natMod]; rfl
  have hcurv : (y * y) % (p25519 : Int) = (z * z + x * x + d * (t * t)) % (p25519 : Int) := by
    have h := congrArg (fun n : Nat => (n : Int)) hcurve
    rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul] at h
    rw [h, Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    exact imod_add rfl (imod_mul rfl (by rw [imod_natMod, Int.natCast_mul]))
  have hnx : ((modSubP 0 P.X : Nat) : Int) % p25519 = (-x) % p25519 := by
    rw [modSubP_int]; congr 1; grind
  have hnt : ((modSubP 0 P.T : Nat) : Int) % p25519 = (-t) % p25519 := by
    rw [modSubP_int]; congr 1; grind
  let A := modSubP P.Y P.X * modSubP (P.Y % p25519) (modSubP 0 P.X) % p25519
  let B := (P.Y + P.X) % p25519 * ((P.Y % p25519 + modSubP 0 P.X) % p25519) % p25519
  let C := P.T * (ed25519D2 * modSubP 0 P.T % p25519) % p25519
  let D := P.Z * (2 * (P.Z % p25519) % p25519) % p25519
  have hA : (A : Int) % p25519 = ((y - x) * (y + x)) % p25519 := by
    dsimp only [A]; rw [imod_natMod, Int.natCast_mul]
    have h2 : ((modSubP (P.Y % p25519) (modSubP 0 P.X) : Nat) : Int) % p25519 = (y + x) % p25519 := by
      rw [modSubP_int, imod_sub (imod_natMod P.Y) hnx]; congr 1; grind
    exact imod_mul (modSubP_int P.Y P.X) h2
  have hB : (B : Int) % p25519 = ((y + x) * (y - x)) % p25519 := by
    dsimp only [B]; rw [imod_natMod, Int.natCast_mul]
    have h1 : (((P.Y + P.X) % p25519 : Nat) : Int) % p25519 = (y + x) % p25519 := by
      rw [imod_natMod, Int.natCast_add]
    have h2 : (((P.Y % p25519 + modSubP 0 P.X) % p25519 : Nat) : Int) % p25519 = (y - x) % p25519 := by
      rw [imod_natMod, Int.natCast_add, imod_add (imod_natMod P.Y) hnx]; rfl
    exact imod_mul h1 h2
  have hC : (C : Int) % p25519 = (-(2 * (d * (t * t)))) % p25519 := by
    dsimp only [C]; rw [imod_natMod, Int.natCast_mul]
    have h2 : ((ed25519D2 * modSubP 0 P.T % p25519 : Nat) : Int) % p25519 = (2 * d * (-t)) % p25519 := by
      rw [imod_natMod, Int.natCast_mul]; exact imod_mul hd2 hnt
    rw [imod_mul rfl h2]; congr 1; grind
  have hD : (D : Int) % p25519 = (2 * (z * z)) % p25519 := by
    dsimp only [D]; rw [imod_natMod, Int.natCast_mul]
    have h2 : ((2 * (P.Z % p25519) % p25519 : Nat) : Int) % p25519 = (2 * z) % p25519 := by
      rw [imod_natMod, Int.natCast_mul]; exact imod_mul rfl (imod_natMod P.Z)
    exact (imod_mul rfl h2).trans (by congr 1; grind)
  have hE : ((modSubP B A : Nat) : Int) % p25519 = (0 : Int) % p25519 := by
    rw [modSubP_int, imod_sub hB hA]; congr 1; grind
  have hH : (((B + A) % p25519 : Nat) : Int) % p25519 = (2 * (y * y - x * x)) % p25519 := by
    rw [imod_natMod, Int.natCast_add, imod_add hB hA]; congr 1; grind
  have hF : ((modSubP D C : Nat) : Int) % p25519 = (2 * (z * z + d * (t * t))) % p25519 := by
    rw [modSubP_int, imod_sub hD hC]; congr 1; grind
  have hHF : (((B + A) % p25519 : Nat) : Int) % p25519 = ((modSubP D C : Nat) : Int) % p25519 := by
    rw [hH, hF, imod_mul rfl (imod_sub hcurv rfl)]; congr 1; grind
  constructor
  · apply nat_mod_eq_of_int_mod_eq
    change ((modSubP B A * modSubP D C % p25519 * 1 : Nat) : Int) % p25519 = _
    simp only [Nat.mul_one, Nat.zero_mul, Int.natCast_zero]
    rw [imod_natMod, Int.natCast_mul, imod_mul hE rfl]; simp
  · apply nat_mod_eq_of_int_mod_eq
    change ((((D + C) % p25519 * ((B + A) % p25519) % p25519 * 1 : Nat) : Int)) % p25519 =
      ((1 * (modSubP D C * ((D + C) % p25519) % p25519) : Nat) : Int) % p25519
    simp only [Nat.mul_one, Nat.one_mul]
    rw [imod_natMod, imod_natMod, Int.natCast_mul, Int.natCast_mul, imod_mul rfl hHF]
    congr 1; grind

theorem extAdd_identity_right (P : ExtPt) :
    extEq (extAdd P extIdentity) P := by
  have hcomm := extAdd_comm P extIdentity
  have hleft := extAdd_identity_left P
  rcases hcomm with ⟨hx, hy, hz, _⟩
  rcases hleft with ⟨hlx, hly⟩
  exact ⟨by rw [mod_mul_congr hx rfl, hlx, mod_mul_congr rfl hz.symm],
         by rw [mod_mul_congr hy rfl, hly, mod_mul_congr rfl hz.symm]⟩

/-! ## Congruence & Heap Framing Helpers for `_edwards25519` Structs -/

private theorem extEq_congr {P P' Q Q' : ExtPt}
    (hP : extModEq P P') (hQ : extModEq Q Q') :
    extEq P Q ↔ extEq P' Q' := by
  rcases hP with ⟨px, py, pz, _⟩
  rcases hQ with ⟨qx, qy, qz, _⟩
  unfold extEq
  rw [mod_mul_congr px qz, mod_mul_congr qx pz, mod_mul_congr py qz, mod_mul_congr qy pz]

private theorem extAdd_congr {P P' Q Q' : ExtPt}
    (hP : extModEq P P') (hQ : extModEq Q Q') :
    extModEq (extAdd P Q) (extAdd P' Q') := by
  rcases hP with ⟨px, py, pz, pt⟩
  rcases hQ with ⟨qx, qy, qz, qt⟩
  unfold extModEq extAdd; dsimp only
  have hA : modSubP P.Y P.X * modSubP Q.Y Q.X % p25519 =
      modSubP P'.Y P'.X * modSubP Q'.Y Q'.X % p25519 := by
    rw [modSubP_congr py px, modSubP_congr qy qx]
  have hB : (P.Y + P.X) % p25519 * ((Q.Y + Q.X) % p25519) % p25519 =
      (P'.Y + P'.X) % p25519 * ((Q'.Y + Q'.X) % p25519) % p25519 := by
    rw [mod_add_congr py px, mod_add_congr qy qx]
  have hC : P.T * (ed25519D2 * Q.T % p25519) % p25519 =
      P'.T * (ed25519D2 * Q'.T % p25519) % p25519 :=
    mod_mul_congr pt (by rw [mod_mul_congr rfl qt])
  have hD : P.Z * (2 * Q.Z % p25519) % p25519 =
      P'.Z * (2 * Q'.Z % p25519) % p25519 :=
    mod_mul_congr pz (by rw [mod_mul_congr rfl qz])
  rw [hA, hB, hC, hD]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem extDouble_congr {P P' : ExtPt} (hP : extModEq P P') :
    extModEq (extDouble P) (extDouble P') := by
  rcases hP with ⟨px, py, pz, _⟩
  unfold extModEq extDouble; dsimp only
  have hA : P.X * P.X % p25519 = P'.X * P'.X % p25519 := mod_mul_congr px px
  have hB : P.Y * P.Y % p25519 = P'.Y * P'.Y % p25519 := mod_mul_congr py py
  have hC : 2 * (P.Z * P.Z % p25519) % p25519 = 2 * (P'.Z * P'.Z % p25519) % p25519 :=
    mod_mul_congr rfl (by rw [mod_mul_congr pz pz])
  have hxy : (P.X + P.Y) % p25519 = (P'.X + P'.Y) % p25519 := mod_add_congr px py
  rw [hA, hB, hC, hxy]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem extModEq_trans {A B C : ExtPt}
    (h1 : extModEq A B) (h2 : extModEq B C) : extModEq A C :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

private theorem geAlloc_of_frame {h h' : SepHeap} {g : Group_Element}
    (ha : geAlloc h g) (hfr : ∀ k, geAllocMem g k → h' k = h k) : geAlloc h' g :=
  ⟨ha.1,
   feAlloc_of_frame ha.2.1 (hfr _ (Or.inl rfl)),
   feAlloc_of_frame ha.2.2.1 (hfr _ (Or.inr (Or.inl rfl))),
   feAlloc_of_frame ha.2.2.2.1 (hfr _ (Or.inr (Or.inr (Or.inl rfl)))),
   feAlloc_of_frame ha.2.2.2.2 (hfr _ (Or.inr (Or.inr (Or.inr rfl))))⟩

private theorem geAt_of_frame {h h' : SepHeap} {g : Group_Element} {P : ExtPt}
    (ha : geAt h g P) (hfr : ∀ k, geAllocMem g k → h' k = h k) : geAt h' g P :=
  ⟨feTightVal_of_frame ha.1 (hfr _ (Or.inl rfl)),
   feTightVal_of_frame ha.2.1 (hfr _ (Or.inr (Or.inl rfl))),
   feTightVal_of_frame ha.2.2.1 (hfr _ (Or.inr (Or.inr (Or.inl rfl)))),
   feTightVal_of_frame ha.2.2.2 (hfr _ (Or.inr (Or.inr (Or.inr rfl))))⟩

private theorem geAt_ne_of_none {h : SepHeap} {g : Group_Element} {P : ExtPt} {id : AllocId}
    (ha : geAt h g P) (hn : h id = none) : ¬ geAllocMem g id := by
  have hx := feAt_ne_of_none ha.1.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1 hn
  have hy := feAt_ne_of_none ha.2.1.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1 hn
  have hz := feAt_ne_of_none ha.2.2.1.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1 hn
  have ht := feAt_ne_of_none ha.2.2.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1 hn
  rintro (rfl | rfl | rfl | rfl) <;> contradiction

private theorem geAlloc_ne_of_none {h : SepHeap} {g : Group_Element} {id : AllocId}
    (ha : geAlloc h g) (hn : h id = none) : ¬ geAllocMem g id := by
  have hx := feAlloc_ne_of_none ha.2.1 hn
  have hy := feAlloc_ne_of_none ha.2.2.1 hn
  have hz := feAlloc_ne_of_none ha.2.2.2.1 hn
  have ht := feAlloc_ne_of_none ha.2.2.2.2 hn
  rintro (rfl | rfl | rfl | rfl) <;> contradiction

private theorem addendAlloc_ne_of_none {h : SepHeap} {g : Addend_Group_Element} {id : AllocId}
    (ha : addendAlloc h g) (hn : h id = none) : ¬ addendAllocMem g id := by
  have h1 := feAlloc_ne_of_none ha.2.1 hn
  have h2 := feAlloc_ne_of_none ha.2.2.1 hn
  have h3 := feAlloc_ne_of_none ha.2.2.2.1 hn
  have h4 := feAlloc_ne_of_none ha.2.2.2.2 hn
  rintro (rfl | rfl | rfl | rfl) <;> contradiction

private theorem slot_ne {base : AllocId} {i j : Nat} (h : i ≠ j) : base + i ≠ base + j :=
  fun heq => h (Nat.add_left_cancel heq)

private theorem alloc_ge_stack {h : SepHeap} {base : AllocId}
    (hsf : stackFresh h base 4) :
    ∃ h1 h2 h3 h4,
      allocBlock h (base + 0) 40 = .ok h1 ∧
      allocBlock h1 (base + 1) 40 = .ok h2 ∧
      allocBlock h2 (base + 2) 40 = .ok h3 ∧
      allocBlock h3 (base + 3) 40 = .ok h4 ∧
      let g : Group_Element :=
        { x := { alloc := base + 0, offset := (0 : I64) },
          y := { alloc := base + 1, offset := (0 : I64) },
          z := { alloc := base + 2, offset := (0 : I64) },
          t := { alloc := base + 3, offset := (0 : I64) } }
      geAlloc h4 g ∧
      (∀ k, (∀ (j : Nat), j < 4 → k ≠ base + j) → h4 k = h k) := by
  obtain ⟨h1, ha0, ⟨b0, hl0, hs0⟩, f1⟩ := allocBlock_spec (sz := 40) (hsf 0 (by decide))
  obtain ⟨h2, ha1, ⟨b1, hl1, hs1⟩, f2⟩ := allocBlock_spec (h := h1) (id := base + 1) (sz := 40)
    (by rw [f1 _ (slot_ne (by decide))]; exact hsf 1 (by decide))
  obtain ⟨h3, ha2, ⟨b2, hl2, hs2⟩, f3⟩ := allocBlock_spec (h := h2) (id := base + 2) (sz := 40)
    (by rw [f2 _ (slot_ne (by decide)), f1 _ (slot_ne (by decide))]; exact hsf 2 (by decide))
  obtain ⟨h4, ha3, ⟨b3, hl3, hs3⟩, f4⟩ := allocBlock_spec (h := h3) (id := base + 3) (sz := 40)
    (by rw [f3 _ (slot_ne (by decide)), f2 _ (slot_ne (by decide)), f1 _ (slot_ne (by decide))]; exact hsf 3 (by decide))
  refine ⟨h1, h2, h3, h4, ha0, ha1, ha2, ha3, ?_, ?_⟩
  · refine ⟨⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide),
             slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩, ?_, ?_, ?_, ?_⟩
    · exact ⟨rfl, b0, by rw [f4 _ (slot_ne (by decide)), f3 _ (slot_ne (by decide)), f2 _ (slot_ne (by decide))]; exact hl0, by omega⟩
    · exact ⟨rfl, b1, by rw [f4 _ (slot_ne (by decide)), f3 _ (slot_ne (by decide))]; exact hl1, by omega⟩
    · exact ⟨rfl, b2, by rw [f4 _ (slot_ne (by decide))]; exact hl2, by omega⟩
    · exact ⟨rfl, b3, hl3, by omega⟩
  · intro k hk
    rw [f4 k (hk 3 (by decide)), f3 k (hk 2 (by decide)), f2 k (hk 1 (by decide)), f1 k (hk 0 (by decide))]

private theorem free_ge_stack {h : SepHeap} {base : AllocId}
    (ha : geAlloc h { x := { alloc := base + 0, offset := (0 : I64) },
                      y := { alloc := base + 1, offset := (0 : I64) },
                      z := { alloc := base + 2, offset := (0 : I64) },
                      t := { alloc := base + 3, offset := (0 : I64) } }) :
    ∃ h1 h2 h3 h4,
      freeBlock h (base + 3) = .ok h1 ∧
      freeBlock h1 (base + 2) = .ok h2 ∧
      freeBlock h2 (base + 1) = .ok h3 ∧
      freeBlock h3 (base + 0) = .ok h4 ∧
      (∀ (j : Nat), j < 4 → h4 (base + j) = none) ∧
      (∀ k, (∀ (j : Nat), j < 4 → k ≠ base + j) → h4 k = h k) := by
  rcases ha with ⟨_, ⟨_, b0, hl0, _⟩, ⟨_, b1, hl1, _⟩, ⟨_, b2, hl2, _⟩, ⟨_, b3, hl3, _⟩⟩
  obtain ⟨h1, hf3, hn3, f1⟩ := freeBlock_spec (h := h) (id := base + 3) ⟨b3, hl3⟩
  obtain ⟨h2, hf2, hn2, f2⟩ := freeBlock_spec (h := h1) (id := base + 2) ⟨b2, by rw [f1 _ (slot_ne (by decide))]; exact hl2⟩
  obtain ⟨h3, hf1, hn1, f3⟩ := freeBlock_spec (h := h2) (id := base + 1) ⟨b1, by rw [f2 _ (slot_ne (by decide)), f1 _ (slot_ne (by decide))]; exact hl1⟩
  obtain ⟨h4, hf0, hn0, f4⟩ := freeBlock_spec (h := h3) (id := base + 0) ⟨b0, by rw [f3 _ (slot_ne (by decide)), f2 _ (slot_ne (by decide)), f1 _ (slot_ne (by decide))]; exact hl0⟩
  refine ⟨h1, h2, h3, h4, hf3, hf2, hf1, hf0, ?_, ?_⟩
  · intro j hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases hc with rfl | rfl | rfl | rfl
    · exact hn0
    · rw [f4 _ (slot_ne (by decide))]; exact hn1
    · rw [f4 _ (slot_ne (by decide)), f3 _ (slot_ne (by decide))]; exact hn2
    · rw [f4 _ (slot_ne (by decide)), f3 _ (slot_ne (by decide)), f2 _ (slot_ne (by decide))]; exact hn3
  · intro k hk
    rw [f4 k (hk 0 (by decide)), f3 k (hk 1 (by decide)), f2 k (hk 2 (by decide)), f1 k (hk 3 (by decide))]

private theorem geDisjointFrom_stack4 {ge : Group_Element} {base : AllocId}
    (hne : ∀ j : Nat, j < 4 → ¬ geAllocMem ge (base + j)) :
    geDisjointFrom ge (geAllocMem { x := { alloc := base + 0, offset := (0 : I64) },
                                    y := { alloc := base + 1, offset := (0 : I64) },
                                    z := { alloc := base + 2, offset := (0 : I64) },
                                    t := { alloc := base + 3, offset := (0 : I64) } }) := by
  have h1 : ∀ k, geAllocMem ge k → ¬ (k = base + 0 ∨ k = base + 1 ∨ k = base + 2 ∨ k = base + 3) := by
    intro k hk hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact hne 0 (by decide) hk
    · exact hne 1 (by decide) hk
    · exact hne 2 (by decide) hk
    · exact hne 3 (by decide) hk
  exact ⟨h1 _ (Or.inl rfl), h1 _ (Or.inr (Or.inl rfl)),
         h1 _ (Or.inr (Or.inr (Or.inl rfl))), h1 _ (Or.inr (Or.inr (Or.inr rfl)))⟩

private theorem geDisjointFrom_addend_stack4 {ge : Group_Element} {base : AllocId}
    (hne : ∀ j : Nat, j < 4 → ¬ geAllocMem ge (base + j)) :
    geDisjointFrom ge (addendAllocMem { y2_minus_x2 := { alloc := base + 0, offset := (0 : I64) },
                                        y2_plus_x2 := { alloc := base + 1, offset := (0 : I64) },
                                        k_times_t2 := { alloc := base + 2, offset := (0 : I64) },
                                        two_times_z2 := { alloc := base + 3, offset := (0 : I64) } }) :=
  geDisjointFrom_stack4 hne

/-! ## Verified `_edwards25519` Group-Element Operations (15 of 17 Procs) -/

theorem ge_clear_spec (h : SepHeap) (ge : Group_Element) (hge : geAlloc h ge) :
    ∃ h', ge_clear h ge = .ok h' ∧ geAlloc h' ge ∧
      (∀ k, ¬ geAllocMem ge k → h' k = h k) := by
  rcases hge with ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩, hx, hy, hz, ht⟩
  obtain ⟨h1, hz1, hx1, f1⟩ := zeroBytes_spec (p := ge.x) (n := 40) hx.1 hx.2
  have hy1 := feAlloc_of_frame hy (f1 _ hxy.symm)
  obtain ⟨h2, hz2, hy2, f2⟩ := zeroBytes_spec (p := ge.y) (n := 40) hy1.1 hy1.2
  have hz_2 := feAlloc_of_frame hz ((f2 _ hyz.symm).trans (f1 _ hxz.symm))
  obtain ⟨h3, hz3, hz3', f3⟩ := zeroBytes_spec (p := ge.z) (n := 40) hz_2.1 hz_2.2
  have ht_3 := feAlloc_of_frame ht ((f3 _ hzt.symm).trans ((f2 _ hyt.symm).trans (f1 _ hxt.symm)))
  obtain ⟨h4, hz4, ht4, f4⟩ := zeroBytes_spec (p := ge.t) (n := 40) ht_3.1 ht_3.2
  refine ⟨h4, ?_, ?_, ?_⟩
  · unfold ge_clear; simp only [hz1, hz2, hz3, hz4, bind_ok_eq]; rfl
  · refine ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩,
      feAlloc_of_frame ⟨hx.1, hx1⟩ ((f4 _ hxt).trans ((f3 _ hxz).trans (f2 _ hxy))),
      feAlloc_of_frame ⟨hy.1, hy2⟩ ((f4 _ hyt).trans (f3 _ hyz)),
      feAlloc_of_frame ⟨hz.1, hz3'⟩ (f4 _ hzt),
      ⟨ht.1, ht4⟩⟩
  · intro k hk
    have hkx : k ≠ ge.x.alloc := fun e => hk (Or.inl e)
    have hky : k ≠ ge.y.alloc := fun e => hk (Or.inr (Or.inl e))
    have hkz : k ≠ ge.z.alloc := fun e => hk (Or.inr (Or.inr (Or.inl e)))
    have hkt : k ≠ ge.t.alloc := fun e => hk (Or.inr (Or.inr (Or.inr e)))
    rw [f4 k hkt, f3 k hkz, f2 k hky, f1 k hkx]

theorem ge_set_spec (h : SepHeap) (ge a : Group_Element) (P : ExtPt)
    (hge : geAlloc h ge) (ha : geAt h a P)
    (hdisj : ge = a ∨ geDisjointFrom ge (geAllocMem a)) :
    ∃ h', ge_set h ge a = .ok h' ∧ geAlloc h' ge ∧
      (∀ k, ¬ geAllocMem ge k → h' k = h k) ∧
      geAt h' ge P := by
  rcases hge with ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩, hgx, hgy, hgz, hgt⟩
  rcases ha with ⟨⟨ax0, ax1, ax2, ax3, ax4, hax, htax, haxv⟩,
                  ⟨ay0, ay1, ay2, ay3, ay4, hay, htay, hayv⟩,
                  ⟨az0, az1, az2, az3, az4, haz, htaz, hazv⟩,
                  ⟨at0, at1, at2, at3, at4, hat, htat, hatv⟩⟩
  have hxy_a : a.y.alloc ≠ ge.x.alloc := by
    rcases hdisj with rfl | hd
    · exact hxy.symm
    · exact fun e => hd.1 (e ▸ Or.inr (Or.inl rfl))
  have hxz_a : a.z.alloc ≠ ge.x.alloc := by
    rcases hdisj with rfl | hd
    · exact hxz.symm
    · exact fun e => hd.1 (e ▸ Or.inr (Or.inr (Or.inl rfl)))
  have hxt_a : a.t.alloc ≠ ge.x.alloc := by
    rcases hdisj with rfl | hd
    · exact hxt.symm
    · exact fun e => hd.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  have hyz_a : a.z.alloc ≠ ge.y.alloc := by
    rcases hdisj with rfl | hd
    · exact hyz.symm
    · exact fun e => hd.2.1 (e ▸ Or.inr (Or.inr (Or.inl rfl)))
  have hyt_a : a.t.alloc ≠ ge.y.alloc := by
    rcases hdisj with rfl | hd
    · exact hyt.symm
    · exact fun e => hd.2.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  have hzt_a : a.t.alloc ≠ ge.z.alloc := by
    rcases hdisj with rfl | hd
    · exact hzt.symm
    · exact fun e => hd.2.2.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨h1, hs1, hgx1, f1, hrx1⟩ := field_fe_set_spec h ge.x a.x ax0 ax1 ax2 ax3 ax4 hgx hax
  obtain ⟨h2, hs2, hgy2, f2, hry2⟩ := field_fe_set_spec h1 ge.y a.y ay0 ay1 ay2 ay3 ay4
    (feAlloc_of_frame hgy (f1 _ hxy.symm)) (feAt_of_frame hay (f1 _ hxy_a))
  obtain ⟨h3, hs3, hgz3, f3, hrz3⟩ := field_fe_set_spec h2 ge.z a.z az0 az1 az2 az3 az4
    (feAlloc_of_frame hgz ((f2 _ hyz.symm).trans (f1 _ hxz.symm)))
    (feAt_of_frame haz ((f2 _ hyz_a).trans (f1 _ hxz_a)))
  obtain ⟨h4, hs4, hgt4, f4, hrt4⟩ := field_fe_set_spec h3 ge.t a.t at0 at1 at2 at3 at4
    (feAlloc_of_frame hgt ((f3 _ hzt.symm).trans ((f2 _ hyt.symm).trans (f1 _ hxt.symm))))
    (feAt_of_frame hat ((f3 _ hzt_a).trans ((f2 _ hyt_a).trans (f1 _ hxt_a))))
  refine ⟨h4, ?_, ?_, ?_, ?_⟩
  · unfold ge_set; simp only [hs1, hs2, hs3, hs4, bind_ok_eq]; rfl
  · exact ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩,
      feAlloc_of_frame hgx1 ((f4 _ hxt).trans ((f3 _ hxz).trans (f2 _ hxy))),
      feAlloc_of_frame hgy2 ((f4 _ hyt).trans (f3 _ hyz)),
      feAlloc_of_frame hgz3 (f4 _ hzt), hgt4⟩
  · intro k hk
    rw [f4 k (fun e => hk (Or.inr (Or.inr (Or.inr e)))),
        f3 k (fun e => hk (Or.inr (Or.inr (Or.inl e)))),
        f2 k (fun e => hk (Or.inr (Or.inl e))),
        f1 k (fun e => hk (Or.inl e))]
  · exact ⟨⟨ax0, ax1, ax2, ax3, ax4, feAt_of_frame hrx1 ((f4 _ hxt).trans ((f3 _ hxz).trans (f2 _ hxy))), htax, haxv⟩,
           ⟨ay0, ay1, ay2, ay3, ay4, feAt_of_frame hry2 ((f4 _ hyt).trans (f3 _ hyz)), htay, hayv⟩,
           ⟨az0, az1, az2, az3, az4, feAt_of_frame hrz3 (f4 _ hzt), htaz, hazv⟩,
           ⟨at0, at1, at2, at3, at4, hrt4, htat, hatv⟩⟩

theorem ge_identity_spec (h : SepHeap) (ge : Group_Element) (hge : geAlloc h ge) :
    ∃ h', ge_identity h ge = .ok h' ∧ geAlloc h' ge ∧
      (∀ k, ¬ geAllocMem ge k → h' k = h k) ∧
      geAt h' ge extIdentity := by
  rcases hge with ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩, hgx, hgy, hgz, hgt⟩
  obtain ⟨h1, hs1, hgx1, f1, hrx1, htx1, hvx1⟩ := field_fe_zero_spec h ge.x hgx
  obtain ⟨h2, hs2, hgy2, f2, hry2, hty2, hvy2⟩ := field_fe_one_spec h1 ge.y
    (feAlloc_of_frame hgy (f1 _ hxy.symm))
  obtain ⟨h3, hs3, hgz3, f3, hrz3, htz3, hvz3⟩ := field_fe_one_spec h2 ge.z
    (feAlloc_of_frame hgz ((f2 _ hyz.symm).trans (f1 _ hxz.symm)))
  obtain ⟨h4, hs4, hgt4, f4, hrt4, htt4, hvt4⟩ := field_fe_zero_spec h3 ge.t
    (feAlloc_of_frame hgt ((f3 _ hzt.symm).trans ((f2 _ hyt.symm).trans (f1 _ hxt.symm))))
  refine ⟨h4, ?_, ?_, ?_, ?_⟩
  · unfold ge_identity; simp only [hs1, hs2, hs3, hs4, bind_ok_eq]; rfl
  · exact ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩,
      feAlloc_of_frame hgx1 ((f4 _ hxt).trans ((f3 _ hxz).trans (f2 _ hxy))),
      feAlloc_of_frame hgy2 ((f4 _ hyt).trans (f3 _ hyz)),
      feAlloc_of_frame hgz3 (f4 _ hzt), hgt4⟩
  · intro k hk
    rw [f4 k (fun e => hk (Or.inr (Or.inr (Or.inr e)))),
        f3 k (fun e => hk (Or.inr (Or.inr (Or.inl e)))),
        f2 k (fun e => hk (Or.inr (Or.inl e))),
        f1 k (fun e => hk (Or.inl e))]
  · exact ⟨⟨0, 0, 0, 0, 0, feAt_of_frame hrx1 ((f4 _ hxt).trans ((f3 _ hxz).trans (f2 _ hxy))), htx1, hvx1⟩,
           ⟨1, 0, 0, 0, 0, feAt_of_frame hry2 ((f4 _ hyt).trans (f3 _ hyz)), hty2, hvy2⟩,
           ⟨1, 0, 0, 0, 0, feAt_of_frame hrz3 (f4 _ hzt), htz3, hvz3⟩,
           ⟨0, 0, 0, 0, 0, hrt4, htt4, hvt4⟩⟩

theorem ge_generator_spec (h : SepHeap) (stackBase : AllocId) (ge : Group_Element)
    (hsf : stackFresh h stackBase 4) (hge : geAlloc h ge) :
    ∃ h', ge_generator h stackBase ge = .ok h' ∧ geAlloc h' ge ∧
      stackFresh h' stackBase 4 ∧
      (∀ k, ¬ geAllocMem ge k → h' k = h k) ∧
      geAt h' ge extBasepoint := by
  have hne : ∀ j < 4, ¬ geAllocMem ge (stackBase + j) := fun j hj => geAlloc_ne_of_none hge (hsf j hj)
  obtain ⟨h1, hr0, ha0, hat0, f1⟩ := allocConstU64Arr_5_spec
    (1738742601995546 : U64) (1146398526822698 : U64) (2070867633025821 : U64)
    (562264141797630 : U64) (587772402128613 : U64) (hsf 0 (by decide))
  obtain ⟨h2, hr1, ha1, hat1, f2⟩ := allocConstU64Arr_5_spec (h := h1) (id := stackBase + 1)
    (1801439850948184 : U64) (1351079888211148 : U64) (450359962737049 : U64)
    (900719925474099 : U64) (1801439850948198 : U64) (by rw [f1 _ (slot_ne (by decide))]; exact hsf 1 (by decide))
  obtain ⟨h3, hr2, ha2, hat2, f3⟩ := allocConstU64Arr_5_spec (h := h2) (id := stackBase + 2)
    (1 : U64) (0 : U64) (0 : U64) (0 : U64) (0 : U64)
    (by rw [f2 _ (slot_ne (by decide)), f1 _ (slot_ne (by decide))]; exact hsf 2 (by decide))
  obtain ⟨h4, hr3, ha3, hat3, f4⟩ := allocConstU64Arr_5_spec (h := h3) (id := stackBase + 3)
    (1841354044333475 : U64) (16398895984059 : U64) (755974180946558 : U64)
    (900171276175154 : U64) (1821297809914039 : U64)
    (by rw [f3 _ (slot_ne (by decide)), f2 _ (slot_ne (by decide)), f1 _ (slot_ne (by decide))]; exact hsf 3 (by decide))
  let ro : Group_Element :=
    { x := { alloc := stackBase + 0, offset := (0 : I64) },
      y := { alloc := stackBase + 1, offset := (0 : I64) },
      z := { alloc := stackBase + 2, offset := (0 : I64) },
      t := { alloc := stackBase + 3, offset := (0 : I64) } }
  have hfr04 : ∀ k, (∀ j < 4, k ≠ stackBase + j) → h4 k = h k := fun k hk => by
    rw [f4 k (hk 3 (by decide)), f3 k (hk 2 (by decide)), f2 k (hk 1 (by decide)), f1 k (hk 0 (by decide))]
  have hge4 : geAlloc h4 ge := geAlloc_of_frame hge fun k hk => hfr04 k fun j hj e => hne j hj (e ▸ hk)
  have hroAlloc4 : geAlloc h4 ro :=
    ⟨⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide),
      slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
     feAlloc_of_frame ha0 ((f4 _ (slot_ne (by decide))).trans ((f3 _ (slot_ne (by decide))).trans (f2 _ (slot_ne (by decide))))),
     feAlloc_of_frame ha1 ((f4 _ (slot_ne (by decide))).trans (f3 _ (slot_ne (by decide)))),
     feAlloc_of_frame ha2 (f4 _ (slot_ne (by decide))), ha3⟩
  have hroAt4 : geAt h4 ro extBasepoint :=
    ⟨⟨_, _, _, _, _, feAt_of_frame hat0 ((f4 _ (slot_ne (by decide))).trans ((f3 _ (slot_ne (by decide))).trans (f2 _ (slot_ne (by decide))))),
      ⟨by decide, by decide, by decide, by decide, by decide⟩, rfl⟩,
     ⟨_, _, _, _, _, feAt_of_frame hat1 ((f4 _ (slot_ne (by decide))).trans (f3 _ (slot_ne (by decide)))),
      ⟨by decide, by decide, by decide, by decide, by decide⟩, rfl⟩,
     ⟨_, _, _, _, _, feAt_of_frame hat2 (f4 _ (slot_ne (by decide))),
      ⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩,
     ⟨_, _, _, _, _, hat3, ⟨by decide, by decide, by decide, by decide, by decide⟩, rfl⟩⟩
  have hdisj : geDisjointFrom ge (geAllocMem ro) := geDisjointFrom_stack4 hne
  obtain ⟨h5, hset, hge5, f5, hgeAt5⟩ := ge_set_spec h4 ge ro extBasepoint hge4 hroAt4 (Or.inr hdisj)
  have hroAlloc5 : geAlloc h5 ro := geAlloc_of_frame hroAlloc4 fun k hk => f5 k fun hg => by
    rcases hk with rfl | rfl | rfl | rfl
    · exact hne 0 (by decide) hg
    · exact hne 1 (by decide) hg
    · exact hne 2 (by decide) hg
    · exact hne 3 (by decide) hg
  obtain ⟨h6, h7, h8, h9, hf3, hf2, hf1, hf0, hsf9, ffr⟩ := free_ge_stack hroAlloc5
  refine ⟨h9, ?_,
    geAlloc_of_frame hge5 (fun k hk => ffr k fun j hj e => hne j hj (e ▸ hk)),
    hsf9, ?_,
    geAt_of_frame hgeAt5 (fun k hk => ffr k fun j hj e => hne j hj (e ▸ hk))⟩
  · unfold ge_generator
    dsimp only [ro] at hset
    simp only [hr0, hr1, hr2, hr3, hset, hf3, hf2, hf1, hf0, bind_ok_eq]; rfl
  · intro k hk
    by_cases hsl : ∃ j < 4, k = stackBase + j
    · rcases hsl with ⟨j, hj, rfl⟩; rw [hsf9 j hj, hsf j hj]
    · have hall : ∀ j < 4, k ≠ stackBase + j := fun j hj e => hsl ⟨j, hj, e⟩
      rw [ffr k hall, f5 k hk, hfr04 k hall]

theorem ge_negate_spec (h : SepHeap) (ge a : Group_Element) (P : ExtPt)
    (hge : geAlloc h ge) (ha : geAt h a P)
    (hdisj : ge = a ∨ geDisjointFrom ge (geAllocMem a)) :
    ∃ h', ge_negate h ge a = .ok h' ∧ geAlloc h' ge ∧
      (∀ k, ¬ geAllocMem ge k → h' k = h k) ∧
      ∃ Q : ExtPt, geAt h' ge Q ∧ extModEq Q (extNeg P) := by
  rcases hge with ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩, hgx, hgy, hgz, hgt⟩
  rcases ha with ⟨⟨ax0, ax1, ax2, ax3, ax4, hax, htax, haxv⟩,
                  ⟨ay0, ay1, ay2, ay3, ay4, hay, htay, hayv⟩,
                  ⟨az0, az1, az2, az3, az4, haz, htaz, hazv⟩,
                  ⟨at0, at1, at2, at3, at4, hat, htat, hatv⟩⟩
  have hxy_a : a.y.alloc ≠ ge.x.alloc := by
    rcases hdisj with rfl | hd
    · exact hxy.symm
    · exact fun e => hd.1 (e ▸ Or.inr (Or.inl rfl))
  have hxz_a : a.z.alloc ≠ ge.x.alloc := by
    rcases hdisj with rfl | hd
    · exact hxz.symm
    · exact fun e => hd.1 (e ▸ Or.inr (Or.inr (Or.inl rfl)))
  have hxt_a : a.t.alloc ≠ ge.x.alloc := by
    rcases hdisj with rfl | hd
    · exact hxt.symm
    · exact fun e => hd.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  have hyz_a : a.z.alloc ≠ ge.y.alloc := by
    rcases hdisj with rfl | hd
    · exact hyz.symm
    · exact fun e => hd.2.1 (e ▸ Or.inr (Or.inr (Or.inl rfl)))
  have hyt_a : a.t.alloc ≠ ge.y.alloc := by
    rcases hdisj with rfl | hd
    · exact hyt.symm
    · exact fun e => hd.2.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  have hzt_a : a.t.alloc ≠ ge.z.alloc := by
    rcases hdisj with rfl | hd
    · exact hzt.symm
    · exact fun e => hd.2.2.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨h1, hs1, hgx1, f1, rx0, rx1, rx2, rx3, rx4, hrx1, htrx1, hrxsum⟩ :=
    field_fe_carry_opp_spec h ge.x a.x ax0 ax1 ax2 ax3 ax4 hgx hax htax
  obtain ⟨h2, hs2, hgy2, f2, hry2⟩ := field_fe_set_spec h1 ge.y a.y ay0 ay1 ay2 ay3 ay4
    (feAlloc_of_frame hgy (f1 _ hxy.symm)) (feAt_of_frame hay (f1 _ hxy_a))
  obtain ⟨h3, hs3, hgz3, f3, hrz3⟩ := field_fe_set_spec h2 ge.z a.z az0 az1 az2 az3 az4
    (feAlloc_of_frame hgz ((f2 _ hyz.symm).trans (f1 _ hxz.symm)))
    (feAt_of_frame haz ((f2 _ hyz_a).trans (f1 _ hxz_a)))
  obtain ⟨h4, hs4, hgt4, f4, rt0, rt1, rt2, rt3, rt4, hrt4, htrt4, hrtsum⟩ :=
    field_fe_carry_opp_spec h3 ge.t a.t at0 at1 at2 at3 at4
    (feAlloc_of_frame hgt ((f3 _ hzt.symm).trans ((f2 _ hyt.symm).trans (f1 _ hxt.symm))))
    (feAt_of_frame hat ((f3 _ hzt_a).trans ((f2 _ hyt_a).trans (f1 _ hxt_a)))) htat
  have hmod_neg : ∀ (r v : Nat), (r + v) % p25519 = 0 → r % p25519 = modSubP 0 v % p25519 := by
    intro r v hsum
    apply nat_mod_eq_of_int_mod_eq
    rw [modSubP_int 0 v]
    apply int_mod_eq_of_sub_zero
    have h1 : ((r : Int) - ((0 : Nat) - (v : Int))) = ((r + v : Nat) : Int) := by omega
    rw [h1, ← Int.natCast_emod, hsum]; rfl
  refine ⟨h4, ?_, ?_, ?_,
    { X := eval51 rx0 rx1 rx2 rx3 rx4, Y := P.Y, Z := P.Z, T := eval51 rt0 rt1 rt2 rt3 rt4 },
    ?_, ?_⟩
  · unfold ge_negate; simp only [hs1, hs2, hs3, hs4, bind_ok_eq]; rfl
  · exact ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩,
      feAlloc_of_frame hgx1 ((f4 _ hxt).trans ((f3 _ hxz).trans (f2 _ hxy))),
      feAlloc_of_frame hgy2 ((f4 _ hyt).trans (f3 _ hyz)),
      feAlloc_of_frame hgz3 (f4 _ hzt), hgt4⟩
  · intro k hk
    rw [f4 k (fun e => hk (Or.inr (Or.inr (Or.inr e)))),
        f3 k (fun e => hk (Or.inr (Or.inr (Or.inl e)))),
        f2 k (fun e => hk (Or.inr (Or.inl e))),
        f1 k (fun e => hk (Or.inl e))]
  · exact ⟨⟨rx0, rx1, rx2, rx3, rx4, feAt_of_frame hrx1 ((f4 _ hxt).trans ((f3 _ hxz).trans (f2 _ hxy))), htrx1, rfl⟩,
           ⟨ay0, ay1, ay2, ay3, ay4, feAt_of_frame hry2 ((f4 _ hyt).trans (f3 _ hyz)), htay, hayv⟩,
           ⟨az0, az1, az2, az3, az4, feAt_of_frame hrz3 (f4 _ hzt), htaz, hazv⟩,
           ⟨rt0, rt1, rt2, rt3, rt4, hrt4, htrt4, rfl⟩⟩
  · rw [haxv] at hrxsum; rw [hatv] at hrtsum
    exact ⟨hmod_neg _ _ hrxsum, (Nat.mod_mod _ _).symm, (Nat.mod_mod _ _).symm, hmod_neg _ _ hrtsum⟩

theorem ge_cond_assign_spec (h : SepHeap) (ge a : Group_Element) (ctrl : I64) (P Q : ExtPt)
    (hge : geAlloc h ge) (hP : geAt h ge P) (hQ : geAt h a Q)
    (hdisj : ge = a ∨ geDisjointFrom ge (geAllocMem a))
    (hctrl : ctrl = (0 : I64) ∨ ctrl = (1 : I64)) :
    ∃ h', ge_cond_assign h ge a ctrl = .ok h' ∧ geAlloc h' ge ∧
      (∀ k, ¬ geAllocMem ge k → h' k = h k) ∧
      geAt h' ge (if ctrl == (0 : I64) then P else Q) := by
  rcases hge with ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩, hgx, hgy, hgz, hgt⟩
  rcases hP with ⟨⟨px0, px1, px2, px3, px4, hpx, htpx, hpxv⟩,
                  ⟨py0, py1, py2, py3, py4, hpy, htpy, hpyv⟩,
                  ⟨pz0, pz1, pz2, pz3, pz4, hpz, htpz, hpzv⟩,
                  ⟨pt0, pt1, pt2, pt3, pt4, hpt, htpt, hptv⟩⟩
  rcases hQ with ⟨⟨qx0, qx1, qx2, qx3, qx4, hqx, htqx, hqxv⟩,
                  ⟨qy0, qy1, qy2, qy3, qy4, hqy, htqy, hqyv⟩,
                  ⟨qz0, qz1, qz2, qz3, qz4, hqz, htqz, hqzv⟩,
                  ⟨qt0, qt1, qt2, qt3, qt4, hqt, htqt, hqtv⟩⟩
  have hxy_a : a.y.alloc ≠ ge.x.alloc := by
    rcases hdisj with rfl | hd
    · exact hxy.symm
    · exact fun e => hd.1 (e ▸ Or.inr (Or.inl rfl))
  have hxz_a : a.z.alloc ≠ ge.x.alloc := by
    rcases hdisj with rfl | hd
    · exact hxz.symm
    · exact fun e => hd.1 (e ▸ Or.inr (Or.inr (Or.inl rfl)))
  have hxt_a : a.t.alloc ≠ ge.x.alloc := by
    rcases hdisj with rfl | hd
    · exact hxt.symm
    · exact fun e => hd.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  have hyz_a : a.z.alloc ≠ ge.y.alloc := by
    rcases hdisj with rfl | hd
    · exact hyz.symm
    · exact fun e => hd.2.1 (e ▸ Or.inr (Or.inr (Or.inl rfl)))
  have hyt_a : a.t.alloc ≠ ge.y.alloc := by
    rcases hdisj with rfl | hd
    · exact hyt.symm
    · exact fun e => hd.2.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  have hzt_a : a.t.alloc ≠ ge.z.alloc := by
    rcases hdisj with rfl | hd
    · exact hzt.symm
    · exact fun e => hd.2.2.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨h1, hs1, hgx1, f1, hrx1⟩ := field_fe_cond_assign_spec h ge.x a.x ctrl
    px0 px1 px2 px3 px4 qx0 qx1 qx2 qx3 qx4 hgx hpx hqx hctrl
  obtain ⟨h2, hs2, hgy2, f2, hry2⟩ := field_fe_cond_assign_spec h1 ge.y a.y ctrl
    py0 py1 py2 py3 py4 qy0 qy1 qy2 qy3 qy4
    (feAlloc_of_frame hgy (f1 _ hxy.symm)) (feAt_of_frame hpy (f1 _ hxy.symm))
    (feAt_of_frame hqy (f1 _ hxy_a)) hctrl
  obtain ⟨h3, hs3, hgz3, f3, hrz3⟩ := field_fe_cond_assign_spec h2 ge.z a.z ctrl
    pz0 pz1 pz2 pz3 pz4 qz0 qz1 qz2 qz3 qz4
    (feAlloc_of_frame hgz ((f2 _ hyz.symm).trans (f1 _ hxz.symm)))
    (feAt_of_frame hpz ((f2 _ hyz.symm).trans (f1 _ hxz.symm)))
    (feAt_of_frame hqz ((f2 _ hyz_a).trans (f1 _ hxz_a))) hctrl
  obtain ⟨h4, hs4, hgt4, f4, hrt4⟩ := field_fe_cond_assign_spec h3 ge.t a.t ctrl
    pt0 pt1 pt2 pt3 pt4 qt0 qt1 qt2 qt3 qt4
    (feAlloc_of_frame hgt ((f3 _ hzt.symm).trans ((f2 _ hyt.symm).trans (f1 _ hxt.symm))))
    (feAt_of_frame hpt ((f3 _ hzt.symm).trans ((f2 _ hyt.symm).trans (f1 _ hxt.symm))))
    (feAt_of_frame hqt ((f3 _ hzt_a).trans ((f2 _ hyt_a).trans (f1 _ hxt_a)))) hctrl
  refine ⟨h4, ?_, ?_, ?_, ?_⟩
  · unfold ge_cond_assign; simp only [hs1, hs2, hs3, hs4, bind_ok_eq]; rfl
  · exact ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩,
      feAlloc_of_frame hgx1 ((f4 _ hxt).trans ((f3 _ hxz).trans (f2 _ hxy))),
      feAlloc_of_frame hgy2 ((f4 _ hyt).trans (f3 _ hyz)),
      feAlloc_of_frame hgz3 (f4 _ hzt), hgt4⟩
  · intro k hk
    rw [f4 k (fun e => hk (Or.inr (Or.inr (Or.inr e)))),
        f3 k (fun e => hk (Or.inr (Or.inr (Or.inl e)))),
        f2 k (fun e => hk (Or.inr (Or.inl e))),
        f1 k (fun e => hk (Or.inl e))]
  · rcases hctrl with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hrx1 hry2 hrz3 hrt4 ⊢
      exact ⟨⟨px0, px1, px2, px3, px4, feAt_of_frame hrx1 ((f4 _ hxt).trans ((f3 _ hxz).trans (f2 _ hxy))), htpx, hpxv⟩,
             ⟨py0, py1, py2, py3, py4, feAt_of_frame hry2 ((f4 _ hyt).trans (f3 _ hyz)), htpy, hpyv⟩,
             ⟨pz0, pz1, pz2, pz3, pz4, feAt_of_frame hrz3 (f4 _ hzt), htpz, hpzv⟩,
             ⟨pt0, pt1, pt2, pt3, pt4, hrt4, htpt, hptv⟩⟩
    · have hne0 : ((1 : I64) == (0 : I64)) = false := by decide
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hrx1 hry2 hrz3 hrt4 ⊢
      exact ⟨⟨qx0, qx1, qx2, qx3, qx4, feAt_of_frame hrx1 ((f4 _ hxt).trans ((f3 _ hxz).trans (f2 _ hxy))), htqx, hqxv⟩,
             ⟨qy0, qy1, qy2, qy3, qy4, feAt_of_frame hry2 ((f4 _ hyt).trans (f3 _ hyz)), htqy, hqyv⟩,
             ⟨qz0, qz1, qz2, qz3, qz4, feAt_of_frame hrz3 (f4 _ hzt), htqz, hqzv⟩,
             ⟨qt0, qt1, qt2, qt3, qt4, hrt4, htqt, hqtv⟩⟩

theorem ge_cond_select_spec (h : SepHeap) (ge a b : Group_Element) (ctrl : I64) (P Q : ExtPt)
    (hge : geAlloc h ge) (hP : geAt h a P) (hQ : geAt h b Q)
    (hda : ge = a ∨ geDisjointFrom ge (geAllocMem a))
    (hdb : ge = b ∨ geDisjointFrom ge (geAllocMem b))
    (hctrl : ctrl = (0 : I64) ∨ ctrl = (1 : I64)) :
    ∃ h', ge_cond_select h ge a b ctrl = .ok h' ∧ geAlloc h' ge ∧
      (∀ k, ¬ geAllocMem ge k → h' k = h k) ∧
      geAt h' ge (if ctrl == (0 : I64) then P else Q) := by
  rcases hge with ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩, hgx, hgy, hgz, hgt⟩
  rcases hP with ⟨⟨px0, px1, px2, px3, px4, hpx, htpx, hpxv⟩,
                  ⟨py0, py1, py2, py3, py4, hpy, htpy, hpyv⟩,
                  ⟨pz0, pz1, pz2, pz3, pz4, hpz, htpz, hpzv⟩,
                  ⟨pt0, pt1, pt2, pt3, pt4, hpt, htpt, hptv⟩⟩
  rcases hQ with ⟨⟨qx0, qx1, qx2, qx3, qx4, hqx, htqx, hqxv⟩,
                  ⟨qy0, qy1, qy2, qy3, qy4, hqy, htqy, hqyv⟩,
                  ⟨qz0, qz1, qz2, qz3, qz4, hqz, htqz, hqzv⟩,
                  ⟨qt0, qt1, qt2, qt3, qt4, hqt, htqt, hqtv⟩⟩
  have hfield : ∀ (g : Group_Element), (ge = g ∨ geDisjointFrom ge (geAllocMem g)) →
      g.y.alloc ≠ ge.x.alloc ∧ g.z.alloc ≠ ge.x.alloc ∧ g.t.alloc ≠ ge.x.alloc ∧
      g.z.alloc ≠ ge.y.alloc ∧ g.t.alloc ≠ ge.y.alloc ∧ g.t.alloc ≠ ge.z.alloc := by
    intro g hd; rcases hd with rfl | hdisj
    · exact ⟨hxy.symm, hxz.symm, hxt.symm, hyz.symm, hyt.symm, hzt.symm⟩
    · exact ⟨fun e => hdisj.1 (e ▸ Or.inr (Or.inl rfl)),
             fun e => hdisj.1 (e ▸ Or.inr (Or.inr (Or.inl rfl))),
             fun e => hdisj.1 (e ▸ Or.inr (Or.inr (Or.inr rfl))),
             fun e => hdisj.2.1 (e ▸ Or.inr (Or.inr (Or.inl rfl))),
             fun e => hdisj.2.1 (e ▸ Or.inr (Or.inr (Or.inr rfl))),
             fun e => hdisj.2.2.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))⟩
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := hfield a hda
  obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := hfield b hdb
  obtain ⟨h1, hs1, hgx1, f1, hrx1⟩ := field_fe_cond_select_spec h ge.x a.x b.x ctrl
    px0 px1 px2 px3 px4 qx0 qx1 qx2 qx3 qx4 hgx hpx hqx hctrl
  obtain ⟨h2, hs2, hgy2, f2, hry2⟩ := field_fe_cond_select_spec h1 ge.y a.y b.y ctrl
    py0 py1 py2 py3 py4 qy0 qy1 qy2 qy3 qy4
    (feAlloc_of_frame hgy (f1 _ hxy.symm)) (feAt_of_frame hpy (f1 _ ha1))
    (feAt_of_frame hqy (f1 _ hb1)) hctrl
  obtain ⟨h3, hs3, hgz3, f3, hrz3⟩ := field_fe_cond_select_spec h2 ge.z a.z b.z ctrl
    pz0 pz1 pz2 pz3 pz4 qz0 qz1 qz2 qz3 qz4
    (feAlloc_of_frame hgz ((f2 _ hyz.symm).trans (f1 _ hxz.symm)))
    (feAt_of_frame hpz ((f2 _ ha4).trans (f1 _ ha2)))
    (feAt_of_frame hqz ((f2 _ hb4).trans (f1 _ hb2))) hctrl
  obtain ⟨h4, hs4, hgt4, f4, hrt4⟩ := field_fe_cond_select_spec h3 ge.t a.t b.t ctrl
    pt0 pt1 pt2 pt3 pt4 qt0 qt1 qt2 qt3 qt4
    (feAlloc_of_frame hgt ((f3 _ hzt.symm).trans ((f2 _ hyt.symm).trans (f1 _ hxt.symm))))
    (feAt_of_frame hpt ((f3 _ ha6).trans ((f2 _ ha5).trans (f1 _ ha3))))
    (feAt_of_frame hqt ((f3 _ hb6).trans ((f2 _ hb5).trans (f1 _ hb3)))) hctrl
  refine ⟨h4, ?_, ?_, ?_, ?_⟩
  · unfold ge_cond_select; simp only [hs1, hs2, hs3, hs4, bind_ok_eq]; rfl
  · exact ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩,
      feAlloc_of_frame hgx1 ((f4 _ hxt).trans ((f3 _ hxz).trans (f2 _ hxy))),
      feAlloc_of_frame hgy2 ((f4 _ hyt).trans (f3 _ hyz)),
      feAlloc_of_frame hgz3 (f4 _ hzt), hgt4⟩
  · intro k hk
    rw [f4 k (fun e => hk (Or.inr (Or.inr (Or.inr e)))),
        f3 k (fun e => hk (Or.inr (Or.inr (Or.inl e)))),
        f2 k (fun e => hk (Or.inr (Or.inl e))),
        f1 k (fun e => hk (Or.inl e))]
  · rcases hctrl with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hrx1 hry2 hrz3 hrt4 ⊢
      exact ⟨⟨px0, px1, px2, px3, px4, feAt_of_frame hrx1 ((f4 _ hxt).trans ((f3 _ hxz).trans (f2 _ hxy))), htpx, hpxv⟩,
             ⟨py0, py1, py2, py3, py4, feAt_of_frame hry2 ((f4 _ hyt).trans (f3 _ hyz)), htpy, hpyv⟩,
             ⟨pz0, pz1, pz2, pz3, pz4, feAt_of_frame hrz3 (f4 _ hzt), htpz, hpzv⟩,
             ⟨pt0, pt1, pt2, pt3, pt4, hrt4, htpt, hptv⟩⟩
    · have hne0 : ((1 : I64) == (0 : I64)) = false := by decide
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hrx1 hry2 hrz3 hrt4 ⊢
      exact ⟨⟨qx0, qx1, qx2, qx3, qx4, feAt_of_frame hrx1 ((f4 _ hxt).trans ((f3 _ hxz).trans (f2 _ hxy))), htqx, hqxv⟩,
             ⟨qy0, qy1, qy2, qy3, qy4, feAt_of_frame hry2 ((f4 _ hyt).trans (f3 _ hyz)), htqy, hqyv⟩,
             ⟨qz0, qz1, qz2, qz3, qz4, feAt_of_frame hrz3 (f4 _ hzt), htqz, hqzv⟩,
             ⟨qt0, qt1, qt2, qt3, qt4, hrt4, htqt, hqtv⟩⟩

theorem ge_cond_negate_spec (h : SepHeap) (stackBase : AllocId) (ge a : Group_Element) (ctrl : I64)
    (P Q : ExtPt)
    (hsf : stackFresh h stackBase 4) (hge : geAlloc h ge) (hP : geAt h ge P) (hQ : geAt h a Q)
    (hctrl : ctrl = (0 : I64) ∨ ctrl = (1 : I64)) :
    ∃ h', ge_cond_negate h stackBase ge a ctrl = .ok h' ∧ geAlloc h' ge ∧
      stackFresh h' stackBase 4 ∧
      (∀ k, ¬ geAllocMem ge k → h' k = h k) ∧
      ∃ R : ExtPt, geAt h' ge R ∧
        extModEq R (if ctrl == (0 : I64) then P else extNeg Q) := by
  have hne_ge : ∀ j < 4, ¬ geAllocMem ge (stackBase + j) := fun j hj => geAlloc_ne_of_none hge (hsf j hj)
  have hne_a : ∀ j < 4, ¬ geAllocMem a (stackBase + j) := fun j hj => geAt_ne_of_none hQ (hsf j hj)
  obtain ⟨h1, h2, h3, h4, ha0, ha1, ha2, ha3, htmpAlloc4, f04⟩ := alloc_ge_stack hsf
  let tmp : Group_Element :=
    { x := { alloc := stackBase + 0, offset := (0 : I64) },
      y := { alloc := stackBase + 1, offset := (0 : I64) },
      z := { alloc := stackBase + 2, offset := (0 : I64) },
      t := { alloc := stackBase + 3, offset := (0 : I64) } }
  have htmp_ne_a : geDisjointFrom tmp (geAllocMem a) :=
    ⟨hne_a 0 (by decide), hne_a 1 (by decide), hne_a 2 (by decide), hne_a 3 (by decide)⟩
  have hge_ne_tmp : geDisjointFrom ge (geAllocMem tmp) := geDisjointFrom_stack4 hne_ge
  have ha4 := geAt_of_frame hQ fun k hk => f04 k fun j hj e => hne_a j hj (e ▸ hk)
  obtain ⟨h5, hneg, htmpAlloc5, f5, Qneg, htmpAt5, hQnegMod⟩ :=
    ge_negate_spec h4 tmp a Q htmpAlloc4 ha4 (Or.inr htmp_ne_a)
  have hge_ntmp_k : ∀ k, geAllocMem ge k → ¬ geAllocMem tmp k := by
    intro k hk ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hne_ge 0 (by decide) hk
    · exact hne_ge 1 (by decide) hk
    · exact hne_ge 2 (by decide) hk
    · exact hne_ge 3 (by decide) hk
  have hge5 := geAlloc_of_frame hge fun k hk =>
    (f5 k (hge_ntmp_k k hk)).trans (f04 k fun j hj e => hne_ge j hj (e ▸ hk))
  have hP5 := geAt_of_frame hP fun k hk =>
    (f5 k (hge_ntmp_k k hk)).trans (f04 k fun j hj e => hne_ge j hj (e ▸ hk))
  obtain ⟨h6, hca, hge6, f6, hgeAt6⟩ :=
    ge_cond_assign_spec h5 ge tmp ctrl P Qneg hge5 hP5 htmpAt5 (Or.inr hge_ne_tmp) hctrl
  have htmpAlloc6 := geAlloc_of_frame htmpAlloc5 fun k hk => f6 k fun hg => hge_ntmp_k k hg hk
  obtain ⟨h7, hclr, htmpAlloc7, f7⟩ := ge_clear_spec h6 tmp htmpAlloc6
  obtain ⟨h8, h9, h10, h11, hf3, hf2, hf1, hf0, hsf11, ffr⟩ := free_ge_stack htmpAlloc7
  have hfr_6_11 : ∀ k, (∀ j : Nat, j < 4 → k ≠ stackBase + j) → h11 k = h6 k := fun k hall => by
    have hnt : ¬ geAllocMem tmp k := by
      rintro (rfl | rfl | rfl | rfl)
      · exact hall 0 (by decide) rfl
      · exact hall 1 (by decide) rfl
      · exact hall 2 (by decide) rfl
      · exact hall 3 (by decide) rfl
    rw [ffr k hall, f7 k hnt]
  refine ⟨h11, ?_,
    geAlloc_of_frame hge6 (fun k hk => hfr_6_11 k fun j hj e => hne_ge j hj (e ▸ hk)),
    hsf11, ?_,
    if ctrl == (0 : I64) then P else Qneg,
    geAt_of_frame hgeAt6 (fun k hk => hfr_6_11 k fun j hj e => hne_ge j hj (e ▸ hk)), ?_⟩
  · unfold ge_cond_negate
    dsimp only [tmp] at hneg hca hclr
    simp only [ha0, ha1, ha2, ha3, hneg, hca, hclr, hf3, hf2, hf1, hf0, bind_ok_eq]; rfl
  · intro k hk
    by_cases hsl : ∃ j : Nat, j < 4 ∧ k = stackBase + j
    · rcases hsl with ⟨j, hj, rfl⟩; rw [hsf11 j hj, hsf j hj]
    · have hall : ∀ j : Nat, j < 4 → k ≠ stackBase + j := fun j hj e => hsl ⟨j, hj, e⟩
      have hnt : ¬ geAllocMem tmp k := by
        rintro (rfl | rfl | rfl | rfl)
        · exact hall 0 (by decide) rfl
        · exact hall 1 (by decide) rfl
        · exact hall 2 (by decide) rfl
        · exact hall 3 (by decide) rfl
      rw [hfr_6_11 k hall, f6 k hk, f5 k hnt, f04 k hall]
  · rcases hctrl with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte]; exact ⟨rfl, rfl, rfl, rfl⟩
    · have hne0 : ((1 : I64) == (0 : I64)) = false := by decide
      simp only [hne0, Bool.false_eq_true, ↓reduceIte]; exact hQnegMod

theorem ge_addend_set_spec (h : SepHeap) (stackBase : AllocId)
    (ge_a : Addend_Group_Element) (ge : Group_Element) (P : ExtPt)
    (hsf : stackFresh h stackBase 1)
    (ha : addendAlloc h ge_a) (hP : geAt h ge P)
    (hdisj : geDisjointFrom ge (addendAllocMem ge_a)) :
    ∃ h', ge_addend_set h stackBase ge_a ge = .ok h' ∧ addendAlloc h' ge_a ∧
      stackFresh h' stackBase 1 ∧
      (∀ k, ¬ addendAllocMem ge_a k → h' k = h k) ∧
      ∃ t1 t3 t4 t5 : Nat, addendAt h' ge_a t1 t3 t4 t5 ∧
        t1 % p25519 = modSubP P.Y P.X ∧
        t3 % p25519 = (P.Y + P.X) % p25519 ∧
        t4 % p25519 = (ed25519D2 * P.T) % p25519 ∧
        t5 % p25519 = (2 * P.Z) % p25519 := by
  have hne_a : ¬ addendAllocMem ge_a (stackBase + 0) := addendAlloc_ne_of_none ha (hsf 0 (by decide))
  have hne_g : ¬ geAllocMem ge (stackBase + 0) := geAt_ne_of_none hP (hsf 0 (by decide))
  rcases ha with ⟨⟨hd12, hd13, hd14, hd23, hd24, hd34⟩, ha1, ha2, ha3, ha4⟩
  rcases hP with ⟨⟨px0, px1, px2, px3, px4, hpx, htpx, hpxv⟩,
                  ⟨py0, py1, py2, py3, py4, hpy, htpy, hpyv⟩,
                  ⟨pz0, pz1, pz2, pz3, pz4, hpz, htpz, hpzv⟩,
                  ⟨pt0, pt1, pt2, pt3, pt4, hpt, htpt, hptv⟩⟩
  obtain ⟨h1, hro, hroAlloc, hroAt, fro⟩ := allocConstU64Arr_5_spec (h := h) (id := stackBase + 0)
    (1859910466990425 : U64) (932731440258426 : U64) (1072319116312658 : U64)
    (1815898335770999 : U64) (633789495995903 : U64) (hsf 0 (by decide))
  let ro : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  have hroLB : LooseBound (1859910466990425 : U64) (932731440258426 : U64)
      (1072319116312658 : U64) (1815898335770999 : U64) (633789495995903 : U64) :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hroVal : eval51 (1859910466990425 : U64) (932731440258426 : U64) (1072319116312658 : U64)
      (1815898335770999 : U64) (633789495995903 : U64) = ed25519D2 := by decide
  have hgx_ne_ro : ge.x.alloc ≠ stackBase + 0 := fun e => hne_g (e ▸ Or.inl rfl)
  have hgy_ne_ro : ge.y.alloc ≠ stackBase + 0 := fun e => hne_g (e ▸ Or.inr (Or.inl rfl))
  have hgz_ne_ro : ge.z.alloc ≠ stackBase + 0 := fun e => hne_g (e ▸ Or.inr (Or.inr (Or.inl rfl)))
  have hgt_ne_ro : ge.t.alloc ≠ stackBase + 0 := fun e => hne_g (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  have ha1_ne_ro : ge_a.y2_minus_x2.alloc ≠ stackBase + 0 := fun e => hne_a (e ▸ Or.inl rfl)
  have ha2_ne_ro : ge_a.y2_plus_x2.alloc ≠ stackBase + 0 := fun e => hne_a (e ▸ Or.inr (Or.inl rfl))
  have ha3_ne_ro : ge_a.k_times_t2.alloc ≠ stackBase + 0 := fun e => hne_a (e ▸ Or.inr (Or.inr (Or.inl rfl)))
  have ha4_ne_ro : ge_a.two_times_z2.alloc ≠ stackBase + 0 := fun e => hne_a (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨h2, hs1, ha1_2, f2, r10, r11, r12, r13, r14, hr1_2, hlb1, hv1⟩ :=
    field_fe_sub_spec h1 ge_a.y2_minus_x2 ge.y ge.x py0 py1 py2 py3 py4 px0 px1 px2 px3 px4
      (feAlloc_of_frame ha1 (fro _ ha1_ne_ro)) (feAt_of_frame hpy (fro _ hgy_ne_ro))
      (feAt_of_frame hpx (fro _ hgx_ne_ro)) htpy htpx
  obtain ⟨h3, hs2, ha2_3, f3, r20, r21, r22, r23, r24, hr2_3, hlb2, hv2⟩ :=
    field_fe_add_spec h2 ge_a.y2_plus_x2 ge.y ge.x py0 py1 py2 py3 py4 px0 px1 px2 px3 px4
      (feAlloc_of_frame ha2 ((f2 _ hd12.symm).trans (fro _ ha2_ne_ro)))
      (feAt_of_frame hpy ((f2 _ (fun e => hdisj.2.1 (by rw [e]; exact Or.inl rfl))).trans (fro _ hgy_ne_ro)))
      (feAt_of_frame hpx ((f2 _ (fun e => hdisj.1 (by rw [e]; exact Or.inl rfl))).trans (fro _ hgx_ne_ro))) htpy htpx
  obtain ⟨h4, hs3, ha3_4, f4, r30, r31, r32, r33, r34, hr3_4, htb3, hv3⟩ :=
    field_fe_carry_mul_spec h3 ge_a.k_times_t2 ro ge.t _ _ _ _ _ pt0 pt1 pt2 pt3 pt4
      (feAlloc_of_frame ha3 ((f3 _ hd23.symm).trans ((f2 _ hd13.symm).trans (fro _ ha3_ne_ro))))
      (feAt_of_frame hroAt ((f3 _ ha2_ne_ro.symm).trans (f2 _ ha1_ne_ro.symm)))
      (feAt_of_frame hpt ((f3 _ (fun e => hdisj.2.2.2 (by rw [e]; exact Or.inr (Or.inl rfl)))).trans
        ((f2 _ (fun e => hdisj.2.2.2 (by rw [e]; exact Or.inl rfl))).trans (fro _ hgt_ne_ro)))) hroLB (tight_to_loose htpt)
  obtain ⟨h5, hs4, ha4_5, f5, r40, r41, r42, r43, r44, hr4_5, hlb4, hv4⟩ :=
    field_fe_add_spec h4 ge_a.two_times_z2 ge.z ge.z pz0 pz1 pz2 pz3 pz4 pz0 pz1 pz2 pz3 pz4
      (feAlloc_of_frame ha4 ((f4 _ hd34.symm).trans ((f3 _ hd24.symm).trans ((f2 _ hd14.symm).trans (fro _ ha4_ne_ro)))))
      (feAt_of_frame hpz ((f4 _ (fun e => hdisj.2.2.1 (by rw [e]; exact Or.inr (Or.inr (Or.inl rfl))))).trans
        ((f3 _ (fun e => hdisj.2.2.1 (by rw [e]; exact Or.inr (Or.inl rfl)))).trans
        ((f2 _ (fun e => hdisj.2.2.1 (by rw [e]; exact Or.inl rfl))).trans (fro _ hgz_ne_ro)))))
      (feAt_of_frame hpz ((f4 _ (fun e => hdisj.2.2.1 (by rw [e]; exact Or.inr (Or.inr (Or.inl rfl))))).trans
        ((f3 _ (fun e => hdisj.2.2.1 (by rw [e]; exact Or.inr (Or.inl rfl)))).trans
        ((f2 _ (fun e => hdisj.2.2.1 (by rw [e]; exact Or.inl rfl))).trans (fro _ hgz_ne_ro))))) htpz htpz
  have hroAlloc5 : feAlloc h5 ro := feAlloc_of_frame hroAlloc
    ((f5 _ ha4_ne_ro.symm).trans ((f4 _ ha3_ne_ro.symm).trans ((f3 _ ha2_ne_ro.symm).trans (f2 _ ha1_ne_ro.symm))))
  obtain ⟨h6, hfr0, hnone6, f6⟩ := freeBlock_spec (h := h5) (id := stackBase + 0)
    (let ⟨_, b, hl, _⟩ := hroAlloc5; ⟨b, hl⟩)
  refine ⟨h6, ?_, ?_, ?_, ?_,
    eval51 r10 r11 r12 r13 r14, eval51 r20 r21 r22 r23 r24,
    eval51 r30 r31 r32 r33 r34, eval51 r40 r41 r42 r43 r44, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ge_addend_set field_fe_relax_cast
    dsimp only [ro] at hs3
    simp only [pure_bind_eq, hro, hs1, hs2, hs3, hs4, hfr0, bind_ok_eq]; rfl
  · exact ⟨⟨hd12, hd13, hd14, hd23, hd24, hd34⟩,
      feAlloc_of_frame ha1_2 ((f6 _ ha1_ne_ro).trans ((f5 _ hd14).trans ((f4 _ hd13).trans (f3 _ hd12)))),
      feAlloc_of_frame ha2_3 ((f6 _ ha2_ne_ro).trans ((f5 _ hd24).trans (f4 _ hd23))),
      feAlloc_of_frame ha3_4 ((f6 _ ha3_ne_ro).trans (f5 _ hd34)),
      feAlloc_of_frame ha4_5 (f6 _ ha4_ne_ro)⟩
  · intro j hj; have hj0 : j = 0 := Nat.lt_one_iff.mp hj; rw [hj0]; exact hnone6
  · intro k hk
    by_cases hk0 : k = stackBase + 0
    · rw [hk0, hnone6, hsf 0 (by decide)]
    · rw [f6 k hk0,
          f5 k (fun e => hk (Or.inr (Or.inr (Or.inr e)))),
          f4 k (fun e => hk (Or.inr (Or.inr (Or.inl e)))),
          f3 k (fun e => hk (Or.inr (Or.inl e))),
          f2 k (fun e => hk (Or.inl e)), fro k hk0]
  · exact ⟨⟨r10, r11, r12, r13, r14, feAt_of_frame hr1_2 ((f6 _ ha1_ne_ro).trans ((f5 _ hd14).trans ((f4 _ hd13).trans (f3 _ hd12)))), hlb1, rfl⟩,
           ⟨r20, r21, r22, r23, r24, feAt_of_frame hr2_3 ((f6 _ ha2_ne_ro).trans ((f5 _ hd24).trans (f4 _ hd23))), hlb2, rfl⟩,
           ⟨r30, r31, r32, r33, r34, feAt_of_frame hr3_4 ((f6 _ ha3_ne_ro).trans (f5 _ hd34)), htb3, rfl⟩,
           ⟨r40, r41, r42, r43, r44, feAt_of_frame hr4_5 (f6 _ ha4_ne_ro), hlb4, rfl⟩⟩
  · rw [hpxv, hpyv] at hv1; exact mod_eq_of_add_eq hv1
  · rw [hv2, hpyv, hpxv]
  · rw [hv3, hroVal, hptv]
  · rw [hv4, hpzv]; congr 1; omega

theorem ge_addend_conditional_assign_spec (h : SepHeap)
    (ge_a a : Addend_Group_Element) (ctrl : I64)
    (u1 u3 u4 u5 v1 v3 v4 v5 : Nat)
    (ha : addendAlloc h ge_a)
    (hU : addendAt h ge_a u1 u3 u4 u5) (hV : addendAt h a v1 v3 v4 v5)
    (hdisj : ge_a = a ∨
      (¬ addendAllocMem a ge_a.y2_minus_x2.alloc ∧ ¬ addendAllocMem a ge_a.y2_plus_x2.alloc ∧
       ¬ addendAllocMem a ge_a.k_times_t2.alloc ∧ ¬ addendAllocMem a ge_a.two_times_z2.alloc))
    (hctrl : ctrl = (0 : I64) ∨ ctrl = (1 : I64)) :
    ∃ h', ge_addend_conditional_assign h ge_a a ctrl = .ok h' ∧ addendAlloc h' ge_a ∧
      (∀ k, ¬ addendAllocMem ge_a k → h' k = h k) ∧
      addendAt h' ge_a
        (if ctrl == (0 : I64) then u1 else v1)
        (if ctrl == (0 : I64) then u3 else v3)
        (if ctrl == (0 : I64) then u4 else v4)
        (if ctrl == (0 : I64) then u5 else v5) := by
  rcases ha with ⟨⟨hd12, hd13, hd14, hd23, hd24, hd34⟩, ha1, ha2, ha3, ha4⟩
  rcases hU with ⟨⟨u10, u11, u12, u13, u14, hu1, hlu1, hu1v⟩,
                  ⟨u20, u21, u22, u23, u24, hu2, hlu2, hu2v⟩,
                  ⟨u30, u31, u32, u33, u34, hu3, htu3, hu3v⟩,
                  ⟨u40, u41, u42, u43, u44, hu4, hlu4, hu4v⟩⟩
  rcases hV with ⟨⟨v10, v11, v12, v13, v14, hv1, hlv1, hv1v⟩,
                  ⟨v20, v21, v22, v23, v24, hv2, hlv2, hv2v⟩,
                  ⟨v30, v31, v32, v33, v34, hv3, htv3, hv3v⟩,
                  ⟨v40, v41, v42, v43, v44, hv4, hlv4, hv4v⟩⟩
  have h12' : a.y2_plus_x2.alloc ≠ ge_a.y2_minus_x2.alloc := by
    rcases hdisj with rfl | hd
    · exact hd12.symm
    · exact fun e => hd.1 (e ▸ Or.inr (Or.inl rfl))
  have h13' : a.k_times_t2.alloc ≠ ge_a.y2_minus_x2.alloc := by
    rcases hdisj with rfl | hd
    · exact hd13.symm
    · exact fun e => hd.1 (e ▸ Or.inr (Or.inr (Or.inl rfl)))
  have h14' : a.two_times_z2.alloc ≠ ge_a.y2_minus_x2.alloc := by
    rcases hdisj with rfl | hd
    · exact hd14.symm
    · exact fun e => hd.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  have h23' : a.k_times_t2.alloc ≠ ge_a.y2_plus_x2.alloc := by
    rcases hdisj with rfl | hd
    · exact hd23.symm
    · exact fun e => hd.2.1 (e ▸ Or.inr (Or.inr (Or.inl rfl)))
  have h24' : a.two_times_z2.alloc ≠ ge_a.y2_plus_x2.alloc := by
    rcases hdisj with rfl | hd
    · exact hd24.symm
    · exact fun e => hd.2.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  have h34' : a.two_times_z2.alloc ≠ ge_a.k_times_t2.alloc := by
    rcases hdisj with rfl | hd
    · exact hd34.symm
    · exact fun e => hd.2.2.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨h1, hs1, ha1_1, f1, hr1⟩ := field_fe_cond_select_spec h ge_a.y2_minus_x2 ge_a.y2_minus_x2 a.y2_minus_x2 ctrl
    u10 u11 u12 u13 u14 v10 v11 v12 v13 v14 ha1 hu1 hv1 hctrl
  obtain ⟨h2, hs2, ha2_2, f2, hr2⟩ := field_fe_cond_select_spec h1 ge_a.y2_plus_x2 ge_a.y2_plus_x2 a.y2_plus_x2 ctrl
    u20 u21 u22 u23 u24 v20 v21 v22 v23 v24
    (feAlloc_of_frame ha2 (f1 _ hd12.symm)) (feAt_of_frame hu2 (f1 _ hd12.symm))
    (feAt_of_frame hv2 (f1 _ h12')) hctrl
  obtain ⟨h3, hs3, ha3_3, f3, hr3⟩ := field_fe_cond_select_spec h2 ge_a.k_times_t2 ge_a.k_times_t2 a.k_times_t2 ctrl
    u30 u31 u32 u33 u34 v30 v31 v32 v33 v34
    (feAlloc_of_frame ha3 ((f2 _ hd23.symm).trans (f1 _ hd13.symm)))
    (feAt_of_frame hu3 ((f2 _ hd23.symm).trans (f1 _ hd13.symm)))
    (feAt_of_frame hv3 ((f2 _ h23').trans (f1 _ h13'))) hctrl
  obtain ⟨h4, hs4, ha4_4, f4, hr4⟩ := field_fe_cond_select_spec h3 ge_a.two_times_z2 ge_a.two_times_z2 a.two_times_z2 ctrl
    u40 u41 u42 u43 u44 v40 v41 v42 v43 v44
    (feAlloc_of_frame ha4 ((f3 _ hd34.symm).trans ((f2 _ hd24.symm).trans (f1 _ hd14.symm))))
    (feAt_of_frame hu4 ((f3 _ hd34.symm).trans ((f2 _ hd24.symm).trans (f1 _ hd14.symm))))
    (feAt_of_frame hv4 ((f3 _ h34').trans ((f2 _ h24').trans (f1 _ h14')))) hctrl
  refine ⟨h4, ?_, ?_, ?_, ?_⟩
  · unfold ge_addend_conditional_assign; simp only [hs1, hs2, hs3, hs4, bind_ok_eq]; rfl
  · exact ⟨⟨hd12, hd13, hd14, hd23, hd24, hd34⟩,
      feAlloc_of_frame ha1_1 ((f4 _ hd14).trans ((f3 _ hd13).trans (f2 _ hd12))),
      feAlloc_of_frame ha2_2 ((f4 _ hd24).trans (f3 _ hd23)),
      feAlloc_of_frame ha3_3 (f4 _ hd34), ha4_4⟩
  · intro k hk
    rw [f4 k (fun e => hk (Or.inr (Or.inr (Or.inr e)))),
        f3 k (fun e => hk (Or.inr (Or.inr (Or.inl e)))),
        f2 k (fun e => hk (Or.inr (Or.inl e))),
        f1 k (fun e => hk (Or.inl e))]
  · rcases hctrl with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hr1 hr2 hr3 hr4 ⊢
      exact ⟨⟨u10, u11, u12, u13, u14, feAt_of_frame hr1 ((f4 _ hd14).trans ((f3 _ hd13).trans (f2 _ hd12))), hlu1, hu1v⟩,
             ⟨u20, u21, u22, u23, u24, feAt_of_frame hr2 ((f4 _ hd24).trans (f3 _ hd23)), hlu2, hu2v⟩,
             ⟨u30, u31, u32, u33, u34, feAt_of_frame hr3 (f4 _ hd34), htu3, hu3v⟩,
             ⟨u40, u41, u42, u43, u44, hr4, hlu4, hu4v⟩⟩
    · have hne0 : ((1 : I64) == (0 : I64)) = false := by decide
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hr1 hr2 hr3 hr4 ⊢
      exact ⟨⟨v10, v11, v12, v13, v14, feAt_of_frame hr1 ((f4 _ hd14).trans ((f3 _ hd13).trans (f2 _ hd12))), hlv1, hv1v⟩,
             ⟨v20, v21, v22, v23, v24, feAt_of_frame hr2 ((f4 _ hd24).trans (f3 _ hd23)), hlv2, hv2v⟩,
             ⟨v30, v31, v32, v33, v34, feAt_of_frame hr3 (f4 _ hd34), htv3, hv3v⟩,
             ⟨v40, v41, v42, v43, v44, hr4, hlv4, hv4v⟩⟩

private theorem list_nodup_ne {l : List AllocId} (hn : l.Nodup) {i j : Nat}
    (hi : i < l.length) (hj : j < l.length) (hij : i ≠ j) : l[i] ≠ l[j] := by
  induction l generalizing i j with
  | nil => exact False.elim (Nat.not_lt_zero _ hi)
  | cons a xs ih =>
    rw [List.nodup_cons] at hn
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hij rfl)
      | succ j' =>
        intro heq
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hmem : xs[j']'(Nat.lt_of_succ_lt_succ hj) ∈ xs := List.getElem_mem _
        exact hn.1 (by rw [heq]; exact hmem)
    | succ i' =>
      cases j with
      | zero =>
        intro heq
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        have hmem : xs[i']'(Nat.lt_of_succ_lt_succ hi) ∈ xs := List.getElem_mem _
        exact hn.1 (by rw [← heq]; exact hmem)
      | succ j' =>
        exact ih hn.2 (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) (by omega)

theorem ge_add_addend_spec (h : SepHeap) (ge a : Group_Element) (b : Addend_Group_Element)
    (scratch : Add_Scratch) (P Q : ExtPt) (t1 t3 t4 t5 : Nat)
    (hge : geAlloc h ge) (hP : geAt h a P) (hB : addendAt h b t1 t3 t4 t5)
    (hscr : addScratchAlloc h scratch)
    (hdisj_ge : geDisjointFrom ge (addScratchAllocMem scratch))
    (hdisj_a : geDisjointFrom a (addScratchAllocMem scratch))
    (hdisj_b : ¬ addScratchAllocMem scratch b.y2_minus_x2.alloc ∧
               ¬ addScratchAllocMem scratch b.y2_plus_x2.alloc ∧
               ¬ addScratchAllocMem scratch b.k_times_t2.alloc ∧
               ¬ addScratchAllocMem scratch b.two_times_z2.alloc)
    (ht1 : t1 % p25519 = modSubP Q.Y Q.X)
    (ht3 : t3 % p25519 = (Q.Y + Q.X) % p25519)
    (ht4 : t4 % p25519 = (ed25519D2 * Q.T) % p25519)
    (ht5 : t5 % p25519 = (2 * Q.Z) % p25519) :
    ∃ h', ge_add_addend h ge a b scratch = .ok h' ∧
      geAlloc h' ge ∧ addScratchAlloc h' scratch ∧
      (∀ k, ¬ geAllocMem ge k → ¬ addScratchAllocMem scratch k → h' k = h k) ∧
      ∃ R : ExtPt, geAt h' ge R ∧ extModEq R (extAdd P Q) := by
  rcases hge with ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩, hgx, hgy, hgz, hgt⟩
  rcases hP with ⟨⟨ax0, ax1, ax2, ax3, ax4, hax, htax, haxv⟩,
                  ⟨ay0, ay1, ay2, ay3, ay4, hay, htay, hayv⟩,
                  ⟨az0, az1, az2, az3, az4, haz, htaz, hazv⟩,
                  ⟨at0, at1, at2, at3, at4, hat, htat, hatv⟩⟩
  rcases hB with ⟨⟨b10, b11, b12, b13, b14, hb1, hlb1, hb1v⟩,
                  ⟨b20, b21, b22, b23, b24, hb2, hlb2, hb2v⟩,
                  ⟨b30, b31, b32, b33, b34, hb3, htb3, hb3v⟩,
                  ⟨b40, b41, b42, b43, b44, hb4, hlb4, hb4v⟩⟩
  rcases hscr with ⟨hnodup, hallscr⟩
  have hscrA : feAlloc h scratch.A := hallscr _ (by simp [addScratchList])
  have hscrB : feAlloc h scratch.B := hallscr _ (by simp [addScratchList])
  have hscrC : feAlloc h scratch.C := hallscr _ (by simp [addScratchList])
  have hscrD : feAlloc h scratch.D := hallscr _ (by simp [addScratchList])
  have hscrE : feAlloc h scratch.E := hallscr _ (by simp [addScratchList])
  have hscrF : feAlloc h scratch.F := hallscr _ (by simp [addScratchList])
  have hscrG : feAlloc h scratch.G := hallscr _ (by simp [addScratchList])
  have hscrH : feAlloc h scratch.H := hallscr _ (by simp [addScratchList])
  have hscrt0 : feAlloc h scratch.t0 := hallscr _ (by simp [addScratchList])
  have hscrt2 : feAlloc h scratch.t2 := hallscr _ (by simp [addScratchList])
  have hne_s : ∀ (i j : Nat) (hi : i < 10) (hj : j < 10), i ≠ j →
      ((addScratchList scratch).map Ptr.alloc)[i]'(by simp [addScratchList]; omega) ≠
      ((addScratchList scratch).map Ptr.alloc)[j]'(by simp [addScratchList]; omega) :=
    fun i j hi hj hij => list_nodup_ne hnodup (by simp [addScratchList]; omega) (by simp [addScratchList]; omega) hij
  have hmem_s : ∀ p ∈ addScratchList scratch, addScratchAllocMem scratch p.alloc :=
    fun p hp => List.mem_map_of_mem hp
  have hne_a_s : ∀ p ∈ addScratchList scratch,
      a.x.alloc ≠ p.alloc ∧ a.y.alloc ≠ p.alloc ∧ a.z.alloc ≠ p.alloc ∧ a.t.alloc ≠ p.alloc :=
    fun p hp => ⟨fun e => hdisj_a.1 (e ▸ hmem_s p hp), fun e => hdisj_a.2.1 (e ▸ hmem_s p hp),
                 fun e => hdisj_a.2.2.1 (e ▸ hmem_s p hp), fun e => hdisj_a.2.2.2 (e ▸ hmem_s p hp)⟩
  have hne_ge_s : ∀ p ∈ addScratchList scratch,
      ge.x.alloc ≠ p.alloc ∧ ge.y.alloc ≠ p.alloc ∧ ge.z.alloc ≠ p.alloc ∧ ge.t.alloc ≠ p.alloc :=
    fun p hp => ⟨fun e => hdisj_ge.1 (e ▸ hmem_s p hp), fun e => hdisj_ge.2.1 (e ▸ hmem_s p hp),
                 fun e => hdisj_ge.2.2.1 (e ▸ hmem_s p hp), fun e => hdisj_ge.2.2.2 (e ▸ hmem_s p hp)⟩
  have hne_b_s : ∀ p ∈ addScratchList scratch,
      b.y2_minus_x2.alloc ≠ p.alloc ∧ b.y2_plus_x2.alloc ≠ p.alloc ∧
      b.k_times_t2.alloc ≠ p.alloc ∧ b.two_times_z2.alloc ≠ p.alloc :=
    fun p hp => ⟨fun e => hdisj_b.1 (e ▸ hmem_s p hp), fun e => hdisj_b.2.1 (e ▸ hmem_s p hp),
                 fun e => hdisj_b.2.2.1 (e ▸ hmem_s p hp), fun e => hdisj_b.2.2.2 (e ▸ hmem_s p hp)⟩
  -- Step 1: t0 = a.y - a.x
  obtain ⟨h1, s1, ht0_1, f1, t00, t01, t02, t03, t04, ht0At1, ht0LB, ht0V⟩ :=
    field_fe_sub_spec h scratch.t0 a.y a.x ay0 ay1 ay2 ay3 ay4 ax0 ax1 ax2 ax3 ax4 hscrt0 hay hax htay htax
  -- Step 2: A = t0 * b.y2_minus_x2
  obtain ⟨h2, s2, hA_2, f2, A0, A1, A2, A3, A4, hAAt2, hATB, hAV⟩ :=
    field_fe_carry_mul_spec h1 scratch.A scratch.t0 b.y2_minus_x2 t00 t01 t02 t03 t04 b10 b11 b12 b13 b14
      (feAlloc_of_frame hscrA (f1 _ (hne_s 0 8 (by decide) (by decide) (by decide))))
      ht0At1 (feAt_of_frame hb1 (f1 _ (hne_b_s _ (by simp [addScratchList])).1)) ht0LB hlb1
  -- Step 3: t2 = a.y + a.x
  have hfr_02 : ∀ k, k ≠ scratch.t0.alloc → k ≠ scratch.A.alloc → h2 k = h k := fun k h0 h1' => by
    rw [f2 k h1', f1 k h0]
  obtain ⟨h3, s3, ht2_3, f3, t20, t21, t22, t23, t24, ht2At3, ht2LB, ht2V⟩ :=
    field_fe_add_spec h2 scratch.t2 a.y a.x ay0 ay1 ay2 ay3 ay4 ax0 ax1 ax2 ax3 ax4
      (feAlloc_of_frame hscrt2 (hfr_02 _ (hne_s 9 8 (by decide) (by decide) (by decide)) (hne_s 9 0 (by decide) (by decide) (by decide))))
      (feAt_of_frame hay (hfr_02 _ (hne_a_s _ (by simp [addScratchList])).2.1 (hne_a_s _ (by simp [addScratchList])).2.1))
      (feAt_of_frame hax (hfr_02 _ (hne_a_s _ (by simp [addScratchList])).1 (hne_a_s _ (by simp [addScratchList])).1)) htay htax
  -- Step 4: B = t2 * b.y2_plus_x2
  have hfr_03 : ∀ k, k ≠ scratch.t0.alloc → k ≠ scratch.A.alloc → k ≠ scratch.t2.alloc → h3 k = h k :=
    fun k h0 h1' h2' => by rw [f3 k h2', hfr_02 k h0 h1']
  obtain ⟨h4, s4, hB_4, f4, B0, B1, B2, B3, B4, hBAt4, hBTB, hBV⟩ :=
    field_fe_carry_mul_spec h3 scratch.B scratch.t2 b.y2_plus_x2 t20 t21 t22 t23 t24 b20 b21 b22 b23 b24
      (feAlloc_of_frame hscrB (hfr_03 _ (hne_s 1 8 (by decide) (by decide) (by decide)) (hne_s 1 0 (by decide) (by decide) (by decide)) (hne_s 1 9 (by decide) (by decide) (by decide))))
      ht2At3 (feAt_of_frame hb2 (hfr_03 _ (hne_b_s _ (by simp [addScratchList])).2.1 (hne_b_s _ (by simp [addScratchList])).2.1 (hne_b_s _ (by simp [addScratchList])).2.1))
      ht2LB hlb2
  -- Step 5: C = a.t * b.k_times_t2
  have hfr_04 : ∀ k, k ≠ scratch.t0.alloc → k ≠ scratch.A.alloc → k ≠ scratch.t2.alloc → k ≠ scratch.B.alloc → h4 k = h k :=
    fun k h0 h1' h2' h3' => by rw [f4 k h3', hfr_03 k h0 h1' h2']
  obtain ⟨h5, s5, hC_5, f5, C0, C1, C2, C3, C4, hCAt5, hCTB, hCV⟩ :=
    field_fe_carry_mul_spec h4 scratch.C a.t b.k_times_t2 at0 at1 at2 at3 at4 b30 b31 b32 b33 b34
      (feAlloc_of_frame hscrC (hfr_04 _ (hne_s 2 8 (by decide) (by decide) (by decide)) (hne_s 2 0 (by decide) (by decide) (by decide)) (hne_s 2 9 (by decide) (by decide) (by decide)) (hne_s 2 1 (by decide) (by decide) (by decide))))
      (feAt_of_frame hat (hfr_04 _ (hne_a_s _ (by simp [addScratchList])).2.2.2 (hne_a_s _ (by simp [addScratchList])).2.2.2 (hne_a_s _ (by simp [addScratchList])).2.2.2 (hne_a_s _ (by simp [addScratchList])).2.2.2))
      (feAt_of_frame hb3 (hfr_04 _ (hne_b_s _ (by simp [addScratchList])).2.2.1 (hne_b_s _ (by simp [addScratchList])).2.2.1 (hne_b_s _ (by simp [addScratchList])).2.2.1 (hne_b_s _ (by simp [addScratchList])).2.2.1))
      (tight_to_loose htat) (tight_to_loose htb3)
  -- Step 6: D = a.z * b.two_times_z2
  have hfr_05 : ∀ k, k ≠ scratch.t0.alloc → k ≠ scratch.A.alloc → k ≠ scratch.t2.alloc → k ≠ scratch.B.alloc → k ≠ scratch.C.alloc → h5 k = h k :=
    fun k h0 h1' h2' h3' h4' => by rw [f5 k h4', hfr_04 k h0 h1' h2' h3']
  obtain ⟨h6, s6, hD_6, f6, D0, D1, D2, D3, D4, hDAt6, hDTB, hDV⟩ :=
    field_fe_carry_mul_spec h5 scratch.D a.z b.two_times_z2 az0 az1 az2 az3 az4 b40 b41 b42 b43 b44
      (feAlloc_of_frame hscrD (hfr_05 _ (hne_s 3 8 (by decide) (by decide) (by decide)) (hne_s 3 0 (by decide) (by decide) (by decide)) (hne_s 3 9 (by decide) (by decide) (by decide)) (hne_s 3 1 (by decide) (by decide) (by decide)) (hne_s 3 2 (by decide) (by decide) (by decide))))
      (feAt_of_frame haz (hfr_05 _ (hne_a_s _ (by simp [addScratchList])).2.2.1 (hne_a_s _ (by simp [addScratchList])).2.2.1 (hne_a_s _ (by simp [addScratchList])).2.2.1 (hne_a_s _ (by simp [addScratchList])).2.2.1 (hne_a_s _ (by simp [addScratchList])).2.2.1))
      (feAt_of_frame hb4 (hfr_05 _ (hne_b_s _ (by simp [addScratchList])).2.2.2 (hne_b_s _ (by simp [addScratchList])).2.2.2 (hne_b_s _ (by simp [addScratchList])).2.2.2 (hne_b_s _ (by simp [addScratchList])).2.2.2 (hne_b_s _ (by simp [addScratchList])).2.2.2))
      (tight_to_loose htaz) hlb4
  -- Step 7: E = B - A
  have hfr_06 : ∀ k, ¬ addScratchAllocMem scratch k → h6 k = h k := fun k hk => by
    have hns : ∀ p ∈ addScratchList scratch, k ≠ p.alloc := fun p hp e => hk (e ▸ hmem_s p hp)
    rw [f6 k (hns _ (by simp [addScratchList])), f5 k (hns _ (by simp [addScratchList])),
        f4 k (hns _ (by simp [addScratchList])), f3 k (hns _ (by simp [addScratchList])),
        f2 k (hns _ (by simp [addScratchList])), f1 k (hns _ (by simp [addScratchList]))]
  have hAAt6 := feAt_of_frame hAAt2 ((f6 _ (hne_s 0 3 (by decide) (by decide) (by decide))).trans
    ((f5 _ (hne_s 0 2 (by decide) (by decide) (by decide))).trans
    ((f4 _ (hne_s 0 1 (by decide) (by decide) (by decide))).trans (f3 _ (hne_s 0 9 (by decide) (by decide) (by decide))))))
  have hBAt6 := feAt_of_frame hBAt4 ((f6 _ (hne_s 1 3 (by decide) (by decide) (by decide))).trans (f5 _ (hne_s 1 2 (by decide) (by decide) (by decide))))
  have hCAt6 := feAt_of_frame hCAt5 (f6 _ (hne_s 2 3 (by decide) (by decide) (by decide)))
  have hEAlloc6 := feAlloc_of_frame hscrE (hfr_05 _ (hne_s 4 8 (by decide) (by decide) (by decide)) (hne_s 4 0 (by decide) (by decide) (by decide)) (hne_s 4 9 (by decide) (by decide) (by decide)) (hne_s 4 1 (by decide) (by decide) (by decide)) (hne_s 4 2 (by decide) (by decide) (by decide)) |> fun e => (f6 _ (hne_s 4 3 (by decide) (by decide) (by decide))).trans e)
  obtain ⟨h7, s7, hE_7, f7, E0, E1, E2, E3, E4, hEAt7, hELB, hEV⟩ :=
    field_fe_sub_spec h6 scratch.E scratch.B scratch.A B0 B1 B2 B3 B4 A0 A1 A2 A3 A4 hEAlloc6 hBAt6 hAAt6 hBTB hATB
  -- Step 8: F = D - C
  have hFAlloc7 := feAlloc_of_frame hscrF ((f7 _ (hne_s 5 4 (by decide) (by decide) (by decide))).trans
    ((f6 _ (hne_s 5 3 (by decide) (by decide) (by decide))).trans
    (hfr_05 _ (hne_s 5 8 (by decide) (by decide) (by decide)) (hne_s 5 0 (by decide) (by decide) (by decide)) (hne_s 5 9 (by decide) (by decide) (by decide)) (hne_s 5 1 (by decide) (by decide) (by decide)) (hne_s 5 2 (by decide) (by decide) (by decide)))))
  obtain ⟨h8, s8, hF_8, f8, F0, F1, F2, F3, F4, hFAt8, hFLB, hFV⟩ :=
    field_fe_sub_spec h7 scratch.F scratch.D scratch.C D0 D1 D2 D3 D4 C0 C1 C2 C3 C4 hFAlloc7
      (feAt_of_frame hDAt6 (f7 _ (hne_s 3 4 (by decide) (by decide) (by decide))))
      (feAt_of_frame hCAt6 (f7 _ (hne_s 2 4 (by decide) (by decide) (by decide)))) hDTB hCTB
  -- Step 9: G = D + C
  have hGAlloc8 := feAlloc_of_frame hscrG ((f8 _ (hne_s 6 5 (by decide) (by decide) (by decide))).trans
    ((f7 _ (hne_s 6 4 (by decide) (by decide) (by decide))).trans
    ((f6 _ (hne_s 6 3 (by decide) (by decide) (by decide))).trans
    (hfr_05 _ (hne_s 6 8 (by decide) (by decide) (by decide)) (hne_s 6 0 (by decide) (by decide) (by decide)) (hne_s 6 9 (by decide) (by decide) (by decide)) (hne_s 6 1 (by decide) (by decide) (by decide)) (hne_s 6 2 (by decide) (by decide) (by decide))))))
  obtain ⟨h9, s9, hG_9, f9, G0, G1, G2, G3, G4, hGAt9, hGLB, hGV⟩ :=
    field_fe_add_spec h8 scratch.G scratch.D scratch.C D0 D1 D2 D3 D4 C0 C1 C2 C3 C4 hGAlloc8
      (feAt_of_frame hDAt6 ((f8 _ (hne_s 3 5 (by decide) (by decide) (by decide))).trans (f7 _ (hne_s 3 4 (by decide) (by decide) (by decide)))))
      (feAt_of_frame hCAt6 ((f8 _ (hne_s 2 5 (by decide) (by decide) (by decide))).trans (f7 _ (hne_s 2 4 (by decide) (by decide) (by decide))))) hDTB hCTB
  -- Step 10: H = B + A
  have hHAlloc9 := feAlloc_of_frame hscrH ((f9 _ (hne_s 7 6 (by decide) (by decide) (by decide))).trans
    ((f8 _ (hne_s 7 5 (by decide) (by decide) (by decide))).trans
    ((f7 _ (hne_s 7 4 (by decide) (by decide) (by decide))).trans
    ((f6 _ (hne_s 7 3 (by decide) (by decide) (by decide))).trans
    (hfr_05 _ (hne_s 7 8 (by decide) (by decide) (by decide)) (hne_s 7 0 (by decide) (by decide) (by decide)) (hne_s 7 9 (by decide) (by decide) (by decide)) (hne_s 7 1 (by decide) (by decide) (by decide)) (hne_s 7 2 (by decide) (by decide) (by decide)))))))
  obtain ⟨h10, s10, hH_10, f10, H0, H1, H2, H3, H4, hHAt10, hHLB, hHV⟩ :=
    field_fe_add_spec h9 scratch.H scratch.B scratch.A B0 B1 B2 B3 B4 A0 A1 A2 A3 A4 hHAlloc9
      (feAt_of_frame hBAt6 ((f9 _ (hne_s 1 6 (by decide) (by decide) (by decide))).trans ((f8 _ (hne_s 1 5 (by decide) (by decide) (by decide))).trans (f7 _ (hne_s 1 4 (by decide) (by decide) (by decide))))))
      (feAt_of_frame hAAt6 ((f9 _ (hne_s 0 6 (by decide) (by decide) (by decide))).trans ((f8 _ (hne_s 0 5 (by decide) (by decide) (by decide))).trans (f7 _ (hne_s 0 4 (by decide) (by decide) (by decide)))))) hBTB hATB
  -- Frame outside scratch up to h10
  have hfr_010 : ∀ k, ¬ addScratchAllocMem scratch k → h10 k = h k := fun k hk => by
    have hns : ∀ p ∈ addScratchList scratch, k ≠ p.alloc := fun p hp e => hk (e ▸ hmem_s p hp)
    rw [f10 k (hns _ (by simp [addScratchList])), f9 k (hns _ (by simp [addScratchList])),
        f8 k (hns _ (by simp [addScratchList])), f7 k (hns _ (by simp [addScratchList])), hfr_06 k hk]
  have hEAt10 := feAt_of_frame hEAt7 ((f10 _ (hne_s 4 7 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 4 6 (by decide) (by decide) (by decide))).trans (f8 _ (hne_s 4 5 (by decide) (by decide) (by decide)))))
  have hFAt10 := feAt_of_frame hFAt8 ((f10 _ (hne_s 5 7 (by decide) (by decide) (by decide))).trans (f9 _ (hne_s 5 6 (by decide) (by decide) (by decide))))
  have hGAt10 := feAt_of_frame hGAt9 (f10 _ (hne_s 6 7 (by decide) (by decide) (by decide)))
  -- Steps 11-14: ge.x = E*F, ge.y = G*H, ge.t = E*H, ge.z = F*G
  obtain ⟨h11, s11, hgx11, f11, rx0, rx1, rx2, rx3, rx4, hrx11, htrx, hrxV⟩ :=
    field_fe_carry_mul_spec h10 ge.x scratch.E scratch.F E0 E1 E2 E3 E4 F0 F1 F2 F3 F4
      (feAlloc_of_frame hgx (hfr_010 _ hdisj_ge.1)) hEAt10 hFAt10 hELB hFLB
  obtain ⟨h12, s12, hgy12, f12, ry0, ry1, ry2, ry3, ry4, hry12, htry, hryV⟩ :=
    field_fe_carry_mul_spec h11 ge.y scratch.G scratch.H G0 G1 G2 G3 G4 H0 H1 H2 H3 H4
      (feAlloc_of_frame hgy ((f11 _ hxy.symm).trans (hfr_010 _ hdisj_ge.2.1)))
      (feAt_of_frame hGAt10 (f11 _ (hne_ge_s _ (by simp [addScratchList])).1.symm))
      (feAt_of_frame hHAt10 (f11 _ (hne_ge_s _ (by simp [addScratchList])).1.symm)) hGLB hHLB
  obtain ⟨h13, s13, hgt13, f13, rt0, rt1, rt2, rt3, rt4, hrt13, htrt, hrtV⟩ :=
    field_fe_carry_mul_spec h12 ge.t scratch.E scratch.H E0 E1 E2 E3 E4 H0 H1 H2 H3 H4
      (feAlloc_of_frame hgt ((f12 _ hyt.symm).trans ((f11 _ hxt.symm).trans (hfr_010 _ hdisj_ge.2.2.2))))
      (feAt_of_frame hEAt10 ((f12 _ (hne_ge_s _ (by simp [addScratchList])).2.1.symm).trans (f11 _ (hne_ge_s _ (by simp [addScratchList])).1.symm)))
      (feAt_of_frame hHAt10 ((f12 _ (hne_ge_s _ (by simp [addScratchList])).2.1.symm).trans (f11 _ (hne_ge_s _ (by simp [addScratchList])).1.symm))) hELB hHLB
  obtain ⟨h14, s14, hgz14, f14, rz0, rz1, rz2, rz3, rz4, hrz14, htrz, hrzV⟩ :=
    field_fe_carry_mul_spec h13 ge.z scratch.F scratch.G F0 F1 F2 F3 F4 G0 G1 G2 G3 G4
      (feAlloc_of_frame hgz ((f13 _ hzt).trans ((f12 _ hyz.symm).trans ((f11 _ hxz.symm).trans (hfr_010 _ hdisj_ge.2.2.1)))))
      (feAt_of_frame hFAt10 ((f13 _ (hne_ge_s _ (by simp [addScratchList])).2.2.2.symm).trans ((f12 _ (hne_ge_s _ (by simp [addScratchList])).2.1.symm).trans (f11 _ (hne_ge_s _ (by simp [addScratchList])).1.symm))))
      (feAt_of_frame hGAt10 ((f13 _ (hne_ge_s _ (by simp [addScratchList])).2.2.2.symm).trans ((f12 _ (hne_ge_s _ (by simp [addScratchList])).2.1.symm).trans (f11 _ (hne_ge_s _ (by simp [addScratchList])).1.symm)))) hFLB hGLB
  have hfr_10_14 : ∀ k, ¬ geAllocMem ge k → h14 k = h10 k := fun k hk => by
    rw [f14 k (fun e => hk (Or.inr (Or.inr (Or.inl e)))),
        f13 k (fun e => hk (Or.inr (Or.inr (Or.inr e)))),
        f12 k (fun e => hk (Or.inr (Or.inl e))),
        f11 k (fun e => hk (Or.inl e))]
  have hscr14 : addScratchAlloc h14 scratch := by
    refine ⟨hnodup, fun p hp => ?_⟩
    have hnotge : ¬ geAllocMem ge p.alloc := by
      have h' := hne_ge_s p hp
      rintro (e | e | e | e)
      · exact h'.1 e.symm
      · exact h'.2.1 e.symm
      · exact h'.2.2.1 e.symm
      · exact h'.2.2.2 e.symm
    apply feAlloc_of_frame (h := h10) _ (hfr_10_14 p.alloc hnotge)
    simp only [addScratchList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact feAlloc_of_frame hA_2 ((f10 _ (hne_s 0 7 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 0 6 (by decide) (by decide) (by decide))).trans ((f8 _ (hne_s 0 5 (by decide) (by decide) (by decide))).trans ((f7 _ (hne_s 0 4 (by decide) (by decide) (by decide))).trans ((f6 _ (hne_s 0 3 (by decide) (by decide) (by decide))).trans ((f5 _ (hne_s 0 2 (by decide) (by decide) (by decide))).trans ((f4 _ (hne_s 0 1 (by decide) (by decide) (by decide))).trans (f3 _ (hne_s 0 9 (by decide) (by decide) (by decide))))))))))
    · exact feAlloc_of_frame hB_4 ((f10 _ (hne_s 1 7 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 1 6 (by decide) (by decide) (by decide))).trans ((f8 _ (hne_s 1 5 (by decide) (by decide) (by decide))).trans ((f7 _ (hne_s 1 4 (by decide) (by decide) (by decide))).trans ((f6 _ (hne_s 1 3 (by decide) (by decide) (by decide))).trans (f5 _ (hne_s 1 2 (by decide) (by decide) (by decide))))))))
    · exact feAlloc_of_frame hC_5 ((f10 _ (hne_s 2 7 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 2 6 (by decide) (by decide) (by decide))).trans ((f8 _ (hne_s 2 5 (by decide) (by decide) (by decide))).trans ((f7 _ (hne_s 2 4 (by decide) (by decide) (by decide))).trans (f6 _ (hne_s 2 3 (by decide) (by decide) (by decide)))))))
    · exact feAlloc_of_frame hD_6 ((f10 _ (hne_s 3 7 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 3 6 (by decide) (by decide) (by decide))).trans ((f8 _ (hne_s 3 5 (by decide) (by decide) (by decide))).trans (f7 _ (hne_s 3 4 (by decide) (by decide) (by decide))))))
    · exact feAlloc_of_frame hE_7 ((f10 _ (hne_s 4 7 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 4 6 (by decide) (by decide) (by decide))).trans (f8 _ (hne_s 4 5 (by decide) (by decide) (by decide)))))
    · exact feAlloc_of_frame hF_8 ((f10 _ (hne_s 5 7 (by decide) (by decide) (by decide))).trans (f9 _ (hne_s 5 6 (by decide) (by decide) (by decide))))
    · exact feAlloc_of_frame hG_9 (f10 _ (hne_s 6 7 (by decide) (by decide) (by decide)))
    · exact hH_10
    · exact feAlloc_of_frame ht0_1 ((f10 _ (hne_s 8 7 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 8 6 (by decide) (by decide) (by decide))).trans ((f8 _ (hne_s 8 5 (by decide) (by decide) (by decide))).trans ((f7 _ (hne_s 8 4 (by decide) (by decide) (by decide))).trans ((f6 _ (hne_s 8 3 (by decide) (by decide) (by decide))).trans ((f5 _ (hne_s 8 2 (by decide) (by decide) (by decide))).trans ((f4 _ (hne_s 8 1 (by decide) (by decide) (by decide))).trans ((f3 _ (hne_s 8 9 (by decide) (by decide) (by decide))).trans (f2 _ (hne_s 8 0 (by decide) (by decide) (by decide)))))))))))
    · exact feAlloc_of_frame ht2_3 ((f10 _ (hne_s 9 7 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 9 6 (by decide) (by decide) (by decide))).trans ((f8 _ (hne_s 9 5 (by decide) (by decide) (by decide))).trans ((f7 _ (hne_s 9 4 (by decide) (by decide) (by decide))).trans ((f6 _ (hne_s 9 3 (by decide) (by decide) (by decide))).trans ((f5 _ (hne_s 9 2 (by decide) (by decide) (by decide))).trans (f4 _ (hne_s 9 1 (by decide) (by decide) (by decide)))))))))
  -- Algebraic match with extAdd P Q
  have hA_m : eval51 A0 A1 A2 A3 A4 % p25519 =
      (modSubP P.Y P.X * modSubP Q.Y Q.X) % p25519 := by
    rw [haxv, hayv] at ht0V; rw [hb1v] at hAV
    rw [hAV, Nat.mul_mod, mod_eq_of_add_eq ht0V, ht1, ← modSubP_mod P.Y P.X, ← modSubP_mod Q.Y Q.X, ← Nat.mul_mod]
  have hB_m : eval51 B0 B1 B2 B3 B4 % p25519 =
      ((P.Y + P.X) % p25519 * ((Q.Y + Q.X) % p25519)) % p25519 := by
    rw [haxv, hayv] at ht2V; rw [hb2v] at hBV
    rw [hBV, ht2V, Nat.mul_mod, ht3, ← Nat.mod_mod (P.Y + P.X) p25519, ← Nat.mod_mod (Q.Y + Q.X) p25519, ← Nat.mul_mod]
  have hC_m : eval51 C0 C1 C2 C3 C4 % p25519 =
      (P.T * ((ed25519D2 * Q.T) % p25519)) % p25519 := by
    rw [hatv, hb3v] at hCV
    exact hCV.trans (mod_mul_congr rfl (ht4.trans (Nat.mod_mod _ _).symm))
  have hD_m : eval51 D0 D1 D2 D3 D4 % p25519 =
      (P.Z * ((2 * Q.Z) % p25519)) % p25519 := by
    rw [hazv, hb4v] at hDV
    exact hDV.trans (mod_mul_congr rfl (ht5.trans (Nat.mod_mod _ _).symm))
  have hE_m : eval51 E0 E1 E2 E3 E4 % p25519 =
      modSubP ((P.Y + P.X) % p25519 * ((Q.Y + Q.X) % p25519) % p25519) (modSubP P.Y P.X * modSubP Q.Y Q.X % p25519) := by
    rw [mod_eq_of_add_eq hEV, modSubP_congr hB_m hA_m, modSubP_congr (Nat.mod_mod _ _) (Nat.mod_mod _ _)]
  have hF_m : eval51 F0 F1 F2 F3 F4 % p25519 =
      modSubP (P.Z * (2 * Q.Z % p25519) % p25519) (P.T * (ed25519D2 * Q.T % p25519) % p25519) := by
    rw [mod_eq_of_add_eq hFV, modSubP_congr hD_m hC_m, modSubP_congr (Nat.mod_mod _ _) (Nat.mod_mod _ _)]
  have hG_m : eval51 G0 G1 G2 G3 G4 % p25519 =
      (P.Z * (2 * Q.Z % p25519) % p25519 + P.T * (ed25519D2 * Q.T % p25519) % p25519) % p25519 := by
    rw [hGV, Nat.add_mod, hD_m, hC_m, ← Nat.mod_mod (P.Z * _) p25519, ← Nat.mod_mod (P.T * _) p25519, ← Nat.add_mod]
  have hH_m : eval51 H0 H1 H2 H3 H4 % p25519 =
      ((P.Y + P.X) % p25519 * ((Q.Y + Q.X) % p25519) % p25519 + modSubP P.Y P.X * modSubP Q.Y Q.X % p25519) % p25519 := by
    rw [hHV, Nat.add_mod, hB_m, hA_m, ← Nat.mod_mod ((P.Y + P.X) % p25519 * _) p25519, ← Nat.mod_mod (modSubP P.Y P.X * _) p25519, ← Nat.add_mod]
  refine ⟨h14, ?_,
    ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩,
     feAlloc_of_frame hgx11 ((f14 _ hxz).trans ((f13 _ hxt).trans (f12 _ hxy))),
     feAlloc_of_frame hgy12 ((f14 _ hyz).trans (f13 _ hyt)),
     hgz14, feAlloc_of_frame hgt13 (f14 _ hzt.symm)⟩,
    hscr14, fun k hk1 hk2 => (hfr_10_14 k hk1).trans (hfr_010 k hk2),
    { X := eval51 rx0 rx1 rx2 rx3 rx4, Y := eval51 ry0 ry1 ry2 ry3 ry4,
      Z := eval51 rz0 rz1 rz2 rz3 rz4, T := eval51 rt0 rt1 rt2 rt3 rt4 }, ?_, ?_⟩
  · unfold ge_add_addend field_fe_relax_cast
    simp only [pure_bind_eq, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, bind_ok_eq]; rfl
  · exact ⟨⟨rx0, rx1, rx2, rx3, rx4, feAt_of_frame hrx11 ((f14 _ hxz).trans ((f13 _ hxt).trans (f12 _ hxy))), htrx, rfl⟩,
           ⟨ry0, ry1, ry2, ry3, ry4, feAt_of_frame hry12 ((f14 _ hyz).trans (f13 _ hyt)), htry, rfl⟩,
           ⟨rz0, rz1, rz2, rz3, rz4, hrz14, htrz, rfl⟩,
           ⟨rt0, rt1, rt2, rt3, rt4, feAt_of_frame hrt13 (f14 _ hzt.symm), htrt, rfl⟩⟩
  · unfold extModEq extAdd; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrxV, Nat.mul_mod, hE_m, hF_m, ← modSubP_mod ((P.Y + P.X) % p25519 * _ % p25519), ← modSubP_mod (P.Z * _ % p25519), ← Nat.mul_mod, Nat.mod_mod]
    · rw [hryV, Nat.mul_mod, hG_m, hH_m, ← Nat.mod_mod (_ + P.T * _ % p25519) p25519, ← Nat.mod_mod (_ + modSubP P.Y P.X * _ % p25519) p25519, ← Nat.mul_mod, Nat.mod_mod]
    · rw [hrzV, Nat.mul_mod, hF_m, hG_m, ← modSubP_mod (P.Z * _ % p25519), ← Nat.mod_mod (_ + P.T * _ % p25519) p25519, ← Nat.mul_mod, Nat.mod_mod]
    · rw [hrtV, Nat.mul_mod, hE_m, hH_m, ← modSubP_mod ((P.Y + P.X) % p25519 * _ % p25519), ← Nat.mod_mod (_ + modSubP P.Y P.X * _ % p25519) p25519, ← Nat.mul_mod, Nat.mod_mod]

theorem ge_add_spec (h : SepHeap) (stackBase : AllocId) (ge a b : Group_Element) (P Q : ExtPt)
    (hsf : stackFresh h stackBase 14)
    (hge : geAlloc h ge) (hP : geAt h a P) (hQ : geAt h b Q) :
    ∃ h', ge_add h stackBase ge a b = .ok h' ∧ geAlloc h' ge ∧
      stackFresh h' stackBase 14 ∧
      (∀ k, ¬ geAllocMem ge k → h' k = h k) ∧
      ∃ R : ExtPt, geAt h' ge R ∧ extModEq R (extAdd P Q) := by
  have hne_ge : ∀ j : Nat, j < 14 → ¬ geAllocMem ge (stackBase + j) := fun j hj => geAlloc_ne_of_none hge (hsf j hj)
  have hne_a : ∀ j : Nat, j < 14 → ¬ geAllocMem a (stackBase + j) := fun j hj => geAt_ne_of_none hP (hsf j hj)
  have hne_b : ∀ j : Nat, j < 14 → ¬ geAllocMem b (stackBase + j) := fun j hj => geAt_ne_of_none hQ (hsf j hj)
  -- Allocate b_ at stackBase + 0..3
  obtain ⟨h1, h2, h3, h4, ha0, ha1, ha2, ha3, hb_geAlloc, f04⟩ :=
    alloc_ge_stack (stackFresh_shift hsf (k := 0) (m := 4) (by decide) |> fun hs => by simpa only [Nat.add_zero] using hs)
  let b_ : Addend_Group_Element :=
    { y2_minus_x2 := { alloc := stackBase + 0, offset := (0 : I64) },
      y2_plus_x2 := { alloc := stackBase + 1, offset := (0 : I64) },
      k_times_t2 := { alloc := stackBase + 2, offset := (0 : I64) },
      two_times_z2 := { alloc := stackBase + 3, offset := (0 : I64) } }
  have hb_Alloc4 : addendAlloc h4 b_ := hb_geAlloc
  have hsf4_1 : stackFresh h4 (stackBase + 4) 1 := fun j hj => by
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj; rw [hj0, Nat.add_zero]
    rw [f04 _ (fun m hm => slot_ne (by omega))]; exact hsf 4 (by decide)
  have hb4 := geAt_of_frame hQ fun k hk => f04 k fun j hj e => hne_b j (by omega) (e ▸ hk)
  have hdisj_b : geDisjointFrom b (addendAllocMem b_) :=
    geDisjointFrom_addend_stack4 fun j hj => hne_b j (by omega)
  obtain ⟨h5, haset, hb_Alloc5, hsf5_1, f5, t1, t3, t4, t5, hb_At5, ht1, ht3, ht4, ht5⟩ :=
    ge_addend_set_spec h4 (stackBase + 4) b_ b Q hsf4_1 hb_Alloc4 hb4 hdisj_b
  have hfr_05 : ∀ k, (∀ j : Nat, j < 4 → k ≠ stackBase + j) → h5 k = h k := fun k hall => by
    have hnb_ : ¬ addendAllocMem b_ k := by
      rintro (rfl | rfl | rfl | rfl)
      · exact hall 0 (by decide) rfl
      · exact hall 1 (by decide) rfl
      · exact hall 2 (by decide) rfl
      · exact hall 3 (by decide) rfl
    rw [f5 k hnb_, f04 k hall]
  -- Allocate scratch at stackBase + 4..13
  have hnone5 : ∀ j : Nat, 4 ≤ j → j < 14 → h5 (stackBase + j) = none := fun j hlo hhi => by
    rw [hfr_05 _ (fun m hm => slot_ne (by omega))]; exact hsf j hhi
  obtain ⟨h6, ha4, ⟨bs4, hl4, hsz4⟩, fs4⟩ := allocBlock_spec (h := h5) (id := stackBase + 4) (sz := 40) (hnone5 4 (by decide) (by decide))
  obtain ⟨h7, ha5, ⟨bs5, hl5, hsz5⟩, fs5⟩ := allocBlock_spec (h := h6) (id := stackBase + 5) (sz := 40) (by rw [fs4 _ (slot_ne (by decide))]; exact hnone5 5 (by decide) (by decide))
  obtain ⟨h8, ha6, ⟨bs6, hl6, hsz6⟩, fs6⟩ := allocBlock_spec (h := h7) (id := stackBase + 6) (sz := 40) (by rw [fs5 _ (slot_ne (by decide)), fs4 _ (slot_ne (by decide))]; exact hnone5 6 (by decide) (by decide))
  obtain ⟨h9, ha7, ⟨bs7, hl7, hsz7⟩, fs7⟩ := allocBlock_spec (h := h8) (id := stackBase + 7) (sz := 40) (by rw [fs6 _ (slot_ne (by decide)), fs5 _ (slot_ne (by decide)), fs4 _ (slot_ne (by decide))]; exact hnone5 7 (by decide) (by decide))
  obtain ⟨h10, ha8, ⟨bs8, hl8, hsz8⟩, fs8⟩ := allocBlock_spec (h := h9) (id := stackBase + 8) (sz := 40) (by rw [fs7 _ (slot_ne (by decide)), fs6 _ (slot_ne (by decide)), fs5 _ (slot_ne (by decide)), fs4 _ (slot_ne (by decide))]; exact hnone5 8 (by decide) (by decide))
  obtain ⟨h11, ha9, ⟨bs9, hl9, hsz9⟩, fs9⟩ := allocBlock_spec (h := h10) (id := stackBase + 9) (sz := 40) (by rw [fs8 _ (slot_ne (by decide)), fs7 _ (slot_ne (by decide)), fs6 _ (slot_ne (by decide)), fs5 _ (slot_ne (by decide)), fs4 _ (slot_ne (by decide))]; exact hnone5 9 (by decide) (by decide))
  obtain ⟨h12, ha10, ⟨bs10, hl10, hsz10⟩, fs10⟩ := allocBlock_spec (h := h11) (id := stackBase + 10) (sz := 40) (by rw [fs9 _ (slot_ne (by decide)), fs8 _ (slot_ne (by decide)), fs7 _ (slot_ne (by decide)), fs6 _ (slot_ne (by decide)), fs5 _ (slot_ne (by decide)), fs4 _ (slot_ne (by decide))]; exact hnone5 10 (by decide) (by decide))
  obtain ⟨h13, ha11, ⟨bs11, hl11, hsz11⟩, fs11⟩ := allocBlock_spec (h := h12) (id := stackBase + 11) (sz := 40) (by rw [fs10 _ (slot_ne (by decide)), fs9 _ (slot_ne (by decide)), fs8 _ (slot_ne (by decide)), fs7 _ (slot_ne (by decide)), fs6 _ (slot_ne (by decide)), fs5 _ (slot_ne (by decide)), fs4 _ (slot_ne (by decide))]; exact hnone5 11 (by decide) (by decide))
  obtain ⟨h14, ha12, ⟨bs12, hl12, hsz12⟩, fs12⟩ := allocBlock_spec (h := h13) (id := stackBase + 12) (sz := 40) (by rw [fs11 _ (slot_ne (by decide)), fs10 _ (slot_ne (by decide)), fs9 _ (slot_ne (by decide)), fs8 _ (slot_ne (by decide)), fs7 _ (slot_ne (by decide)), fs6 _ (slot_ne (by decide)), fs5 _ (slot_ne (by decide)), fs4 _ (slot_ne (by decide))]; exact hnone5 12 (by decide) (by decide))
  obtain ⟨h15, ha13, ⟨bs13, hl13, hsz13⟩, fs13⟩ := allocBlock_spec (h := h14) (id := stackBase + 13) (sz := 40) (by rw [fs12 _ (slot_ne (by decide)), fs11 _ (slot_ne (by decide)), fs10 _ (slot_ne (by decide)), fs9 _ (slot_ne (by decide)), fs8 _ (slot_ne (by decide)), fs7 _ (slot_ne (by decide)), fs6 _ (slot_ne (by decide)), fs5 _ (slot_ne (by decide)), fs4 _ (slot_ne (by decide))]; exact hnone5 13 (by decide) (by decide))
  have hfr_5_15 : ∀ k, (∀ j : Nat, 4 ≤ j → j < 14 → k ≠ stackBase + j) → h15 k = h5 k := fun k hk => by
    rw [fs13 k (hk 13 (by decide) (by decide)), fs12 k (hk 12 (by decide) (by decide)),
        fs11 k (hk 11 (by decide) (by decide)), fs10 k (hk 10 (by decide) (by decide)),
        fs9 k (hk 9 (by decide) (by decide)), fs8 k (hk 8 (by decide) (by decide)),
        fs7 k (hk 7 (by decide) (by decide)), fs6 k (hk 6 (by decide) (by decide)),
        fs5 k (hk 5 (by decide) (by decide)), fs4 k (hk 4 (by decide) (by decide))]
  let scr : Add_Scratch :=
    { A := { alloc := stackBase + 4, offset := (0 : I64) },
      B := { alloc := stackBase + 5, offset := (0 : I64) },
      C := { alloc := stackBase + 6, offset := (0 : I64) },
      D := { alloc := stackBase + 7, offset := (0 : I64) },
      E := { alloc := stackBase + 8, offset := (0 : I64) },
      F := { alloc := stackBase + 9, offset := (0 : I64) },
      G := { alloc := stackBase + 10, offset := (0 : I64) },
      H := { alloc := stackBase + 11, offset := (0 : I64) },
      t0 := { alloc := stackBase + 12, offset := (0 : I64) },
      t2 := { alloc := stackBase + 13, offset := (0 : I64) } }
  have hscr_mem : ∀ k, addScratchAllocMem scr k ↔ ∃ j : Nat, 4 ≤ j ∧ j < 14 ∧ k = stackBase + j := by
    intro k; simp only [addScratchAllocMem, addScratchList, scr, List.map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨4, by omega, by omega, rfl⟩
      · exact ⟨5, by omega, by omega, rfl⟩
      · exact ⟨6, by omega, by omega, rfl⟩
      · exact ⟨7, by omega, by omega, rfl⟩
      · exact ⟨8, by omega, by omega, rfl⟩
      · exact ⟨9, by omega, by omega, rfl⟩
      · exact ⟨10, by omega, by omega, rfl⟩
      · exact ⟨11, by omega, by omega, rfl⟩
      · exact ⟨12, by omega, by omega, rfl⟩
      · exact ⟨13, by omega, by omega, rfl⟩
    · rintro ⟨j, hlo, hhi, rfl⟩
      have hc : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hscrAlloc15 : addScratchAlloc h15 scr := by
    refine ⟨?_, ?_⟩
    · simp only [addScratchList, scr, List.map, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
      refine ⟨⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide)⟩,
              slot_ne (by decide), ⟨id, trivial⟩⟩
    · intro p hp
      simp only [addScratchList, scr, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, bs4, by rw [fs13 _ (slot_ne (by decide)), fs12 _ (slot_ne (by decide)), fs11 _ (slot_ne (by decide)), fs10 _ (slot_ne (by decide)), fs9 _ (slot_ne (by decide)), fs8 _ (slot_ne (by decide)), fs7 _ (slot_ne (by decide)), fs6 _ (slot_ne (by decide)), fs5 _ (slot_ne (by decide))]; exact hl4, by omega⟩
      · exact ⟨rfl, bs5, by rw [fs13 _ (slot_ne (by decide)), fs12 _ (slot_ne (by decide)), fs11 _ (slot_ne (by decide)), fs10 _ (slot_ne (by decide)), fs9 _ (slot_ne (by decide)), fs8 _ (slot_ne (by decide)), fs7 _ (slot_ne (by decide)), fs6 _ (slot_ne (by decide))]; exact hl5, by omega⟩
      · exact ⟨rfl, bs6, by rw [fs13 _ (slot_ne (by decide)), fs12 _ (slot_ne (by decide)), fs11 _ (slot_ne (by decide)), fs10 _ (slot_ne (by decide)), fs9 _ (slot_ne (by decide)), fs8 _ (slot_ne (by decide)), fs7 _ (slot_ne (by decide))]; exact hl6, by omega⟩
      · exact ⟨rfl, bs7, by rw [fs13 _ (slot_ne (by decide)), fs12 _ (slot_ne (by decide)), fs11 _ (slot_ne (by decide)), fs10 _ (slot_ne (by decide)), fs9 _ (slot_ne (by decide)), fs8 _ (slot_ne (by decide))]; exact hl7, by omega⟩
      · exact ⟨rfl, bs8, by rw [fs13 _ (slot_ne (by decide)), fs12 _ (slot_ne (by decide)), fs11 _ (slot_ne (by decide)), fs10 _ (slot_ne (by decide)), fs9 _ (slot_ne (by decide))]; exact hl8, by omega⟩
      · exact ⟨rfl, bs9, by rw [fs13 _ (slot_ne (by decide)), fs12 _ (slot_ne (by decide)), fs11 _ (slot_ne (by decide)), fs10 _ (slot_ne (by decide))]; exact hl9, by omega⟩
      · exact ⟨rfl, bs10, by rw [fs13 _ (slot_ne (by decide)), fs12 _ (slot_ne (by decide)), fs11 _ (slot_ne (by decide))]; exact hl10, by omega⟩
      · exact ⟨rfl, bs11, by rw [fs13 _ (slot_ne (by decide)), fs12 _ (slot_ne (by decide))]; exact hl11, by omega⟩
      · exact ⟨rfl, bs12, by rw [fs13 _ (slot_ne (by decide))]; exact hl12, by omega⟩
      · exact ⟨rfl, bs13, hl13, by omega⟩
  have hge15 := geAlloc_of_frame hge fun k hk =>
    (hfr_5_15 k fun j _ hj e => hne_ge j hj (e ▸ hk)).trans (hfr_05 k fun j hj e => hne_ge j (by omega) (e ▸ hk))
  have ha15 := geAt_of_frame hP fun k hk =>
    (hfr_5_15 k fun j _ hj e => hne_a j hj (e ▸ hk)).trans (hfr_05 k fun j hj e => hne_a j (by omega) (e ▸ hk))
  have hb_At15 : addendAt h15 b_ t1 t3 t4 t5 :=
    ⟨feLooseVal_of_frame hb_At5.1 (hfr_5_15 _ fun j hlo _ => slot_ne (by omega)),
     feLooseVal_of_frame hb_At5.2.1 (hfr_5_15 _ fun j hlo _ => slot_ne (by omega)),
     feTightVal_of_frame hb_At5.2.2.1 (hfr_5_15 _ fun j hlo _ => slot_ne (by omega)),
     feLooseVal_of_frame hb_At5.2.2.2 (hfr_5_15 _ fun j hlo _ => slot_ne (by omega))⟩
  have hdisj_ge_s : geDisjointFrom ge (addScratchAllocMem scr) :=
    ⟨fun hm => by rcases (hscr_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_ge j hj (e ▸ Or.inl rfl),
     fun hm => by rcases (hscr_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_ge j hj (e ▸ Or.inr (Or.inl rfl)),
     fun hm => by rcases (hscr_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_ge j hj (e ▸ Or.inr (Or.inr (Or.inl rfl))),
     fun hm => by rcases (hscr_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_ge j hj (e ▸ Or.inr (Or.inr (Or.inr rfl)))⟩
  have hdisj_a_s : geDisjointFrom a (addScratchAllocMem scr) :=
    ⟨fun hm => by rcases (hscr_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_a j hj (e ▸ Or.inl rfl),
     fun hm => by rcases (hscr_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_a j hj (e ▸ Or.inr (Or.inl rfl)),
     fun hm => by rcases (hscr_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_a j hj (e ▸ Or.inr (Or.inr (Or.inl rfl))),
     fun hm => by rcases (hscr_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_a j hj (e ▸ Or.inr (Or.inr (Or.inr rfl)))⟩
  have hdisj_b_s : ¬ addScratchAllocMem scr b_.y2_minus_x2.alloc ∧
      ¬ addScratchAllocMem scr b_.y2_plus_x2.alloc ∧
      ¬ addScratchAllocMem scr b_.k_times_t2.alloc ∧
      ¬ addScratchAllocMem scr b_.two_times_z2.alloc :=
    ⟨fun hm => by rcases (hscr_mem _).mp hm with ⟨j, hlo, _, e⟩; exact slot_ne (by omega) e,
     fun hm => by rcases (hscr_mem _).mp hm with ⟨j, hlo, _, e⟩; exact slot_ne (by omega) e,
     fun hm => by rcases (hscr_mem _).mp hm with ⟨j, hlo, _, e⟩; exact slot_ne (by omega) e,
     fun hm => by rcases (hscr_mem _).mp hm with ⟨j, hlo, _, e⟩; exact slot_ne (by omega) e⟩
  obtain ⟨h16, hadd, hge16, hscr16, f16, R, hR16, hRMod⟩ :=
    ge_add_addend_spec h15 ge a b_ scr P Q t1 t3 t4 t5 hge15 ha15 hb_At15 hscrAlloc15
      hdisj_ge_s hdisj_a_s hdisj_b_s ht1 ht3 ht4 ht5
  -- Zero all 14 stack blocks (0..13) and free them (13 down to 0)
  have hall16 : ∀ j : Nat, j < 14 → feAlloc h16 { alloc := stackBase + j, offset := (0 : I64) } := by
    intro j hj
    by_cases hlt4 : j < 4
    · have hnotge : ¬ geAllocMem ge (stackBase + j) := hne_ge j hj
      have hnotscr : ¬ addScratchAllocMem scr (stackBase + j) := fun hm => by
        rcases (hscr_mem _).mp hm with ⟨m, hm4, _, e⟩; exact slot_ne (by omega) e
      have hheq : h16 (stackBase + j) = h5 (stackBase + j) :=
        (f16 _ hnotge hnotscr).trans (hfr_5_15 _ fun m hm4 _ => slot_ne (by omega))
      have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hc with rfl | rfl | rfl | rfl
      · exact feAlloc_of_frame hb_Alloc5.2.1 hheq
      · exact feAlloc_of_frame hb_Alloc5.2.2.1 hheq
      · exact feAlloc_of_frame hb_Alloc5.2.2.2.1 hheq
      · exact feAlloc_of_frame hb_Alloc5.2.2.2.2 hheq
    · have hc : j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hscr16.2 _ (by simp [addScratchList, scr])
  -- Helper to zero 0..13 and free 13..0 in sequence cleanly
  obtain ⟨hz0_h, hz0, ⟨bz0, hlz0, _⟩, fz0⟩ := zeroBytes_spec (p := { alloc := stackBase + 0, offset := 0 }) (n := 40) rfl (hall16 0 (by decide)).2
  obtain ⟨hz1_h, hz1, ⟨bz1, hlz1, _⟩, fz1⟩ := zeroBytes_spec (p := { alloc := stackBase + 1, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall16 1 (by decide)) (fz0 _ (slot_ne (by decide)))).2
  obtain ⟨hz2_h, hz2, ⟨bz2, hlz2, _⟩, fz2⟩ := zeroBytes_spec (p := { alloc := stackBase + 2, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall16 2 (by decide)) ((fz1 _ (slot_ne (by decide))).trans (fz0 _ (slot_ne (by decide))))).2
  obtain ⟨hz3_h, hz3, ⟨bz3, hlz3, _⟩, fz3⟩ := zeroBytes_spec (p := { alloc := stackBase + 3, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall16 3 (by decide)) ((fz2 _ (slot_ne (by decide))).trans ((fz1 _ (slot_ne (by decide))).trans (fz0 _ (slot_ne (by decide)))))).2
  have hfz03 : ∀ k, (∀ j : Nat, j < 4 → k ≠ stackBase + j) → hz3_h k = h16 k := fun k hk => by
    rw [fz3 k (hk 3 (by decide)), fz2 k (hk 2 (by decide)), fz1 k (hk 1 (by decide)), fz0 k (hk 0 (by decide))]
  obtain ⟨hz4_h, hz4, ⟨bz4, hlz4, _⟩, fz4⟩ := zeroBytes_spec (p := { alloc := stackBase + 4, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall16 4 (by decide)) (hfz03 _ (fun j hj => slot_ne (by omega)))).2
  obtain ⟨hz5_h, hz5, ⟨bz5, hlz5, _⟩, fz5⟩ := zeroBytes_spec (p := { alloc := stackBase + 5, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall16 5 (by decide)) ((fz4 _ (slot_ne (by decide))).trans (hfz03 _ (fun j hj => slot_ne (by omega))))).2
  obtain ⟨hz6_h, hz6, ⟨bz6, hlz6, _⟩, fz6⟩ := zeroBytes_spec (p := { alloc := stackBase + 6, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall16 6 (by decide)) ((fz5 _ (slot_ne (by decide))).trans ((fz4 _ (slot_ne (by decide))).trans (hfz03 _ (fun j hj => slot_ne (by omega)))))).2
  obtain ⟨hz7_h, hz7, ⟨bz7, hlz7, _⟩, fz7⟩ := zeroBytes_spec (p := { alloc := stackBase + 7, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall16 7 (by decide)) ((fz6 _ (slot_ne (by decide))).trans ((fz5 _ (slot_ne (by decide))).trans ((fz4 _ (slot_ne (by decide))).trans (hfz03 _ (fun j hj => slot_ne (by omega))))))).2
  have hfz47 : ∀ k, (∀ j : Nat, 4 ≤ j → j < 8 → k ≠ stackBase + j) → hz7_h k = hz3_h k := fun k hk => by
    rw [fz7 k (hk 7 (by decide) (by decide)), fz6 k (hk 6 (by decide) (by decide)), fz5 k (hk 5 (by decide) (by decide)), fz4 k (hk 4 (by decide) (by decide))]
  obtain ⟨hz8_h, hz8, ⟨bz8, hlz8, _⟩, fz8⟩ := zeroBytes_spec (p := { alloc := stackBase + 8, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall16 8 (by decide)) ((hfz47 _ (fun j _ hj => slot_ne (by omega))).trans (hfz03 _ (fun j hj => slot_ne (by omega))))).2
  obtain ⟨hz9_h, hz9, ⟨bz9, hlz9, _⟩, fz9⟩ := zeroBytes_spec (p := { alloc := stackBase + 9, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall16 9 (by decide)) ((fz8 _ (slot_ne (by decide))).trans ((hfz47 _ (fun j _ hj => slot_ne (by omega))).trans (hfz03 _ (fun j hj => slot_ne (by omega)))))).2
  obtain ⟨hz10_h, hz10, ⟨bz10, hlz10, _⟩, fz10⟩ := zeroBytes_spec (p := { alloc := stackBase + 10, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall16 10 (by decide)) ((fz9 _ (slot_ne (by decide))).trans ((fz8 _ (slot_ne (by decide))).trans ((hfz47 _ (fun j _ hj => slot_ne (by omega))).trans (hfz03 _ (fun j hj => slot_ne (by omega))))))).2
  obtain ⟨hz11_h, hz11, ⟨bz11, hlz11, _⟩, fz11⟩ := zeroBytes_spec (p := { alloc := stackBase + 11, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall16 11 (by decide)) ((fz10 _ (slot_ne (by decide))).trans ((fz9 _ (slot_ne (by decide))).trans ((fz8 _ (slot_ne (by decide))).trans ((hfz47 _ (fun j _ hj => slot_ne (by omega))).trans (hfz03 _ (fun j hj => slot_ne (by omega)))))))).2
  have hfz811 : ∀ k, (∀ j : Nat, 8 ≤ j → j < 12 → k ≠ stackBase + j) → hz11_h k = hz7_h k := fun k hk => by
    rw [fz11 k (hk 11 (by decide) (by decide)), fz10 k (hk 10 (by decide) (by decide)), fz9 k (hk 9 (by decide) (by decide)), fz8 k (hk 8 (by decide) (by decide))]
  obtain ⟨hz12_h, hz12, ⟨bz12, hlz12, _⟩, fz12⟩ := zeroBytes_spec (p := { alloc := stackBase + 12, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall16 12 (by decide)) ((hfz811 _ (fun j _ hj => slot_ne (by omega))).trans ((hfz47 _ (fun j _ hj => slot_ne (by omega))).trans (hfz03 _ (fun j hj => slot_ne (by omega)))))).2
  obtain ⟨hz13_h, hz13, ⟨bz13, hlz13, _⟩, fz13⟩ := zeroBytes_spec (p := { alloc := stackBase + 13, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall16 13 (by decide)) ((fz12 _ (slot_ne (by decide))).trans ((hfz811 _ (fun j _ hj => slot_ne (by omega))).trans ((hfz47 _ (fun j _ hj => slot_ne (by omega))).trans (hfz03 _ (fun j hj => slot_ne (by omega))))))).2
  have hfz_all : ∀ k, (∀ j : Nat, j < 14 → k ≠ stackBase + j) → hz13_h k = h16 k := fun k hk => by
    rw [fz13 k (hk 13 (by decide)), fz12 k (hk 12 (by decide)),
        hfz811 k (fun j _ hj => hk j (by omega)), hfz47 k (fun j _ hj => hk j (by omega)),
        hfz03 k (fun j hj => hk j (by omega))]
  have hsome_z : ∀ j : Nat, j < 14 → ∃ b, hz13_h (stackBase + j) = some b := by
    intro j hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨bz0, by rw [fz13 _ (slot_ne (by decide)), fz12 _ (slot_ne (by decide)), hfz811 _ (fun m hm _ => slot_ne (by omega)), hfz47 _ (fun m hm _ => slot_ne (by omega)), fz3 _ (slot_ne (by decide)), fz2 _ (slot_ne (by decide)), fz1 _ (slot_ne (by decide))]; exact hlz0⟩
    · exact ⟨bz1, by rw [fz13 _ (slot_ne (by decide)), fz12 _ (slot_ne (by decide)), hfz811 _ (fun m hm _ => slot_ne (by omega)), hfz47 _ (fun m hm _ => slot_ne (by omega)), fz3 _ (slot_ne (by decide)), fz2 _ (slot_ne (by decide))]; exact hlz1⟩
    · exact ⟨bz2, by rw [fz13 _ (slot_ne (by decide)), fz12 _ (slot_ne (by decide)), hfz811 _ (fun m hm _ => slot_ne (by omega)), hfz47 _ (fun m hm _ => slot_ne (by omega)), fz3 _ (slot_ne (by decide))]; exact hlz2⟩
    · exact ⟨bz3, by rw [fz13 _ (slot_ne (by decide)), fz12 _ (slot_ne (by decide)), hfz811 _ (fun m hm _ => slot_ne (by omega)), hfz47 _ (fun m hm _ => slot_ne (by omega))]; exact hlz3⟩
    · exact ⟨bz4, by rw [fz13 _ (slot_ne (by decide)), fz12 _ (slot_ne (by decide)), hfz811 _ (fun m hm _ => slot_ne (by omega)), fz7 _ (slot_ne (by decide)), fz6 _ (slot_ne (by decide)), fz5 _ (slot_ne (by decide))]; exact hlz4⟩
    · exact ⟨bz5, by rw [fz13 _ (slot_ne (by decide)), fz12 _ (slot_ne (by decide)), hfz811 _ (fun m hm _ => slot_ne (by omega)), fz7 _ (slot_ne (by decide)), fz6 _ (slot_ne (by decide))]; exact hlz5⟩
    · exact ⟨bz6, by rw [fz13 _ (slot_ne (by decide)), fz12 _ (slot_ne (by decide)), hfz811 _ (fun m hm _ => slot_ne (by omega)), fz7 _ (slot_ne (by decide))]; exact hlz6⟩
    · exact ⟨bz7, by rw [fz13 _ (slot_ne (by decide)), fz12 _ (slot_ne (by decide)), hfz811 _ (fun m hm _ => slot_ne (by omega))]; exact hlz7⟩
    · exact ⟨bz8, by rw [fz13 _ (slot_ne (by decide)), fz12 _ (slot_ne (by decide)), fz11 _ (slot_ne (by decide)), fz10 _ (slot_ne (by decide)), fz9 _ (slot_ne (by decide))]; exact hlz8⟩
    · exact ⟨bz9, by rw [fz13 _ (slot_ne (by decide)), fz12 _ (slot_ne (by decide)), fz11 _ (slot_ne (by decide)), fz10 _ (slot_ne (by decide))]; exact hlz9⟩
    · exact ⟨bz10, by rw [fz13 _ (slot_ne (by decide)), fz12 _ (slot_ne (by decide)), fz11 _ (slot_ne (by decide))]; exact hlz10⟩
    · exact ⟨bz11, by rw [fz13 _ (slot_ne (by decide)), fz12 _ (slot_ne (by decide))]; exact hlz11⟩
    · exact ⟨bz12, by rw [fz13 _ (slot_ne (by decide))]; exact hlz12⟩
    · exact ⟨bz13, hlz13⟩
  -- Free 13 down to 0
  obtain ⟨hf13_h, hf13, hn13, ff13⟩ := freeBlock_spec (h := hz13_h) (id := stackBase + 13) (hsome_z 13 (by decide))
  obtain ⟨hf12_h, hf12, hn12, ff12⟩ := freeBlock_spec (h := hf13_h) (id := stackBase + 12) (let ⟨b, hl⟩ := hsome_z 12 (by decide); ⟨b, by rw [ff13 _ (slot_ne (by decide))]; exact hl⟩)
  obtain ⟨hf11_h, hf11, hn11, ff11⟩ := freeBlock_spec (h := hf12_h) (id := stackBase + 11) (let ⟨b, hl⟩ := hsome_z 11 (by decide); ⟨b, by rw [ff12 _ (slot_ne (by decide)), ff13 _ (slot_ne (by decide))]; exact hl⟩)
  obtain ⟨hf10_h, hf10, hn10, ff10⟩ := freeBlock_spec (h := hf11_h) (id := stackBase + 10) (let ⟨b, hl⟩ := hsome_z 10 (by decide); ⟨b, by rw [ff11 _ (slot_ne (by decide)), ff12 _ (slot_ne (by decide)), ff13 _ (slot_ne (by decide))]; exact hl⟩)
  have hff10_13 : ∀ k, (∀ j : Nat, 10 ≤ j → j < 14 → k ≠ stackBase + j) → hf10_h k = hz13_h k := fun k hk => by
    rw [ff10 k (hk 10 (by decide) (by decide)), ff11 k (hk 11 (by decide) (by decide)), ff12 k (hk 12 (by decide) (by decide)), ff13 k (hk 13 (by decide) (by decide))]
  obtain ⟨hf9_h, hf9, hn9, ff9⟩ := freeBlock_spec (h := hf10_h) (id := stackBase + 9) (let ⟨b, hl⟩ := hsome_z 9 (by decide); ⟨b, by rw [hff10_13 _ (fun j hj _ => slot_ne (by omega))]; exact hl⟩)
  obtain ⟨hf8_h, hf8, hn8, ff8⟩ := freeBlock_spec (h := hf9_h) (id := stackBase + 8) (let ⟨b, hl⟩ := hsome_z 8 (by decide); ⟨b, by rw [ff9 _ (slot_ne (by decide)), hff10_13 _ (fun j hj _ => slot_ne (by omega))]; exact hl⟩)
  obtain ⟨hf7_h, hf7, hn7, ff7⟩ := freeBlock_spec (h := hf8_h) (id := stackBase + 7) (let ⟨b, hl⟩ := hsome_z 7 (by decide); ⟨b, by rw [ff8 _ (slot_ne (by decide)), ff9 _ (slot_ne (by decide)), hff10_13 _ (fun j hj _ => slot_ne (by omega))]; exact hl⟩)
  obtain ⟨hf6_h, hf6, hn6, ff6⟩ := freeBlock_spec (h := hf7_h) (id := stackBase + 6) (let ⟨b, hl⟩ := hsome_z 6 (by decide); ⟨b, by rw [ff7 _ (slot_ne (by decide)), ff8 _ (slot_ne (by decide)), ff9 _ (slot_ne (by decide)), hff10_13 _ (fun j hj _ => slot_ne (by omega))]; exact hl⟩)
  have hff6_9 : ∀ k, (∀ j : Nat, 6 ≤ j → j < 10 → k ≠ stackBase + j) → hf6_h k = hf10_h k := fun k hk => by
    rw [ff6 k (hk 6 (by decide) (by decide)), ff7 k (hk 7 (by decide) (by decide)), ff8 k (hk 8 (by decide) (by decide)), ff9 k (hk 9 (by decide) (by decide))]
  obtain ⟨hf5_h, hf5, hn5, ff5⟩ := freeBlock_spec (h := hf6_h) (id := stackBase + 5) (let ⟨b, hl⟩ := hsome_z 5 (by decide); ⟨b, by rw [hff6_9 _ (fun j hj _ => slot_ne (by omega)), hff10_13 _ (fun j hj _ => slot_ne (by omega))]; exact hl⟩)
  obtain ⟨hf4_h, hf4, hn4, ff4⟩ := freeBlock_spec (h := hf5_h) (id := stackBase + 4) (let ⟨b, hl⟩ := hsome_z 4 (by decide); ⟨b, by rw [ff5 _ (slot_ne (by decide)), hff6_9 _ (fun j hj _ => slot_ne (by omega)), hff10_13 _ (fun j hj _ => slot_ne (by omega))]; exact hl⟩)
  obtain ⟨hf3_h, hf3, hn3, ff3⟩ := freeBlock_spec (h := hf4_h) (id := stackBase + 3) (let ⟨b, hl⟩ := hsome_z 3 (by decide); ⟨b, by rw [ff4 _ (slot_ne (by decide)), ff5 _ (slot_ne (by decide)), hff6_9 _ (fun j hj _ => slot_ne (by omega)), hff10_13 _ (fun j hj _ => slot_ne (by omega))]; exact hl⟩)
  obtain ⟨hf2_h, hf2, hn2, ff2⟩ := freeBlock_spec (h := hf3_h) (id := stackBase + 2) (let ⟨b, hl⟩ := hsome_z 2 (by decide); ⟨b, by rw [ff3 _ (slot_ne (by decide)), ff4 _ (slot_ne (by decide)), ff5 _ (slot_ne (by decide)), hff6_9 _ (fun j hj _ => slot_ne (by omega)), hff10_13 _ (fun j hj _ => slot_ne (by omega))]; exact hl⟩)
  have hff2_5 : ∀ k, (∀ j : Nat, 2 ≤ j → j < 6 → k ≠ stackBase + j) → hf2_h k = hf6_h k := fun k hk => by
    rw [ff2 k (hk 2 (by decide) (by decide)), ff3 k (hk 3 (by decide) (by decide)), ff4 k (hk 4 (by decide) (by decide)), ff5 k (hk 5 (by decide) (by decide))]
  obtain ⟨hf1_h, hf1, hn1, ff1⟩ := freeBlock_spec (h := hf2_h) (id := stackBase + 1) (let ⟨b, hl⟩ := hsome_z 1 (by decide); ⟨b, by rw [hff2_5 _ (fun j hj _ => slot_ne (by omega)), hff6_9 _ (fun j hj _ => slot_ne (by omega)), hff10_13 _ (fun j hj _ => slot_ne (by omega))]; exact hl⟩)
  obtain ⟨hf0_h, hf0, hn0, ff0⟩ := freeBlock_spec (h := hf1_h) (id := stackBase + 0) (let ⟨b, hl⟩ := hsome_z 0 (by decide); ⟨b, by rw [ff1 _ (slot_ne (by decide)), hff2_5 _ (fun j hj _ => slot_ne (by omega)), hff6_9 _ (fun j hj _ => slot_ne (by omega)), hff10_13 _ (fun j hj _ => slot_ne (by omega))]; exact hl⟩)
  have hff_all : ∀ k, (∀ j : Nat, j < 14 → k ≠ stackBase + j) → hf0_h k = h16 k := fun k hk => by
    rw [ff0 k (hk 0 (by decide)), ff1 k (hk 1 (by decide)),
        hff2_5 k (fun j _ hj => hk j (by omega)), hff6_9 k (fun j _ hj => hk j (by omega)),
        hff10_13 k (fun j _ hj => hk j (by omega)), hfz_all k hk]
  have hsf_end : stackFresh hf0_h stackBase 14 := by
    intro j hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hn0
    · rw [ff0 _ (slot_ne (by decide))]; exact hn1
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide))]; exact hn2
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide))]; exact hn3
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide)), ff3 _ (slot_ne (by decide))]; exact hn4
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide)), ff3 _ (slot_ne (by decide)), ff4 _ (slot_ne (by decide))]; exact hn5
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), hff2_5 _ (fun m _ hm => slot_ne (by omega))]; exact hn6
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), hff2_5 _ (fun m _ hm => slot_ne (by omega)), ff6 _ (slot_ne (by decide))]; exact hn7
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), hff2_5 _ (fun m _ hm => slot_ne (by omega)), ff6 _ (slot_ne (by decide)), ff7 _ (slot_ne (by decide))]; exact hn8
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), hff2_5 _ (fun m _ hm => slot_ne (by omega)), ff6 _ (slot_ne (by decide)), ff7 _ (slot_ne (by decide)), ff8 _ (slot_ne (by decide))]; exact hn9
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), hff2_5 _ (fun m _ hm => slot_ne (by omega)), hff6_9 _ (fun m _ hm => slot_ne (by omega))]; exact hn10
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), hff2_5 _ (fun m _ hm => slot_ne (by omega)), hff6_9 _ (fun m _ hm => slot_ne (by omega)), ff10 _ (slot_ne (by decide))]; exact hn11
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), hff2_5 _ (fun m _ hm => slot_ne (by omega)), hff6_9 _ (fun m _ hm => slot_ne (by omega)), ff10 _ (slot_ne (by decide)), ff11 _ (slot_ne (by decide))]; exact hn12
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), hff2_5 _ (fun m _ hm => slot_ne (by omega)), hff6_9 _ (fun m _ hm => slot_ne (by omega)), ff10 _ (slot_ne (by decide)), ff11 _ (slot_ne (by decide)), ff12 _ (slot_ne (by decide))]; exact hn13
  refine ⟨hf0_h, ?_,
    geAlloc_of_frame hge16 (fun k hk => hff_all k fun j hj e => hne_ge j hj (e ▸ hk)),
    hsf_end, ?_, R,
    geAt_of_frame hR16 (fun k hk => hff_all k fun j hj e => hne_ge j hj (e ▸ hk)), hRMod⟩
  · unfold ge_add
    dsimp only [b_, scr] at haset hadd
    simp only [ha0, ha1, ha2, ha3, haset, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13,
      hadd, hz0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10, hz11, hz12, hz13,
      hf13, hf12, hf11, hf10, hf9, hf8, hf7, hf6, hf5, hf4, hf3, hf2, hf1, hf0, bind_ok_eq]; rfl
  · intro k hk
    by_cases hsl : ∃ j : Nat, j < 14 ∧ k = stackBase + j
    · rcases hsl with ⟨j, hj, rfl⟩; rw [hsf_end j hj, hsf j hj]
    · have hall : ∀ j : Nat, j < 14 → k ≠ stackBase + j := fun j hj e => hsl ⟨j, hj, e⟩
      have hnotscr : ¬ addScratchAllocMem scr k := fun hm => by
        rcases (hscr_mem _).mp hm with ⟨j, _, hj, e⟩; exact hall j hj e
      rw [hff_all k hall, f16 k hk hnotscr, hfr_5_15 k (fun j _ hj => hall j hj), hfr_05 k (fun j hj => hall j (by omega))]

/-! ### `ge_double` (both `scratch = none` and `scratch = some s`) -/

private theorem ge_double_body_spec (h : SepHeap) (ge a : Group_Element) (roA : Ptr)
    (scr : Double_Scratch) (P : ExtPt)
    (hge : geAlloc h ge) (hP : geAt h a P) (hscr : doubleScratchAlloc h scr)
    (hro : feAt h roA (2251799813685228 : U64) (2251799813685247 : U64)
      (2251799813685247 : U64) (2251799813685247 : U64) (2251799813685247 : U64))
    (hro_ns : ¬ doubleScratchAllocMem scr roA.alloc)
    (hdisj_ge : geDisjointFrom ge (doubleScratchAllocMem scr))
    (hdisj_a : geDisjointFrom a (doubleScratchAllocMem scr)) :
    ∃ h17,
      (∀ (α : Type) (k : SepHeap → Result α),
        (do
          let __hupd_426 ← field_fe_carry_square h scr.A (← field_fe_relax_cast h a.x)
          let __hupd_427 ← field_fe_carry_square __hupd_426 scr.B (← field_fe_relax_cast __hupd_426 a.y)
          let __hupd_428 ← field_fe_carry_square __hupd_427 scr.t0 (← field_fe_relax_cast __hupd_427 a.z)
          let __hupd_429 ← field_fe_carry_add __hupd_428 scr.C scr.t0 scr.t0
          let __hupd_430 ← field_fe_carry_mul __hupd_429 scr.D (← field_fe_relax_cast __hupd_429 roA) (← field_fe_relax_cast __hupd_429 scr.A)
          let __hupd_431 ← field_fe_add __hupd_430 scr.t1 a.x a.y
          let __hupd_432 ← field_fe_carry_square __hupd_431 scr.t2 scr.t1
          let __hupd_433 ← field_fe_carry_sub __hupd_432 scr.t3 scr.t2 scr.A
          let __hupd_434 ← field_fe_sub __hupd_433 scr.E scr.t3 scr.B
          let __hupd_435 ← field_fe_carry_add __hupd_434 scr.G scr.D scr.B
          let __hupd_436 ← field_fe_sub __hupd_435 scr.F scr.G scr.C
          let __hupd_437 ← field_fe_sub __hupd_436 scr.H scr.D scr.B
          let G_ ← field_fe_relax_cast __hupd_437 scr.G
          let __hupd_439 ← field_fe_carry_mul __hupd_437 ge.x scr.E scr.F
          let __hupd_440 ← field_fe_carry_mul __hupd_439 ge.y G_ scr.H
          let __hupd_441 ← field_fe_carry_mul __hupd_440 ge.t scr.E scr.H
          let __hupd_442 ← field_fe_carry_mul __hupd_441 ge.z scr.F G_
          k __hupd_442) = k h17) ∧
      geAlloc h17 ge ∧ doubleScratchAlloc h17 scr ∧
      (∀ k, ¬ geAllocMem ge k → ¬ doubleScratchAllocMem scr k → h17 k = h k) ∧
      ∃ R : ExtPt, geAt h17 ge R ∧ extModEq R (extDouble P) := by
  rcases hge with ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩, hgx, hgy, hgz, hgt⟩
  rcases hP with ⟨⟨ax0, ax1, ax2, ax3, ax4, hax, htax, haxv⟩,
                  ⟨ay0, ay1, ay2, ay3, ay4, hay, htay, hayv⟩,
                  ⟨az0, az1, az2, az3, az4, haz, htaz, hazv⟩, _⟩
  rcases hscr with ⟨hnodup, hallscr⟩
  have hroLB : LooseBound (2251799813685228 : U64) (2251799813685247 : U64)
      (2251799813685247 : U64) (2251799813685247 : U64) (2251799813685247 : U64) :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hroVal : eval51 (2251799813685228 : U64) (2251799813685247 : U64)
      (2251799813685247 : U64) (2251799813685247 : U64) (2251799813685247 : U64) = ed25519A := by decide
  have hne_s : ∀ (i j : Nat) (hi : i < 12) (hj : j < 12), i ≠ j →
      ((doubleScratchList scr).map Ptr.alloc)[i]'(by simp [doubleScratchList]; omega) ≠
      ((doubleScratchList scr).map Ptr.alloc)[j]'(by simp [doubleScratchList]; omega) :=
    fun i j hi hj hij => list_nodup_ne hnodup (by simp [doubleScratchList]; omega) (by simp [doubleScratchList]; omega) hij
  have hmem_s : ∀ p ∈ doubleScratchList scr, doubleScratchAllocMem scr p.alloc :=
    fun p hp => List.mem_map_of_mem hp
  have hne_a_s : ∀ p ∈ doubleScratchList scr,
      a.x.alloc ≠ p.alloc ∧ a.y.alloc ≠ p.alloc ∧ a.z.alloc ≠ p.alloc :=
    fun p hp => ⟨fun e => hdisj_a.1 (e ▸ hmem_s p hp), fun e => hdisj_a.2.1 (e ▸ hmem_s p hp),
                 fun e => hdisj_a.2.2.1 (e ▸ hmem_s p hp)⟩
  have hne_ge_s : ∀ p ∈ doubleScratchList scr,
      ge.x.alloc ≠ p.alloc ∧ ge.y.alloc ≠ p.alloc ∧ ge.z.alloc ≠ p.alloc ∧ ge.t.alloc ≠ p.alloc :=
    fun p hp => ⟨fun e => hdisj_ge.1 (e ▸ hmem_s p hp), fun e => hdisj_ge.2.1 (e ▸ hmem_s p hp),
                 fun e => hdisj_ge.2.2.1 (e ▸ hmem_s p hp), fun e => hdisj_ge.2.2.2 (e ▸ hmem_s p hp)⟩
  have hne_ro_s : ∀ p ∈ doubleScratchList scr, roA.alloc ≠ p.alloc :=
    fun p hp e => hro_ns (e ▸ hmem_s p hp)
  -- Index map for doubleScratchList: 0:A, 1:B, 2:C, 3:D, 4:G, 5:t0, 6:t2, 7:t3, 8:E, 9:F, 10:H, 11:t1
  -- 1: A = a.x^2
  obtain ⟨h1, s1, hA1, f1, A0, A1, A2, A3, A4, hAAt1, hATB, hAV⟩ :=
    field_fe_carry_square_spec h scr.A a.x ax0 ax1 ax2 ax3 ax4 (hallscr _ (by simp [doubleScratchList])) hax (tight_to_loose htax)
  -- 2: B = a.y^2
  obtain ⟨h2, s2, hB2, f2, B0, B1, B2, B3, B4, hBAt2, hBTB, hBV⟩ :=
    field_fe_carry_square_spec h1 scr.B a.y ay0 ay1 ay2 ay3 ay4
      (feAlloc_of_frame (hallscr _ (by simp [doubleScratchList])) (f1 _ (hne_s 1 0 (by decide) (by decide) (by decide))))
      (feAt_of_frame hay (f1 _ (hne_a_s _ (by simp [doubleScratchList])).2.1)) (tight_to_loose htay)
  -- 3: t0 = a.z^2
  obtain ⟨h3, s3, ht03, f3, t00, t01, t02, t03, t04, ht0At3, ht0TB, ht0V⟩ :=
    field_fe_carry_square_spec h2 scr.t0 a.z az0 az1 az2 az3 az4
      (feAlloc_of_frame (hallscr _ (by simp [doubleScratchList])) ((f2 _ (hne_s 5 1 (by decide) (by decide) (by decide))).trans (f1 _ (hne_s 5 0 (by decide) (by decide) (by decide)))))
      (feAt_of_frame haz ((f2 _ (hne_a_s _ (by simp [doubleScratchList])).2.2).trans (f1 _ (hne_a_s _ (by simp [doubleScratchList])).2.2))) (tight_to_loose htaz)
  -- 4: C = t0 + t0 (carry_add)
  obtain ⟨h4, s4, hC4, f4, Cv, ⟨C0, C1, C2, C3, C4, hCAt4, hCTB, hCv_eq⟩, hCV⟩ :=
    field_fe_carry_add_spec h3 scr.C scr.t0 scr.t0 (eval51 t00 t01 t02 t03 t04) (eval51 t00 t01 t02 t03 t04)
      (feAlloc_of_frame (hallscr _ (by simp [doubleScratchList])) ((f3 _ (hne_s 2 5 (by decide) (by decide) (by decide))).trans ((f2 _ (hne_s 2 1 (by decide) (by decide) (by decide))).trans (f1 _ (hne_s 2 0 (by decide) (by decide) (by decide))))))
      ⟨t00, t01, t02, t03, t04, ht0At3, ht0TB, rfl⟩ ⟨t00, t01, t02, t03, t04, ht0At3, ht0TB, rfl⟩
  have hfr_04 : ∀ k, k ≠ scr.A.alloc → k ≠ scr.B.alloc → k ≠ scr.t0.alloc → k ≠ scr.C.alloc → h4 k = h k :=
    fun k h0 h1' h2' h3' => by rw [f4 k h3', f3 k h2', f2 k h1', f1 k h0]
  -- 5: D = FE_A * A
  have hAAt4 := feAt_of_frame hAAt1 ((f4 _ (hne_s 0 2 (by decide) (by decide) (by decide))).trans ((f3 _ (hne_s 0 5 (by decide) (by decide) (by decide))).trans (f2 _ (hne_s 0 1 (by decide) (by decide) (by decide)))))
  obtain ⟨h5, s5, hD5, f5, D0, D1, D2, D3, D4, hDAt5, hDTB, hDV⟩ :=
    field_fe_carry_mul_spec h4 scr.D roA scr.A _ _ _ _ _ A0 A1 A2 A3 A4
      (feAlloc_of_frame (hallscr _ (by simp [doubleScratchList])) (hfr_04 _ (hne_s 3 0 (by decide) (by decide) (by decide)) (hne_s 3 1 (by decide) (by decide) (by decide)) (hne_s 3 5 (by decide) (by decide) (by decide)) (hne_s 3 2 (by decide) (by decide) (by decide))))
      (feAt_of_frame hro (hfr_04 _ (hne_ro_s _ (by simp [doubleScratchList])) (hne_ro_s _ (by simp [doubleScratchList])) (hne_ro_s _ (by simp [doubleScratchList])) (hne_ro_s _ (by simp [doubleScratchList]))))
      hAAt4 hroLB (tight_to_loose hATB)
  -- 6: t1 = a.x + a.y
  obtain ⟨h6, s6, ht16, f6, t10, t11, t12, t13, t14, ht1At6, ht1LB, ht1V⟩ :=
    field_fe_add_spec h5 scr.t1 a.x a.y ax0 ax1 ax2 ax3 ax4 ay0 ay1 ay2 ay3 ay4
      (feAlloc_of_frame (hallscr _ (by simp [doubleScratchList])) ((f5 _ (hne_s 11 3 (by decide) (by decide) (by decide))).trans (hfr_04 _ (hne_s 11 0 (by decide) (by decide) (by decide)) (hne_s 11 1 (by decide) (by decide) (by decide)) (hne_s 11 5 (by decide) (by decide) (by decide)) (hne_s 11 2 (by decide) (by decide) (by decide)))))
      (feAt_of_frame hax ((f5 _ (hne_a_s _ (by simp [doubleScratchList])).1).trans (hfr_04 _ (hne_a_s _ (by simp [doubleScratchList])).1 (hne_a_s _ (by simp [doubleScratchList])).1 (hne_a_s _ (by simp [doubleScratchList])).1 (hne_a_s _ (by simp [doubleScratchList])).1)))
      (feAt_of_frame hay ((f5 _ (hne_a_s _ (by simp [doubleScratchList])).2.1).trans (hfr_04 _ (hne_a_s _ (by simp [doubleScratchList])).2.1 (hne_a_s _ (by simp [doubleScratchList])).2.1 (hne_a_s _ (by simp [doubleScratchList])).2.1 (hne_a_s _ (by simp [doubleScratchList])).2.1))) htax htay
  -- 7: t2 = t1^2
  have hfr_06 : ∀ k, k ≠ scr.A.alloc → k ≠ scr.B.alloc → k ≠ scr.t0.alloc → k ≠ scr.C.alloc → k ≠ scr.D.alloc → k ≠ scr.t1.alloc → h6 k = h k :=
    fun k h0 h1' h2' h3' h4' h5' => by rw [f6 k h5', f5 k h4', hfr_04 k h0 h1' h2' h3']
  obtain ⟨h7, s7, ht27, f7, t20, t21, t22, t23, t24, ht2At7, ht2TB, ht2V⟩ :=
    field_fe_carry_square_spec h6 scr.t2 scr.t1 t10 t11 t12 t13 t14
      (feAlloc_of_frame (hallscr _ (by simp [doubleScratchList])) (hfr_06 _ (hne_s 6 0 (by decide) (by decide) (by decide)) (hne_s 6 1 (by decide) (by decide) (by decide)) (hne_s 6 5 (by decide) (by decide) (by decide)) (hne_s 6 2 (by decide) (by decide) (by decide)) (hne_s 6 3 (by decide) (by decide) (by decide)) (hne_s 6 11 (by decide) (by decide) (by decide))))
      ht1At6 ht1LB
  -- 8: t3 = t2 - A (carry_sub)
  have hAAt7 := feAt_of_frame hAAt4 ((f7 _ (hne_s 0 6 (by decide) (by decide) (by decide))).trans ((f6 _ (hne_s 0 11 (by decide) (by decide) (by decide))).trans (f5 _ (hne_s 0 3 (by decide) (by decide) (by decide)))))
  obtain ⟨h8, s8, ht38, f8, t3v, ⟨t30, t31, t32, t33, t34, ht3At8, ht3TB, ht3v_eq⟩, ht3V⟩ :=
    field_fe_carry_sub_spec h7 scr.t3 scr.t2 scr.A (eval51 t20 t21 t22 t23 t24) (eval51 A0 A1 A2 A3 A4)
      (feAlloc_of_frame (hallscr _ (by simp [doubleScratchList])) ((f7 _ (hne_s 7 6 (by decide) (by decide) (by decide))).trans (hfr_06 _ (hne_s 7 0 (by decide) (by decide) (by decide)) (hne_s 7 1 (by decide) (by decide) (by decide)) (hne_s 7 5 (by decide) (by decide) (by decide)) (hne_s 7 2 (by decide) (by decide) (by decide)) (hne_s 7 3 (by decide) (by decide) (by decide)) (hne_s 7 11 (by decide) (by decide) (by decide)))))
      ⟨t20, t21, t22, t23, t24, ht2At7, ht2TB, rfl⟩ ⟨A0, A1, A2, A3, A4, hAAt7, hATB, rfl⟩
  have hfr_48 : ∀ k, k ≠ scr.D.alloc → k ≠ scr.t1.alloc → k ≠ scr.t2.alloc → k ≠ scr.t3.alloc → h8 k = h4 k :=
    fun k h0 h1' h2' h3' => by rw [f8 k h3', f7 k h2', f6 k h1', f5 k h0]
  -- 9: E = t3 - B
  have hBAt8 := feAt_of_frame hBAt2 ((hfr_48 _ (hne_s 1 3 (by decide) (by decide) (by decide)) (hne_s 1 11 (by decide) (by decide) (by decide)) (hne_s 1 6 (by decide) (by decide) (by decide)) (hne_s 1 7 (by decide) (by decide) (by decide))).trans ((f4 _ (hne_s 1 2 (by decide) (by decide) (by decide))).trans (f3 _ (hne_s 1 5 (by decide) (by decide) (by decide)))))
  have hCAt8 := feAt_of_frame hCAt4 (hfr_48 _ (hne_s 2 3 (by decide) (by decide) (by decide)) (hne_s 2 11 (by decide) (by decide) (by decide)) (hne_s 2 6 (by decide) (by decide) (by decide)) (hne_s 2 7 (by decide) (by decide) (by decide)))
  have hDAt8 := feAt_of_frame hDAt5 ((f8 _ (hne_s 3 7 (by decide) (by decide) (by decide))).trans ((f7 _ (hne_s 3 6 (by decide) (by decide) (by decide))).trans (f6 _ (hne_s 3 11 (by decide) (by decide) (by decide)))))
  obtain ⟨h9, s9, hE9, f9, E0, E1, E2, E3, E4, hEAt9, hELB, hEV⟩ :=
    field_fe_sub_spec h8 scr.E scr.t3 scr.B t30 t31 t32 t33 t34 B0 B1 B2 B3 B4
      (feAlloc_of_frame (hallscr _ (by simp [doubleScratchList])) ((hfr_48 _ (hne_s 8 3 (by decide) (by decide) (by decide)) (hne_s 8 11 (by decide) (by decide) (by decide)) (hne_s 8 6 (by decide) (by decide) (by decide)) (hne_s 8 7 (by decide) (by decide) (by decide))).trans (hfr_04 _ (hne_s 8 0 (by decide) (by decide) (by decide)) (hne_s 8 1 (by decide) (by decide) (by decide)) (hne_s 8 5 (by decide) (by decide) (by decide)) (hne_s 8 2 (by decide) (by decide) (by decide)))))
      ht3At8 hBAt8 ht3TB hBTB
  -- 10: G = D + B (carry_add)
  obtain ⟨h10, s10, hG10, f10, Gv, ⟨G0, G1, G2, G3, G4, hGAt10, hGTB, hGv_eq⟩, hGV⟩ :=
    field_fe_carry_add_spec h9 scr.G scr.D scr.B (eval51 D0 D1 D2 D3 D4) (eval51 B0 B1 B2 B3 B4)
      (feAlloc_of_frame (hallscr _ (by simp [doubleScratchList])) ((f9 _ (hne_s 4 8 (by decide) (by decide) (by decide))).trans ((hfr_48 _ (hne_s 4 3 (by decide) (by decide) (by decide)) (hne_s 4 11 (by decide) (by decide) (by decide)) (hne_s 4 6 (by decide) (by decide) (by decide)) (hne_s 4 7 (by decide) (by decide) (by decide))).trans (hfr_04 _ (hne_s 4 0 (by decide) (by decide) (by decide)) (hne_s 4 1 (by decide) (by decide) (by decide)) (hne_s 4 5 (by decide) (by decide) (by decide)) (hne_s 4 2 (by decide) (by decide) (by decide))))))
      ⟨D0, D1, D2, D3, D4, feAt_of_frame hDAt8 (f9 _ (hne_s 3 8 (by decide) (by decide) (by decide))), hDTB, rfl⟩
      ⟨B0, B1, B2, B3, B4, feAt_of_frame hBAt8 (f9 _ (hne_s 1 8 (by decide) (by decide) (by decide))), hBTB, rfl⟩
  -- 11: F = G - C
  obtain ⟨h11, s11, hF11, f11, F0, F1, F2, F3, F4, hFAt11, hFLB, hFV⟩ :=
    field_fe_sub_spec h10 scr.F scr.G scr.C G0 G1 G2 G3 G4 C0 C1 C2 C3 C4
      (feAlloc_of_frame (hallscr _ (by simp [doubleScratchList])) ((f10 _ (hne_s 9 4 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 9 8 (by decide) (by decide) (by decide))).trans ((hfr_48 _ (hne_s 9 3 (by decide) (by decide) (by decide)) (hne_s 9 11 (by decide) (by decide) (by decide)) (hne_s 9 6 (by decide) (by decide) (by decide)) (hne_s 9 7 (by decide) (by decide) (by decide))).trans (hfr_04 _ (hne_s 9 0 (by decide) (by decide) (by decide)) (hne_s 9 1 (by decide) (by decide) (by decide)) (hne_s 9 5 (by decide) (by decide) (by decide)) (hne_s 9 2 (by decide) (by decide) (by decide)))))))
      hGAt10 (feAt_of_frame hCAt8 ((f10 _ (hne_s 2 4 (by decide) (by decide) (by decide))).trans (f9 _ (hne_s 2 8 (by decide) (by decide) (by decide))))) hGTB hCTB
  -- 12: H = D - B
  obtain ⟨h12, s12, hH12, f12, H0, H1, H2, H3, H4, hHAt12, hHLB, hHV⟩ :=
    field_fe_sub_spec h11 scr.H scr.D scr.B D0 D1 D2 D3 D4 B0 B1 B2 B3 B4
      (feAlloc_of_frame (hallscr _ (by simp [doubleScratchList])) ((f11 _ (hne_s 10 9 (by decide) (by decide) (by decide))).trans ((f10 _ (hne_s 10 4 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 10 8 (by decide) (by decide) (by decide))).trans ((hfr_48 _ (hne_s 10 3 (by decide) (by decide) (by decide)) (hne_s 10 11 (by decide) (by decide) (by decide)) (hne_s 10 6 (by decide) (by decide) (by decide)) (hne_s 10 7 (by decide) (by decide) (by decide))).trans (hfr_04 _ (hne_s 10 0 (by decide) (by decide) (by decide)) (hne_s 10 1 (by decide) (by decide) (by decide)) (hne_s 10 5 (by decide) (by decide) (by decide)) (hne_s 10 2 (by decide) (by decide) (by decide))))))))
      (feAt_of_frame hDAt8 ((f11 _ (hne_s 3 9 (by decide) (by decide) (by decide))).trans ((f10 _ (hne_s 3 4 (by decide) (by decide) (by decide))).trans (f9 _ (hne_s 3 8 (by decide) (by decide) (by decide))))))
      (feAt_of_frame hBAt8 ((f11 _ (hne_s 1 9 (by decide) (by decide) (by decide))).trans ((f10 _ (hne_s 1 4 (by decide) (by decide) (by decide))).trans (f9 _ (hne_s 1 8 (by decide) (by decide) (by decide)))))) hDTB hBTB
  have hfr_012 : ∀ k, ¬ doubleScratchAllocMem scr k → h12 k = h k := fun k hk => by
    have hns : ∀ p ∈ doubleScratchList scr, k ≠ p.alloc := fun p hp e => hk (e ▸ hmem_s p hp)
    rw [f12 k (hns _ (by simp [doubleScratchList])), f11 k (hns _ (by simp [doubleScratchList])),
        f10 k (hns _ (by simp [doubleScratchList])), f9 k (hns _ (by simp [doubleScratchList])),
        hfr_48 k (hns _ (by simp [doubleScratchList])) (hns _ (by simp [doubleScratchList])) (hns _ (by simp [doubleScratchList])) (hns _ (by simp [doubleScratchList])),
        hfr_04 k (hns _ (by simp [doubleScratchList])) (hns _ (by simp [doubleScratchList])) (hns _ (by simp [doubleScratchList])) (hns _ (by simp [doubleScratchList]))]
  have hEAt12 := feAt_of_frame hEAt9 ((f12 _ (hne_s 8 10 (by decide) (by decide) (by decide))).trans ((f11 _ (hne_s 8 9 (by decide) (by decide) (by decide))).trans (f10 _ (hne_s 8 4 (by decide) (by decide) (by decide)))))
  have hGAt12 := feAt_of_frame hGAt10 ((f12 _ (hne_s 4 10 (by decide) (by decide) (by decide))).trans (f11 _ (hne_s 4 9 (by decide) (by decide) (by decide))))
  have hFAt12 := feAt_of_frame hFAt11 (f12 _ (hne_s 9 10 (by decide) (by decide) (by decide)))
  -- 13-16: ge.{x,y,t,z}
  obtain ⟨h13, s13, hgx13, f13, rx0, rx1, rx2, rx3, rx4, hrx13, htrx, hrxV⟩ :=
    field_fe_carry_mul_spec h12 ge.x scr.E scr.F E0 E1 E2 E3 E4 F0 F1 F2 F3 F4
      (feAlloc_of_frame hgx (hfr_012 _ hdisj_ge.1)) hEAt12 hFAt12 hELB hFLB
  obtain ⟨h14, s14, hgy14, f14, ry0, ry1, ry2, ry3, ry4, hry14, htry, hryV⟩ :=
    field_fe_carry_mul_spec h13 ge.y scr.G scr.H G0 G1 G2 G3 G4 H0 H1 H2 H3 H4
      (feAlloc_of_frame hgy ((f13 _ hxy.symm).trans (hfr_012 _ hdisj_ge.2.1)))
      (feAt_of_frame hGAt12 (f13 _ (hne_ge_s _ (by simp [doubleScratchList])).1.symm))
      (feAt_of_frame hHAt12 (f13 _ (hne_ge_s _ (by simp [doubleScratchList])).1.symm)) (tight_to_loose hGTB) hHLB
  obtain ⟨h15, s15, hgt15, f15, rt0, rt1, rt2, rt3, rt4, hrt15, htrt, hrtV⟩ :=
    field_fe_carry_mul_spec h14 ge.t scr.E scr.H E0 E1 E2 E3 E4 H0 H1 H2 H3 H4
      (feAlloc_of_frame hgt ((f14 _ hyt.symm).trans ((f13 _ hxt.symm).trans (hfr_012 _ hdisj_ge.2.2.2))))
      (feAt_of_frame hEAt12 ((f14 _ (hne_ge_s _ (by simp [doubleScratchList])).2.1.symm).trans (f13 _ (hne_ge_s _ (by simp [doubleScratchList])).1.symm)))
      (feAt_of_frame hHAt12 ((f14 _ (hne_ge_s _ (by simp [doubleScratchList])).2.1.symm).trans (f13 _ (hne_ge_s _ (by simp [doubleScratchList])).1.symm))) hELB hHLB
  obtain ⟨h16, s16, hgz16, f16, rz0, rz1, rz2, rz3, rz4, hrz16, htrz, hrzV⟩ :=
    field_fe_carry_mul_spec h15 ge.z scr.F scr.G F0 F1 F2 F3 F4 G0 G1 G2 G3 G4
      (feAlloc_of_frame hgz ((f15 _ hzt).trans ((f14 _ hyz.symm).trans ((f13 _ hxz.symm).trans (hfr_012 _ hdisj_ge.2.2.1)))))
      (feAt_of_frame hFAt12 ((f15 _ (hne_ge_s _ (by simp [doubleScratchList])).2.2.2.symm).trans ((f14 _ (hne_ge_s _ (by simp [doubleScratchList])).2.1.symm).trans (f13 _ (hne_ge_s _ (by simp [doubleScratchList])).1.symm))))
      (feAt_of_frame hGAt12 ((f15 _ (hne_ge_s _ (by simp [doubleScratchList])).2.2.2.symm).trans ((f14 _ (hne_ge_s _ (by simp [doubleScratchList])).2.1.symm).trans (f13 _ (hne_ge_s _ (by simp [doubleScratchList])).1.symm)))) hFLB (tight_to_loose hGTB)
  have hfr_12_16 : ∀ k, ¬ geAllocMem ge k → h16 k = h12 k := fun k hk => by
    rw [f16 k (fun e => hk (Or.inr (Or.inr (Or.inl e)))),
        f15 k (fun e => hk (Or.inr (Or.inr (Or.inr e)))),
        f14 k (fun e => hk (Or.inr (Or.inl e))),
        f13 k (fun e => hk (Or.inl e))]
  have hscr16 : doubleScratchAlloc h16 scr := by
    refine ⟨hnodup, fun p hp => ?_⟩
    have hnotge : ¬ geAllocMem ge p.alloc := by
      have h' := hne_ge_s p hp
      rintro (e | e | e | e)
      · exact h'.1 e.symm
      · exact h'.2.1 e.symm
      · exact h'.2.2.1 e.symm
      · exact h'.2.2.2 e.symm
    apply feAlloc_of_frame (h := h12) _ (hfr_12_16 p.alloc hnotge)
    simp only [doubleScratchList, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact feAlloc_of_frame hA1 ((f12 _ (hne_s 0 10 (by decide) (by decide) (by decide))).trans ((f11 _ (hne_s 0 9 (by decide) (by decide) (by decide))).trans ((f10 _ (hne_s 0 4 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 0 8 (by decide) (by decide) (by decide))).trans ((hfr_48 _ (hne_s 0 3 (by decide) (by decide) (by decide)) (hne_s 0 11 (by decide) (by decide) (by decide)) (hne_s 0 6 (by decide) (by decide) (by decide)) (hne_s 0 7 (by decide) (by decide) (by decide))).trans ((f4 _ (hne_s 0 2 (by decide) (by decide) (by decide))).trans ((f3 _ (hne_s 0 5 (by decide) (by decide) (by decide))).trans (f2 _ (hne_s 0 1 (by decide) (by decide) (by decide))))))))))
    · exact feAlloc_of_frame hB2 ((f12 _ (hne_s 1 10 (by decide) (by decide) (by decide))).trans ((f11 _ (hne_s 1 9 (by decide) (by decide) (by decide))).trans ((f10 _ (hne_s 1 4 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 1 8 (by decide) (by decide) (by decide))).trans ((hfr_48 _ (hne_s 1 3 (by decide) (by decide) (by decide)) (hne_s 1 11 (by decide) (by decide) (by decide)) (hne_s 1 6 (by decide) (by decide) (by decide)) (hne_s 1 7 (by decide) (by decide) (by decide))).trans ((f4 _ (hne_s 1 2 (by decide) (by decide) (by decide))).trans (f3 _ (hne_s 1 5 (by decide) (by decide) (by decide)))))))))
    · exact feAlloc_of_frame hC4 ((f12 _ (hne_s 2 10 (by decide) (by decide) (by decide))).trans ((f11 _ (hne_s 2 9 (by decide) (by decide) (by decide))).trans ((f10 _ (hne_s 2 4 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 2 8 (by decide) (by decide) (by decide))).trans (hfr_48 _ (hne_s 2 3 (by decide) (by decide) (by decide)) (hne_s 2 11 (by decide) (by decide) (by decide)) (hne_s 2 6 (by decide) (by decide) (by decide)) (hne_s 2 7 (by decide) (by decide) (by decide)))))))
    · exact feAlloc_of_frame hD5 ((f12 _ (hne_s 3 10 (by decide) (by decide) (by decide))).trans ((f11 _ (hne_s 3 9 (by decide) (by decide) (by decide))).trans ((f10 _ (hne_s 3 4 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 3 8 (by decide) (by decide) (by decide))).trans ((f8 _ (hne_s 3 7 (by decide) (by decide) (by decide))).trans ((f7 _ (hne_s 3 6 (by decide) (by decide) (by decide))).trans (f6 _ (hne_s 3 11 (by decide) (by decide) (by decide)))))))))
    · exact feAlloc_of_frame hG10 ((f12 _ (hne_s 4 10 (by decide) (by decide) (by decide))).trans (f11 _ (hne_s 4 9 (by decide) (by decide) (by decide))))
    · exact feAlloc_of_frame ht03 ((f12 _ (hne_s 5 10 (by decide) (by decide) (by decide))).trans ((f11 _ (hne_s 5 9 (by decide) (by decide) (by decide))).trans ((f10 _ (hne_s 5 4 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 5 8 (by decide) (by decide) (by decide))).trans ((hfr_48 _ (hne_s 5 3 (by decide) (by decide) (by decide)) (hne_s 5 11 (by decide) (by decide) (by decide)) (hne_s 5 6 (by decide) (by decide) (by decide)) (hne_s 5 7 (by decide) (by decide) (by decide))).trans (f4 _ (hne_s 5 2 (by decide) (by decide) (by decide))))))))
    · exact feAlloc_of_frame ht27 ((f12 _ (hne_s 6 10 (by decide) (by decide) (by decide))).trans ((f11 _ (hne_s 6 9 (by decide) (by decide) (by decide))).trans ((f10 _ (hne_s 6 4 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 6 8 (by decide) (by decide) (by decide))).trans (f8 _ (hne_s 6 7 (by decide) (by decide) (by decide)))))))
    · exact feAlloc_of_frame ht38 ((f12 _ (hne_s 7 10 (by decide) (by decide) (by decide))).trans ((f11 _ (hne_s 7 9 (by decide) (by decide) (by decide))).trans ((f10 _ (hne_s 7 4 (by decide) (by decide) (by decide))).trans (f9 _ (hne_s 7 8 (by decide) (by decide) (by decide))))))
    · exact feAlloc_of_frame hE9 ((f12 _ (hne_s 8 10 (by decide) (by decide) (by decide))).trans ((f11 _ (hne_s 8 9 (by decide) (by decide) (by decide))).trans (f10 _ (hne_s 8 4 (by decide) (by decide) (by decide)))))
    · exact feAlloc_of_frame hF11 (f12 _ (hne_s 9 10 (by decide) (by decide) (by decide)))
    · exact hH12
    · exact feAlloc_of_frame ht16 ((f12 _ (hne_s 11 10 (by decide) (by decide) (by decide))).trans ((f11 _ (hne_s 11 9 (by decide) (by decide) (by decide))).trans ((f10 _ (hne_s 11 4 (by decide) (by decide) (by decide))).trans ((f9 _ (hne_s 11 8 (by decide) (by decide) (by decide))).trans ((f8 _ (hne_s 11 7 (by decide) (by decide) (by decide))).trans (f7 _ (hne_s 11 6 (by decide) (by decide) (by decide))))))))
  -- Algebraic match with extDouble P
  rw [haxv] at hAV; rw [hayv] at hBV; rw [hazv] at ht0V
  rw [← hCv_eq] at hCV; rw [hroVal] at hDV; rw [haxv, hayv] at ht1V; rw [← ht3v_eq] at ht3V; rw [← hGv_eq] at hGV
  have hC_m : eval51 C0 C1 C2 C3 C4 % p25519 = (2 * (P.Z * P.Z % p25519)) % p25519 := by
    rw [hCV, mod_add_congr (ht0V.trans (Nat.mod_mod _ _).symm) (ht0V.trans (Nat.mod_mod _ _).symm), ← Nat.two_mul]
  have hD_m : eval51 D0 D1 D2 D3 D4 % p25519 = (ed25519A * (P.X * P.X % p25519)) % p25519 :=
    hDV.trans (mod_mul_congr rfl (hAV.trans (Nat.mod_mod _ _).symm))
  have ht2_m : eval51 t20 t21 t22 t23 t24 % p25519 =
      ((P.X + P.Y) % p25519 * ((P.X + P.Y) % p25519)) % p25519 := by
    rw [ht2V, ht1V, Nat.mul_mod, ← Nat.mod_mod (P.X + P.Y) p25519, ← Nat.mul_mod]
  have ht3_m : eval51 t30 t31 t32 t33 t34 % p25519 =
      modSubP ((P.X + P.Y) % p25519 * ((P.X + P.Y) % p25519) % p25519) (P.X * P.X % p25519) := by
    rw [ht3V, modSubP_congr ht2_m hAV, modSubP_congr (Nat.mod_mod _ _) (Nat.mod_mod _ _)]
  have hE_m : eval51 E0 E1 E2 E3 E4 % p25519 =
      modSubP (modSubP ((P.X + P.Y) % p25519 * ((P.X + P.Y) % p25519) % p25519) (P.X * P.X % p25519)) (P.Y * P.Y % p25519) := by
    rw [mod_eq_of_add_eq hEV, modSubP_congr ht3_m hBV, modSubP_congr (modSubP_mod _ _) (Nat.mod_mod _ _)]
  have hG_m : eval51 G0 G1 G2 G3 G4 % p25519 =
      (ed25519A * (P.X * P.X % p25519) % p25519 + P.Y * P.Y % p25519) % p25519 := by
    rw [hGV, Nat.add_mod, hD_m, hBV, ← Nat.mod_mod (ed25519A * _) p25519, ← Nat.mod_mod (P.Y * P.Y) p25519, ← Nat.add_mod]
  have hF_m : eval51 F0 F1 F2 F3 F4 % p25519 =
      modSubP ((ed25519A * (P.X * P.X % p25519) % p25519 + P.Y * P.Y % p25519) % p25519) (2 * (P.Z * P.Z % p25519) % p25519) := by
    rw [mod_eq_of_add_eq hFV, modSubP_congr hG_m hC_m, modSubP_congr (Nat.mod_mod _ _) (Nat.mod_mod _ _)]
  have hH_m : eval51 H0 H1 H2 H3 H4 % p25519 =
      modSubP (ed25519A * (P.X * P.X % p25519) % p25519) (P.Y * P.Y % p25519) := by
    rw [mod_eq_of_add_eq hHV, modSubP_congr hD_m hBV, modSubP_congr (Nat.mod_mod _ _) (Nat.mod_mod _ _)]
  refine ⟨h16, ?_,
    ⟨⟨hxy, hxz, hxt, hyz, hyt, hzt⟩,
     feAlloc_of_frame hgx13 ((f16 _ hxz).trans ((f15 _ hxt).trans (f14 _ hxy))),
     feAlloc_of_frame hgy14 ((f16 _ hyz).trans (f15 _ hyt)),
     hgz16, feAlloc_of_frame hgt15 (f16 _ hzt.symm)⟩,
    hscr16, fun k hk1 hk2 => (hfr_12_16 k hk1).trans (hfr_012 k hk2),
    { X := eval51 rx0 rx1 rx2 rx3 rx4, Y := eval51 ry0 ry1 ry2 ry3 ry4,
      Z := eval51 rz0 rz1 rz2 rz3 rz4, T := eval51 rt0 rt1 rt2 rt3 rt4 }, ?_, ?_⟩
  · intro α k
    unfold field_fe_relax_cast
    simp only [pure_bind_eq, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13, s14, s15, s16, bind_ok_eq]
  · exact ⟨⟨rx0, rx1, rx2, rx3, rx4, feAt_of_frame hrx13 ((f16 _ hxz).trans ((f15 _ hxt).trans (f14 _ hxy))), htrx, rfl⟩,
           ⟨ry0, ry1, ry2, ry3, ry4, feAt_of_frame hry14 ((f16 _ hyz).trans (f15 _ hyt)), htry, rfl⟩,
           ⟨rz0, rz1, rz2, rz3, rz4, hrz16, htrz, rfl⟩,
           ⟨rt0, rt1, rt2, rt3, rt4, feAt_of_frame hrt15 (f16 _ hzt.symm), htrt, rfl⟩⟩
  · unfold extModEq extDouble; dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hrxV, Nat.mul_mod, hE_m, hF_m, ← modSubP_mod (modSubP _ _), ← modSubP_mod ((ed25519A * _ % p25519 + _) % p25519), ← Nat.mul_mod, Nat.mod_mod]
    · rw [hryV, Nat.mul_mod, hG_m, hH_m, ← Nat.mod_mod (ed25519A * _ % p25519 + _) p25519, ← modSubP_mod (ed25519A * _ % p25519), ← Nat.mul_mod, Nat.mod_mod]
    · rw [hrzV, Nat.mul_mod, hF_m, hG_m, ← modSubP_mod ((ed25519A * _ % p25519 + _) % p25519), ← Nat.mod_mod (ed25519A * _ % p25519 + _) p25519, ← Nat.mul_mod, Nat.mod_mod]; rw [Nat.mod_mod]
    · rw [hrtV, Nat.mul_mod, hE_m, hH_m, ← modSubP_mod (modSubP _ _), ← modSubP_mod (ed25519A * _ % p25519), ← Nat.mul_mod, Nat.mod_mod]

private theorem ge_double_none_spec (h : SepHeap) (stackBase : AllocId) (ge a : Group_Element)
    (P : ExtPt) (hsf : stackFresh h stackBase 13) (hge : geAlloc h ge) (hP : geAt h a P) :
    ∃ h', ge_double h stackBase ge a none = .ok h' ∧ geAlloc h' ge ∧
      stackFresh h' stackBase 13 ∧
      (∀ k, ¬ geAllocMem ge k → h' k = h k) ∧
      ∃ R : ExtPt, geAt h' ge R ∧ extModEq R (extDouble P) := by
  have hne_ge : ∀ j : Nat, j < 13 → ¬ geAllocMem ge (stackBase + j) := fun j hj => geAlloc_ne_of_none hge (hsf j hj)
  have hne_a : ∀ j : Nat, j < 13 → ¬ geAllocMem a (stackBase + j) := fun j hj => geAt_ne_of_none hP (hsf j hj)
  obtain ⟨h0, hro, hroAlloc, hroAt, fro⟩ := allocConstU64Arr_5_spec (h := h) (id := stackBase + 0)
    (2251799813685228 : U64) (2251799813685247 : U64) (2251799813685247 : U64)
    (2251799813685247 : U64) (2251799813685247 : U64) (hsf 0 (by decide))
  let roA : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  have hn0 : ∀ j : Nat, 1 ≤ j → j < 13 → h0 (stackBase + j) = none := fun j hlo hhi => by
    rw [fro _ (slot_ne (by omega))]; exact hsf j hhi
  obtain ⟨h1, ha1, ⟨b1, hl1, hs1⟩, fa1⟩ := allocBlock_spec (h := h0) (id := stackBase + 1) (sz := 40) (hn0 1 (by decide) (by decide))
  obtain ⟨h2, ha2, ⟨b2, hl2, hs2⟩, fa2⟩ := allocBlock_spec (h := h1) (id := stackBase + 2) (sz := 40) (by rw [fa1 _ (slot_ne (by decide))]; exact hn0 2 (by decide) (by decide))
  obtain ⟨h3, ha3, ⟨b3, hl3, hs3⟩, fa3⟩ := allocBlock_spec (h := h2) (id := stackBase + 3) (sz := 40) (by rw [fa2 _ (slot_ne (by decide)), fa1 _ (slot_ne (by decide))]; exact hn0 3 (by decide) (by decide))
  obtain ⟨h4, ha4, ⟨b4, hl4, hs4⟩, fa4⟩ := allocBlock_spec (h := h3) (id := stackBase + 4) (sz := 40) (by rw [fa3 _ (slot_ne (by decide)), fa2 _ (slot_ne (by decide)), fa1 _ (slot_ne (by decide))]; exact hn0 4 (by decide) (by decide))
  have hfa14 : ∀ k, (∀ j : Nat, 1 ≤ j → j < 5 → k ≠ stackBase + j) → h4 k = h0 k := fun k hk => by
    rw [fa4 k (hk 4 (by decide) (by decide)), fa3 k (hk 3 (by decide) (by decide)), fa2 k (hk 2 (by decide) (by decide)), fa1 k (hk 1 (by decide) (by decide))]
  obtain ⟨h5, ha5, ⟨b5, hl5, hs5⟩, fa5⟩ := allocBlock_spec (h := h4) (id := stackBase + 5) (sz := 40) (by rw [hfa14 _ (fun j _ hj => slot_ne (by omega))]; exact hn0 5 (by decide) (by decide))
  obtain ⟨h6, ha6, ⟨b6, hl6, hs6⟩, fa6⟩ := allocBlock_spec (h := h5) (id := stackBase + 6) (sz := 40) (by rw [fa5 _ (slot_ne (by decide)), hfa14 _ (fun j _ hj => slot_ne (by omega))]; exact hn0 6 (by decide) (by decide))
  obtain ⟨h7, ha7, ⟨b7, hl7, hs7⟩, fa7⟩ := allocBlock_spec (h := h6) (id := stackBase + 7) (sz := 40) (by rw [fa6 _ (slot_ne (by decide)), fa5 _ (slot_ne (by decide)), hfa14 _ (fun j _ hj => slot_ne (by omega))]; exact hn0 7 (by decide) (by decide))
  obtain ⟨h8, ha8, ⟨b8, hl8, hs8⟩, fa8⟩ := allocBlock_spec (h := h7) (id := stackBase + 8) (sz := 40) (by rw [fa7 _ (slot_ne (by decide)), fa6 _ (slot_ne (by decide)), fa5 _ (slot_ne (by decide)), hfa14 _ (fun j _ hj => slot_ne (by omega))]; exact hn0 8 (by decide) (by decide))
  have hfa58 : ∀ k, (∀ j : Nat, 5 ≤ j → j < 9 → k ≠ stackBase + j) → h8 k = h4 k := fun k hk => by
    rw [fa8 k (hk 8 (by decide) (by decide)), fa7 k (hk 7 (by decide) (by decide)), fa6 k (hk 6 (by decide) (by decide)), fa5 k (hk 5 (by decide) (by decide))]
  obtain ⟨h9, ha9, ⟨b9, hl9, hs9⟩, fa9⟩ := allocBlock_spec (h := h8) (id := stackBase + 9) (sz := 40) (by rw [hfa58 _ (fun j _ hj => slot_ne (by omega)), hfa14 _ (fun j _ hj => slot_ne (by omega))]; exact hn0 9 (by decide) (by decide))
  obtain ⟨h10, ha10, ⟨b10, hl10, hs10⟩, fa10⟩ := allocBlock_spec (h := h9) (id := stackBase + 10) (sz := 40) (by rw [fa9 _ (slot_ne (by decide)), hfa58 _ (fun j _ hj => slot_ne (by omega)), hfa14 _ (fun j _ hj => slot_ne (by omega))]; exact hn0 10 (by decide) (by decide))
  obtain ⟨h11, ha11, ⟨b11, hl11, hs11⟩, fa11⟩ := allocBlock_spec (h := h10) (id := stackBase + 11) (sz := 40) (by rw [fa10 _ (slot_ne (by decide)), fa9 _ (slot_ne (by decide)), hfa58 _ (fun j _ hj => slot_ne (by omega)), hfa14 _ (fun j _ hj => slot_ne (by omega))]; exact hn0 11 (by decide) (by decide))
  obtain ⟨h12, ha12, ⟨b12, hl12, hs12⟩, fa12⟩ := allocBlock_spec (h := h11) (id := stackBase + 12) (sz := 40) (by rw [fa11 _ (slot_ne (by decide)), fa10 _ (slot_ne (by decide)), fa9 _ (slot_ne (by decide)), hfa58 _ (fun j _ hj => slot_ne (by omega)), hfa14 _ (fun j _ hj => slot_ne (by omega))]; exact hn0 12 (by decide) (by decide))
  have hfa912 : ∀ k, (∀ j : Nat, 9 ≤ j → j < 13 → k ≠ stackBase + j) → h12 k = h8 k := fun k hk => by
    rw [fa12 k (hk 12 (by decide) (by decide)), fa11 k (hk 11 (by decide) (by decide)), fa10 k (hk 10 (by decide) (by decide)), fa9 k (hk 9 (by decide) (by decide))]
  have hfa_all : ∀ k, (∀ j : Nat, 1 ≤ j → j < 13 → k ≠ stackBase + j) → h12 k = h0 k := fun k hk => by
    rw [hfa912 k (fun j hlo hhi => hk j (by omega) hhi), hfa58 k (fun j hlo hhi => hk j (by omega) (by omega)), hfa14 k (fun j hlo hhi => hk j hlo (by omega))]
  let tmp : Double_Scratch :=
    { A := { alloc := stackBase + 1, offset := (0 : I64) },
      B := { alloc := stackBase + 2, offset := (0 : I64) },
      C := { alloc := stackBase + 3, offset := (0 : I64) },
      D := { alloc := stackBase + 4, offset := (0 : I64) },
      G := { alloc := stackBase + 5, offset := (0 : I64) },
      t0 := { alloc := stackBase + 6, offset := (0 : I64) },
      t2 := { alloc := stackBase + 7, offset := (0 : I64) },
      t3 := { alloc := stackBase + 8, offset := (0 : I64) },
      E := { alloc := stackBase + 9, offset := (0 : I64) },
      F := { alloc := stackBase + 10, offset := (0 : I64) },
      H := { alloc := stackBase + 11, offset := (0 : I64) },
      t1 := { alloc := stackBase + 12, offset := (0 : I64) } }
  have htmp_mem : ∀ k, doubleScratchAllocMem tmp k ↔ ∃ j : Nat, 1 ≤ j ∧ j < 13 ∧ k = stackBase + j := by
    intro k; simp only [doubleScratchAllocMem, doubleScratchList, tmp, List.map, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨1, by omega, by omega, rfl⟩
      · exact ⟨2, by omega, by omega, rfl⟩
      · exact ⟨3, by omega, by omega, rfl⟩
      · exact ⟨4, by omega, by omega, rfl⟩
      · exact ⟨5, by omega, by omega, rfl⟩
      · exact ⟨6, by omega, by omega, rfl⟩
      · exact ⟨7, by omega, by omega, rfl⟩
      · exact ⟨8, by omega, by omega, rfl⟩
      · exact ⟨9, by omega, by omega, rfl⟩
      · exact ⟨10, by omega, by omega, rfl⟩
      · exact ⟨11, by omega, by omega, rfl⟩
      · exact ⟨12, by omega, by omega, rfl⟩
    · rintro ⟨j, hlo, hhi, rfl⟩
      have hc : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have htmpAlloc12 : doubleScratchAlloc h12 tmp := by
    refine ⟨?_, ?_⟩
    · simp only [doubleScratchList, tmp, List.map, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil]
      refine ⟨⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
              ⟨slot_ne (by decide), slot_ne (by decide)⟩,
              slot_ne (by decide), ⟨id, trivial⟩⟩
    · intro p hp
      simp only [doubleScratchList, tmp, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨rfl, b1, by rw [hfa912 _ (fun j _ _ => slot_ne (by omega)), hfa58 _ (fun j _ _ => slot_ne (by omega)), fa4 _ (slot_ne (by decide)), fa3 _ (slot_ne (by decide)), fa2 _ (slot_ne (by decide))]; exact hl1, by omega⟩
      · exact ⟨rfl, b2, by rw [hfa912 _ (fun j _ _ => slot_ne (by omega)), hfa58 _ (fun j _ _ => slot_ne (by omega)), fa4 _ (slot_ne (by decide)), fa3 _ (slot_ne (by decide))]; exact hl2, by omega⟩
      · exact ⟨rfl, b3, by rw [hfa912 _ (fun j _ _ => slot_ne (by omega)), hfa58 _ (fun j _ _ => slot_ne (by omega)), fa4 _ (slot_ne (by decide))]; exact hl3, by omega⟩
      · exact ⟨rfl, b4, by rw [hfa912 _ (fun j _ _ => slot_ne (by omega)), hfa58 _ (fun j _ _ => slot_ne (by omega))]; exact hl4, by omega⟩
      · exact ⟨rfl, b5, by rw [hfa912 _ (fun j _ _ => slot_ne (by omega)), fa8 _ (slot_ne (by decide)), fa7 _ (slot_ne (by decide)), fa6 _ (slot_ne (by decide))]; exact hl5, by omega⟩
      · exact ⟨rfl, b6, by rw [hfa912 _ (fun j _ _ => slot_ne (by omega)), fa8 _ (slot_ne (by decide)), fa7 _ (slot_ne (by decide))]; exact hl6, by omega⟩
      · exact ⟨rfl, b7, by rw [hfa912 _ (fun j _ _ => slot_ne (by omega)), fa8 _ (slot_ne (by decide))]; exact hl7, by omega⟩
      · exact ⟨rfl, b8, by rw [hfa912 _ (fun j _ _ => slot_ne (by omega))]; exact hl8, by omega⟩
      · exact ⟨rfl, b9, by rw [fa12 _ (slot_ne (by decide)), fa11 _ (slot_ne (by decide)), fa10 _ (slot_ne (by decide))]; exact hl9, by omega⟩
      · exact ⟨rfl, b10, by rw [fa12 _ (slot_ne (by decide)), fa11 _ (slot_ne (by decide))]; exact hl10, by omega⟩
      · exact ⟨rfl, b11, by rw [fa12 _ (slot_ne (by decide))]; exact hl11, by omega⟩
      · exact ⟨rfl, b12, hl12, by omega⟩
  have hro_ntmp : ¬ doubleScratchAllocMem tmp roA.alloc := fun hm => by
    rcases (htmp_mem _).mp hm with ⟨j, hlo, _, e⟩; exact slot_ne (by omega) e
  have hge12 := geAlloc_of_frame hge fun k hk =>
    (hfa_all k fun j _ hj e => hne_ge j hj (e ▸ hk)).trans (fro k fun e => hne_ge 0 (by decide) (e ▸ hk))
  have hP12 := geAt_of_frame hP fun k hk =>
    (hfa_all k fun j _ hj e => hne_a j hj (e ▸ hk)).trans (fro k fun e => hne_a 0 (by decide) (e ▸ hk))
  have hroAt12 := feAt_of_frame hroAt (hfa_all _ fun j hlo _ => slot_ne (by omega))
  have hdisj_ge_t : geDisjointFrom ge (doubleScratchAllocMem tmp) :=
    ⟨fun hm => by rcases (htmp_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_ge j hj (e ▸ Or.inl rfl),
     fun hm => by rcases (htmp_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_ge j hj (e ▸ Or.inr (Or.inl rfl)),
     fun hm => by rcases (htmp_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_ge j hj (e ▸ Or.inr (Or.inr (Or.inl rfl))),
     fun hm => by rcases (htmp_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_ge j hj (e ▸ Or.inr (Or.inr (Or.inr rfl)))⟩
  have hdisj_a_t : geDisjointFrom a (doubleScratchAllocMem tmp) :=
    ⟨fun hm => by rcases (htmp_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_a j hj (e ▸ Or.inl rfl),
     fun hm => by rcases (htmp_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_a j hj (e ▸ Or.inr (Or.inl rfl)),
     fun hm => by rcases (htmp_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_a j hj (e ▸ Or.inr (Or.inr (Or.inl rfl))),
     fun hm => by rcases (htmp_mem _).mp hm with ⟨j, _, hj, e⟩; exact hne_a j hj (e ▸ Or.inr (Or.inr (Or.inr rfl)))⟩
  obtain ⟨h13, hbody, hge13, htmp13, f13, R, hR13, hRMod⟩ :=
    ge_double_body_spec h12 ge a roA tmp P hge12 hP12 htmpAlloc12 hroAt12 hro_ntmp hdisj_ge_t hdisj_a_t
  have hro13 := feAlloc_of_frame hroAlloc ((f13 _ (hne_ge 0 (by decide)) hro_ntmp).trans (hfa_all _ fun j hlo _ => slot_ne (by omega)))
  have hall13 : ∀ j : Nat, 1 ≤ j → j < 13 → feAlloc h13 { alloc := stackBase + j, offset := (0 : I64) } := by
    intro j hlo hhi
    have hc : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact htmp13.2 _ (by simp [doubleScratchList, tmp])
  obtain ⟨hz1_h, hz1, ⟨bz1, hlz1, _⟩, fz1⟩ := zeroBytes_spec (p := { alloc := stackBase + 1, offset := 0 }) (n := 40) rfl (hall13 1 (by decide) (by decide)).2
  obtain ⟨hz2_h, hz2, ⟨bz2, hlz2, _⟩, fz2⟩ := zeroBytes_spec (p := { alloc := stackBase + 2, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall13 2 (by decide) (by decide)) (fz1 _ (slot_ne (by decide)))).2
  obtain ⟨hz3_h, hz3, ⟨bz3, hlz3, _⟩, fz3⟩ := zeroBytes_spec (p := { alloc := stackBase + 3, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall13 3 (by decide) (by decide)) ((fz2 _ (slot_ne (by decide))).trans (fz1 _ (slot_ne (by decide))))).2
  obtain ⟨hz4_h, hz4, ⟨bz4, hlz4, _⟩, fz4⟩ := zeroBytes_spec (p := { alloc := stackBase + 4, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall13 4 (by decide) (by decide)) ((fz3 _ (slot_ne (by decide))).trans ((fz2 _ (slot_ne (by decide))).trans (fz1 _ (slot_ne (by decide)))))).2
  have hfz14 : ∀ k, (∀ j : Nat, 1 ≤ j → j < 5 → k ≠ stackBase + j) → hz4_h k = h13 k := fun k hk => by
    rw [fz4 k (hk 4 (by decide) (by decide)), fz3 k (hk 3 (by decide) (by decide)), fz2 k (hk 2 (by decide) (by decide)), fz1 k (hk 1 (by decide) (by decide))]
  obtain ⟨hz5_h, hz5, ⟨bz5, hlz5, _⟩, fz5⟩ := zeroBytes_spec (p := { alloc := stackBase + 5, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall13 5 (by decide) (by decide)) (hfz14 _ (fun j _ _ => slot_ne (by omega)))).2
  obtain ⟨hz6_h, hz6, ⟨bz6, hlz6, _⟩, fz6⟩ := zeroBytes_spec (p := { alloc := stackBase + 6, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall13 6 (by decide) (by decide)) ((fz5 _ (slot_ne (by decide))).trans (hfz14 _ (fun j _ _ => slot_ne (by omega))))).2
  obtain ⟨hz7_h, hz7, ⟨bz7, hlz7, _⟩, fz7⟩ := zeroBytes_spec (p := { alloc := stackBase + 7, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall13 7 (by decide) (by decide)) ((fz6 _ (slot_ne (by decide))).trans ((fz5 _ (slot_ne (by decide))).trans (hfz14 _ (fun j _ _ => slot_ne (by omega)))))).2
  obtain ⟨hz8_h, hz8, ⟨bz8, hlz8, _⟩, fz8⟩ := zeroBytes_spec (p := { alloc := stackBase + 8, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall13 8 (by decide) (by decide)) ((fz7 _ (slot_ne (by decide))).trans ((fz6 _ (slot_ne (by decide))).trans ((fz5 _ (slot_ne (by decide))).trans (hfz14 _ (fun j _ _ => slot_ne (by omega))))))).2
  have hfz58 : ∀ k, (∀ j : Nat, 5 ≤ j → j < 9 → k ≠ stackBase + j) → hz8_h k = hz4_h k := fun k hk => by
    rw [fz8 k (hk 8 (by decide) (by decide)), fz7 k (hk 7 (by decide) (by decide)), fz6 k (hk 6 (by decide) (by decide)), fz5 k (hk 5 (by decide) (by decide))]
  obtain ⟨hz9_h, hz9, ⟨bz9, hlz9, _⟩, fz9⟩ := zeroBytes_spec (p := { alloc := stackBase + 9, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall13 9 (by decide) (by decide)) ((hfz58 _ (fun j _ _ => slot_ne (by omega))).trans (hfz14 _ (fun j _ _ => slot_ne (by omega))))).2
  obtain ⟨hz10_h, hz10, ⟨bz10, hlz10, _⟩, fz10⟩ := zeroBytes_spec (p := { alloc := stackBase + 10, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall13 10 (by decide) (by decide)) ((fz9 _ (slot_ne (by decide))).trans ((hfz58 _ (fun j _ _ => slot_ne (by omega))).trans (hfz14 _ (fun j _ _ => slot_ne (by omega)))))).2
  obtain ⟨hz11_h, hz11, ⟨bz11, hlz11, _⟩, fz11⟩ := zeroBytes_spec (p := { alloc := stackBase + 11, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall13 11 (by decide) (by decide)) ((fz10 _ (slot_ne (by decide))).trans ((fz9 _ (slot_ne (by decide))).trans ((hfz58 _ (fun j _ _ => slot_ne (by omega))).trans (hfz14 _ (fun j _ _ => slot_ne (by omega))))))).2
  obtain ⟨hz12_h, hz12, ⟨bz12, hlz12, _⟩, fz12⟩ := zeroBytes_spec (p := { alloc := stackBase + 12, offset := 0 }) (n := 40) rfl (feAlloc_of_frame (hall13 12 (by decide) (by decide)) ((fz11 _ (slot_ne (by decide))).trans ((fz10 _ (slot_ne (by decide))).trans ((fz9 _ (slot_ne (by decide))).trans ((hfz58 _ (fun j _ _ => slot_ne (by omega))).trans (hfz14 _ (fun j _ _ => slot_ne (by omega)))))))).2
  have hfz912 : ∀ k, (∀ j : Nat, 9 ≤ j → j < 13 → k ≠ stackBase + j) → hz12_h k = hz8_h k := fun k hk => by
    rw [fz12 k (hk 12 (by decide) (by decide)), fz11 k (hk 11 (by decide) (by decide)), fz10 k (hk 10 (by decide) (by decide)), fz9 k (hk 9 (by decide) (by decide))]
  have hfz_all : ∀ k, (∀ j : Nat, 1 ≤ j → j < 13 → k ≠ stackBase + j) → hz12_h k = h13 k := fun k hk => by
    rw [hfz912 k (fun j _ hj => hk j (by omega) hj), hfz58 k (fun j _ hj => hk j (by omega) (by omega)), hfz14 k (fun j hlo hj => hk j hlo (by omega))]
  have hsome_z : ∀ j : Nat, j < 13 → ∃ b, hz12_h (stackBase + j) = some b := by
    intro j hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hro13 with ⟨_, b0, hl0, _⟩; exact ⟨b0, by rw [hfz_all _ (fun m hm _ => slot_ne (by omega))]; exact hl0⟩
    · exact ⟨bz1, by rw [hfz912 _ (fun m _ _ => slot_ne (by omega)), hfz58 _ (fun m _ _ => slot_ne (by omega)), fz4 _ (slot_ne (by decide)), fz3 _ (slot_ne (by decide)), fz2 _ (slot_ne (by decide))]; exact hlz1⟩
    · exact ⟨bz2, by rw [hfz912 _ (fun m _ _ => slot_ne (by omega)), hfz58 _ (fun m _ _ => slot_ne (by omega)), fz4 _ (slot_ne (by decide)), fz3 _ (slot_ne (by decide))]; exact hlz2⟩
    · exact ⟨bz3, by rw [hfz912 _ (fun m _ _ => slot_ne (by omega)), hfz58 _ (fun m _ _ => slot_ne (by omega)), fz4 _ (slot_ne (by decide))]; exact hlz3⟩
    · exact ⟨bz4, by rw [hfz912 _ (fun m _ _ => slot_ne (by omega)), hfz58 _ (fun m _ _ => slot_ne (by omega))]; exact hlz4⟩
    · exact ⟨bz5, by rw [hfz912 _ (fun m _ _ => slot_ne (by omega)), fz8 _ (slot_ne (by decide)), fz7 _ (slot_ne (by decide)), fz6 _ (slot_ne (by decide))]; exact hlz5⟩
    · exact ⟨bz6, by rw [hfz912 _ (fun m _ _ => slot_ne (by omega)), fz8 _ (slot_ne (by decide)), fz7 _ (slot_ne (by decide))]; exact hlz6⟩
    · exact ⟨bz7, by rw [hfz912 _ (fun m _ _ => slot_ne (by omega)), fz8 _ (slot_ne (by decide))]; exact hlz7⟩
    · exact ⟨bz8, by rw [hfz912 _ (fun m _ _ => slot_ne (by omega))]; exact hlz8⟩
    · exact ⟨bz9, by rw [fz12 _ (slot_ne (by decide)), fz11 _ (slot_ne (by decide)), fz10 _ (slot_ne (by decide))]; exact hlz9⟩
    · exact ⟨bz10, by rw [fz12 _ (slot_ne (by decide)), fz11 _ (slot_ne (by decide))]; exact hlz10⟩
    · exact ⟨bz11, by rw [fz12 _ (slot_ne (by decide))]; exact hlz11⟩
    · exact ⟨bz12, hlz12⟩
  obtain ⟨hf12_h, hf12, hn12, ff12⟩ := freeBlock_spec (h := hz12_h) (id := stackBase + 12) (hsome_z 12 (by decide))
  obtain ⟨hf11_h, hf11, hn11, ff11⟩ := freeBlock_spec (h := hf12_h) (id := stackBase + 11) (let ⟨b, hl⟩ := hsome_z 11 (by decide); ⟨b, by rw [ff12 _ (slot_ne (by decide))]; exact hl⟩)
  obtain ⟨hf10_h, hf10, hn10, ff10⟩ := freeBlock_spec (h := hf11_h) (id := stackBase + 10) (let ⟨b, hl⟩ := hsome_z 10 (by decide); ⟨b, by rw [ff11 _ (slot_ne (by decide)), ff12 _ (slot_ne (by decide))]; exact hl⟩)
  obtain ⟨hf9_h, hf9, hn9, ff9⟩ := freeBlock_spec (h := hf10_h) (id := stackBase + 9) (let ⟨b, hl⟩ := hsome_z 9 (by decide); ⟨b, by rw [ff10 _ (slot_ne (by decide)), ff11 _ (slot_ne (by decide)), ff12 _ (slot_ne (by decide))]; exact hl⟩)
  have hff9_12 : ∀ k, (∀ j : Nat, 9 ≤ j → j < 13 → k ≠ stackBase + j) → hf9_h k = hz12_h k := fun k hk => by
    rw [ff9 k (hk 9 (by decide) (by decide)), ff10 k (hk 10 (by decide) (by decide)), ff11 k (hk 11 (by decide) (by decide)), ff12 k (hk 12 (by decide) (by decide))]
  obtain ⟨hf8_h, hf8, hn8, ff8⟩ := freeBlock_spec (h := hf9_h) (id := stackBase + 8) (let ⟨b, hl⟩ := hsome_z 8 (by decide); ⟨b, by rw [hff9_12 _ (fun j _ _ => slot_ne (by omega))]; exact hl⟩)
  obtain ⟨hf7_h, hf7, hn7, ff7⟩ := freeBlock_spec (h := hf8_h) (id := stackBase + 7) (let ⟨b, hl⟩ := hsome_z 7 (by decide); ⟨b, by rw [ff8 _ (slot_ne (by decide)), hff9_12 _ (fun j _ _ => slot_ne (by omega))]; exact hl⟩)
  obtain ⟨hf6_h, hf6, hn6, ff6⟩ := freeBlock_spec (h := hf7_h) (id := stackBase + 6) (let ⟨b, hl⟩ := hsome_z 6 (by decide); ⟨b, by rw [ff7 _ (slot_ne (by decide)), ff8 _ (slot_ne (by decide)), hff9_12 _ (fun j _ _ => slot_ne (by omega))]; exact hl⟩)
  obtain ⟨hf5_h, hf5, hn5, ff5⟩ := freeBlock_spec (h := hf6_h) (id := stackBase + 5) (let ⟨b, hl⟩ := hsome_z 5 (by decide); ⟨b, by rw [ff6 _ (slot_ne (by decide)), ff7 _ (slot_ne (by decide)), ff8 _ (slot_ne (by decide)), hff9_12 _ (fun j _ _ => slot_ne (by omega))]; exact hl⟩)
  have hff5_8 : ∀ k, (∀ j : Nat, 5 ≤ j → j < 9 → k ≠ stackBase + j) → hf5_h k = hf9_h k := fun k hk => by
    rw [ff5 k (hk 5 (by decide) (by decide)), ff6 k (hk 6 (by decide) (by decide)), ff7 k (hk 7 (by decide) (by decide)), ff8 k (hk 8 (by decide) (by decide))]
  obtain ⟨hf4_h, hf4, hn4, ff4⟩ := freeBlock_spec (h := hf5_h) (id := stackBase + 4) (let ⟨b, hl⟩ := hsome_z 4 (by decide); ⟨b, by rw [hff5_8 _ (fun j _ _ => slot_ne (by omega)), hff9_12 _ (fun j _ _ => slot_ne (by omega))]; exact hl⟩)
  obtain ⟨hf3_h, hf3, hn3, ff3⟩ := freeBlock_spec (h := hf4_h) (id := stackBase + 3) (let ⟨b, hl⟩ := hsome_z 3 (by decide); ⟨b, by rw [ff4 _ (slot_ne (by decide)), hff5_8 _ (fun j _ _ => slot_ne (by omega)), hff9_12 _ (fun j _ _ => slot_ne (by omega))]; exact hl⟩)
  obtain ⟨hf2_h, hf2, hn2, ff2⟩ := freeBlock_spec (h := hf3_h) (id := stackBase + 2) (let ⟨b, hl⟩ := hsome_z 2 (by decide); ⟨b, by rw [ff3 _ (slot_ne (by decide)), ff4 _ (slot_ne (by decide)), hff5_8 _ (fun j _ _ => slot_ne (by omega)), hff9_12 _ (fun j _ _ => slot_ne (by omega))]; exact hl⟩)
  obtain ⟨hf1_h, hf1, hn1, ff1⟩ := freeBlock_spec (h := hf2_h) (id := stackBase + 1) (let ⟨b, hl⟩ := hsome_z 1 (by decide); ⟨b, by rw [ff2 _ (slot_ne (by decide)), ff3 _ (slot_ne (by decide)), ff4 _ (slot_ne (by decide)), hff5_8 _ (fun j _ _ => slot_ne (by omega)), hff9_12 _ (fun j _ _ => slot_ne (by omega))]; exact hl⟩)
  have hff1_4 : ∀ k, (∀ j : Nat, 1 ≤ j → j < 5 → k ≠ stackBase + j) → hf1_h k = hf5_h k := fun k hk => by
    rw [ff1 k (hk 1 (by decide) (by decide)), ff2 k (hk 2 (by decide) (by decide)), ff3 k (hk 3 (by decide) (by decide)), ff4 k (hk 4 (by decide) (by decide))]
  obtain ⟨hf0_h, hf0, hn0', ff0⟩ := freeBlock_spec (h := hf1_h) (id := stackBase + 0) (let ⟨b, hl⟩ := hsome_z 0 (by decide); ⟨b, by rw [hff1_4 _ (fun j _ _ => slot_ne (by omega)), hff5_8 _ (fun j _ _ => slot_ne (by omega)), hff9_12 _ (fun j _ _ => slot_ne (by omega))]; exact hl⟩)
  have hff_all : ∀ k, (∀ j : Nat, j < 13 → k ≠ stackBase + j) → hf0_h k = h13 k := fun k hk => by
    rw [ff0 k (hk 0 (by decide)), hff1_4 k (fun j _ hj => hk j (by omega)), hff5_8 k (fun j _ hj => hk j (by omega)), hff9_12 k (fun j _ hj => hk j (by omega)), hfz_all k (fun j _ hj => hk j hj)]
  have hsf_end : stackFresh hf0_h stackBase 13 := by
    intro j hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hn0'
    · rw [ff0 _ (slot_ne (by decide))]; exact hn1
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide))]; exact hn2
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide))]; exact hn3
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide)), ff3 _ (slot_ne (by decide))]; exact hn4
    · rw [ff0 _ (slot_ne (by decide)), hff1_4 _ (fun m _ _ => slot_ne (by omega))]; exact hn5
    · rw [ff0 _ (slot_ne (by decide)), hff1_4 _ (fun m _ _ => slot_ne (by omega)), ff5 _ (slot_ne (by decide))]; exact hn6
    · rw [ff0 _ (slot_ne (by decide)), hff1_4 _ (fun m _ _ => slot_ne (by omega)), ff5 _ (slot_ne (by decide)), ff6 _ (slot_ne (by decide))]; exact hn7
    · rw [ff0 _ (slot_ne (by decide)), hff1_4 _ (fun m _ _ => slot_ne (by omega)), ff5 _ (slot_ne (by decide)), ff6 _ (slot_ne (by decide)), ff7 _ (slot_ne (by decide))]; exact hn8
    · rw [ff0 _ (slot_ne (by decide)), hff1_4 _ (fun m _ _ => slot_ne (by omega)), hff5_8 _ (fun m _ _ => slot_ne (by omega))]; exact hn9
    · rw [ff0 _ (slot_ne (by decide)), hff1_4 _ (fun m _ _ => slot_ne (by omega)), hff5_8 _ (fun m _ _ => slot_ne (by omega)), ff9 _ (slot_ne (by decide))]; exact hn10
    · rw [ff0 _ (slot_ne (by decide)), hff1_4 _ (fun m _ _ => slot_ne (by omega)), hff5_8 _ (fun m _ _ => slot_ne (by omega)), ff9 _ (slot_ne (by decide)), ff10 _ (slot_ne (by decide))]; exact hn11
    · rw [ff0 _ (slot_ne (by decide)), hff1_4 _ (fun m _ _ => slot_ne (by omega)), hff5_8 _ (fun m _ _ => slot_ne (by omega)), ff9 _ (slot_ne (by decide)), ff10 _ (slot_ne (by decide)), ff11 _ (slot_ne (by decide))]; exact hn12
  refine ⟨hf0_h, ?_,
    geAlloc_of_frame hge13 (fun k hk => hff_all k fun j hj e => hne_ge j hj (e ▸ hk)),
    hsf_end, ?_, R,
    geAt_of_frame hR13 (fun k hk => hff_all k fun j hj e => hne_ge j hj (e ▸ hk)), hRMod⟩
  · unfold ge_double
    dsimp only [roA, tmp] at hbody
    simp only [Option.isNone_none, hro, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12,
      bind_ok_eq, ↓reduceIte]
    rw [hbody]
    simp only [hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8, hz9, hz10, hz11, hz12,
      hf12, hf11, hf10, hf9, hf8, hf7, hf6, hf5, hf4, hf3, hf2, hf1, hf0, bind_ok_eq]; rfl
  · intro k hkg
    by_cases hsl : ∃ j : Nat, j < 13 ∧ k = stackBase + j
    · rcases hsl with ⟨j, hj, rfl⟩; rw [hsf_end j hj, hsf j hj]
    · have hall : ∀ j : Nat, j < 13 → k ≠ stackBase + j := fun j hj e => hsl ⟨j, hj, e⟩
      have hnt : ¬ doubleScratchAllocMem tmp k := fun hm => by
        rcases (htmp_mem _).mp hm with ⟨j, _, hj, e⟩; exact hall j hj e
      rw [hff_all k hall, f13 k hkg hnt, hfa_all k (fun j _ hj => hall j hj), fro k (hall 0 (by decide))]

theorem ge_double_spec (h : SepHeap) (stackBase : AllocId) (ge a : Group_Element)
    (scratch : Option Double_Scratch) (P : ExtPt)
    (hsf : stackFresh h stackBase (if scratch.isNone then 13 else 1))
    (hge : geAlloc h ge) (hP : geAt h a P)
    (hscr : ∀ s, scratch = some s →
      doubleScratchAlloc h s ∧ geDisjointFrom ge (doubleScratchAllocMem s) ∧
      geDisjointFrom a (doubleScratchAllocMem s)) :
    ∃ h', ge_double h stackBase ge a scratch = .ok h' ∧ geAlloc h' ge ∧
      stackFresh h' stackBase (if scratch.isNone then 13 else 1) ∧
      (∀ k, ¬ geAllocMem ge k → (∀ s, scratch = some s → ¬ doubleScratchAllocMem s k) → h' k = h k) ∧
      ∃ R : ExtPt, geAt h' ge R ∧ extModEq R (extDouble P) := by
  cases scratch with
  | some s =>
    simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hsf ⊢
    obtain ⟨hsAlloc, hds_ge, hds_a⟩ := hscr s rfl
    have hne_ge0 := geAlloc_ne_of_none hge (hsf 0 (by decide))
    have hne_a0 := geAt_ne_of_none hP (hsf 0 (by decide))
    have hne_s0 : ¬ doubleScratchAllocMem s (stackBase + 0) := by
      intro hm; rcases List.mem_map.mp hm with ⟨p, hp, hpe⟩
      exact feAlloc_ne_of_none (hsAlloc.2 p hp) (hsf 0 (by decide)) hpe
    obtain ⟨h1, hro, hroAlloc, hroAt, fro⟩ := allocConstU64Arr_5_spec (h := h) (id := stackBase + 0)
      (2251799813685228 : U64) (2251799813685247 : U64) (2251799813685247 : U64)
      (2251799813685247 : U64) (2251799813685247 : U64) (hsf 0 (by decide))
    let roA : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
    have hge1 := geAlloc_of_frame hge fun k hk => fro k fun e => hne_ge0 (e ▸ hk)
    have hP1 := geAt_of_frame hP fun k hk => fro k fun e => hne_a0 (e ▸ hk)
    have hs1 : doubleScratchAlloc h1 s := ⟨hsAlloc.1, fun p hp =>
      feAlloc_of_frame (hsAlloc.2 p hp) (fro p.alloc fun e => hne_s0 (e ▸ List.mem_map_of_mem hp))⟩
    obtain ⟨h2, hbody, hge2, hs2, f2, R, hR2, hRMod⟩ :=
      ge_double_body_spec h1 ge a roA s P hge1 hP1 hs1 hroAt hne_s0 hds_ge hds_a
    have hro2 := feAlloc_of_frame hroAlloc (f2 _ hne_ge0 hne_s0)
    obtain ⟨h3, hfr0, hnone3, f3⟩ := freeBlock_spec (h := h2) (id := stackBase + 0) (let ⟨_, b, hl, _⟩ := hro2; ⟨b, hl⟩)
    refine ⟨h3, ?_,
      geAlloc_of_frame hge2 (fun k hk => f3 k fun e => hne_ge0 (e ▸ hk)),
      fun j hj => by have hj0 : j = 0 := Nat.lt_one_iff.mp hj; rw [hj0]; exact hnone3,
      ?_, R, geAt_of_frame hR2 (fun k hk => f3 k fun e => hne_ge0 (e ▸ hk)), hRMod⟩
    · unfold ge_double
      dsimp only [roA] at hbody
      simp only [Option.isNone_some, hro, bind_ok_eq, Bool.false_eq_true, ↓reduceIte]
      rw [hbody]
      simp only [hfr0, bind_ok_eq]; rfl
    · intro k hkg hks
      by_cases hk0 : k = stackBase + 0
      · rw [hk0, hnone3, hsf 0 (by decide)]
      · rw [f3 k hk0, f2 k hkg (hks s rfl), fro k hk0]
  | none =>
    simp only [Option.isNone_none, ↓reduceIte] at hsf ⊢
    obtain ⟨h', heval, hge', hsf', hfr', R, hR', hRMod⟩ := ge_double_none_spec h stackBase ge a P hsf hge hP
    exact ⟨h', heval, hge', hsf', fun k hkg _ => hfr' k hkg, R, hR', hRMod⟩

theorem ge_equal_spec (h : SepHeap) (stackBase : AllocId) (a b : Group_Element) (P Q : ExtPt)
    (hsf : stackFresh h stackBase 6) (hP : geAt h a P) (hQ : geAt h b Q) :
    ∃ ret h', ge_equal h stackBase a b = .ok (ret, h') ∧
      (∀ k, h' k = h k) ∧
      (ret = (0 : I64) ∨ ret = (1 : I64)) ∧
      (ret = (1 : I64) ↔ extEq P Q) := by
  have hne_a : ∀ j : Nat, j < 6 → ¬ geAllocMem a (stackBase + j) := fun j hj => geAt_ne_of_none hP (hsf j hj)
  have hne_b : ∀ j : Nat, j < 6 → ¬ geAllocMem b (stackBase + j) := fun j hj => geAt_ne_of_none hQ (hsf j hj)
  obtain ⟨h1, h2, h3, h4, ha0, ha1, ha2, ha3, htmpAlloc4, f04⟩ :=
    alloc_ge_stack (stackFresh_shift hsf (k := 0) (m := 4) (by decide) |> fun hs => by simpa only [Nat.add_zero] using hs)
  let ax_bz : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  let bx_az : Ptr := { alloc := stackBase + 1, offset := (0 : I64) }
  let ay_bz : Ptr := { alloc := stackBase + 2, offset := (0 : I64) }
  let by_az : Ptr := { alloc := stackBase + 3, offset := (0 : I64) }
  have ha4 := geAt_of_frame hP fun k hk => f04 k fun j hj e => hne_a j (by omega) (e ▸ hk)
  have hb4 := geAt_of_frame hQ fun k hk => f04 k fun j hj e => hne_b j (by omega) (e ▸ hk)
  rcases ha4 with ⟨⟨ax0, ax1, ax2, ax3, ax4, hax, htax, haxv⟩,
                   ⟨ay0, ay1, ay2, ay3, ay4, hay, htay, hayv⟩,
                   ⟨az0, az1, az2, az3, az4, haz, htaz, hazv⟩, _⟩
  rcases hb4 with ⟨⟨bx0, bx1, bx2, bx3, bx4, hbx, htbx, hbxv⟩,
                   ⟨by0, by1, by2, by3, by4, hby, htby, hbyv⟩,
                   ⟨bz0, bz1, bz2, bz3, bz4, hbz, htbz, hbzv⟩, _⟩
  obtain ⟨h5, s1, h0_5, f5, r10, r11, r12, r13, r14, hr1_5, htr1, hr1V⟩ :=
    field_fe_carry_mul_spec h4 ax_bz a.x b.z ax0 ax1 ax2 ax3 ax4 bz0 bz1 bz2 bz3 bz4
      htmpAlloc4.2.1 hax hbz (tight_to_loose htax) (tight_to_loose htbz)
  obtain ⟨h6, s2, h1_6, f6, r20, r21, r22, r23, r24, hr2_6, htr2, hr2V⟩ :=
    field_fe_carry_mul_spec h5 bx_az b.x a.z bx0 bx1 bx2 bx3 bx4 az0 az1 az2 az3 az4
      (feAlloc_of_frame htmpAlloc4.2.2.1 (f5 _ (slot_ne (by decide))))
      (feAt_of_frame hbx (f5 _ fun e => hne_b 0 (by decide) (by dsimp [ax_bz] at e; rw [← e]; exact Or.inl rfl)))
      (feAt_of_frame haz (f5 _ fun e => hne_a 0 (by decide) (by dsimp [ax_bz] at e; rw [← e]; exact Or.inr (Or.inr (Or.inl rfl)))))
      (tight_to_loose htbx) (tight_to_loose htaz)
  obtain ⟨h7, s3, h2_7, f7, r30, r31, r32, r33, r34, hr3_7, htr3, hr3V⟩ :=
    field_fe_carry_mul_spec h6 ay_bz a.y b.z ay0 ay1 ay2 ay3 ay4 bz0 bz1 bz2 bz3 bz4
      (feAlloc_of_frame htmpAlloc4.2.2.2.1 ((f6 _ (slot_ne (by decide))).trans (f5 _ (slot_ne (by decide)))))
      (feAt_of_frame hay ((f6 _ fun e => hne_a 1 (by decide) (by dsimp [bx_az] at e; rw [← e]; exact Or.inr (Or.inl rfl))).trans (f5 _ fun e => hne_a 0 (by decide) (by dsimp [ax_bz] at e; rw [← e]; exact Or.inr (Or.inl rfl)))))
      (feAt_of_frame hbz ((f6 _ fun e => hne_b 1 (by decide) (by dsimp [bx_az] at e; rw [← e]; exact Or.inr (Or.inr (Or.inl rfl)))).trans (f5 _ fun e => hne_b 0 (by decide) (by dsimp [ax_bz] at e; rw [← e]; exact Or.inr (Or.inr (Or.inl rfl))))))
      (tight_to_loose htay) (tight_to_loose htbz)
  obtain ⟨h8, s4, h3_8, f8, r40, r41, r42, r43, r44, hr4_8, htr4, hr4V⟩ :=
    field_fe_carry_mul_spec h7 by_az b.y a.z by0 by1 by2 by3 by4 az0 az1 az2 az3 az4
      (feAlloc_of_frame htmpAlloc4.2.2.2.2 ((f7 _ (slot_ne (by decide))).trans ((f6 _ (slot_ne (by decide))).trans (f5 _ (slot_ne (by decide))))))
      (feAt_of_frame hby ((f7 _ fun e => hne_b 2 (by decide) (by dsimp [ay_bz] at e; rw [← e]; exact Or.inr (Or.inl rfl))).trans ((f6 _ fun e => hne_b 1 (by decide) (by dsimp [bx_az] at e; rw [← e]; exact Or.inr (Or.inl rfl))).trans (f5 _ fun e => hne_b 0 (by decide) (by dsimp [ax_bz] at e; rw [← e]; exact Or.inr (Or.inl rfl))))))
      (feAt_of_frame haz ((f7 _ fun e => hne_a 2 (by decide) (by dsimp [ay_bz] at e; rw [← e]; exact Or.inr (Or.inr (Or.inl rfl)))).trans ((f6 _ fun e => hne_a 1 (by decide) (by dsimp [bx_az] at e; rw [← e]; exact Or.inr (Or.inr (Or.inl rfl)))).trans (f5 _ fun e => hne_a 0 (by decide) (by dsimp [ax_bz] at e; rw [← e]; exact Or.inr (Or.inr (Or.inl rfl)))))))
      (tight_to_loose htby) (tight_to_loose htaz)
  have hfr_48 : ∀ k, (∀ j : Nat, j < 4 → k ≠ stackBase + j) → h8 k = h4 k := fun k hk => by
    rw [f8 k (hk 3 (by decide)), f7 k (hk 2 (by decide)), f6 k (hk 1 (by decide)), f5 k (hk 0 (by decide))]
  have hsf8 : stackFresh h8 (stackBase + 4) 2 := fun j hj => by
    rw [Nat.add_assoc, hfr_48 _ (fun m hm => slot_ne (by omega)), f04 _ (fun m hm => slot_ne (by omega))]
    exact hsf (4 + j) (by omega)
  have hr1_8 : feTightVal h8 ax_bz (eval51 r10 r11 r12 r13 r14) :=
    ⟨r10, r11, r12, r13, r14, feAt_of_frame hr1_5 ((f8 _ (slot_ne (by decide))).trans ((f7 _ (slot_ne (by decide))).trans (f6 _ (slot_ne (by decide))))), htr1, rfl⟩
  have hr2_8 : feTightVal h8 bx_az (eval51 r20 r21 r22 r23 r24) :=
    ⟨r20, r21, r22, r23, r24, feAt_of_frame hr2_6 ((f8 _ (slot_ne (by decide))).trans (f7 _ (slot_ne (by decide)))), htr2, rfl⟩
  have hr3_8 : feTightVal h8 ay_bz (eval51 r30 r31 r32 r33 r34) :=
    ⟨r30, r31, r32, r33, r34, feAt_of_frame hr3_7 (f8 _ (slot_ne (by decide))), htr3, rfl⟩
  have hr4_8' : feTightVal h8 by_az (eval51 r40 r41 r42 r43 r44) :=
    ⟨r40, r41, r42, r43, r44, hr4_8, htr4, rfl⟩
  obtain ⟨c1, h9, heq1, f9, hc1⟩ := field_fe_equal_spec h8 (stackBase + 4) ax_bz bx_az _ _ hsf8 hr1_8 hr2_8
  obtain ⟨c2, h10, heq2, f10, hc2⟩ := field_fe_equal_spec h9 (stackBase + 4) ay_bz by_az _ _
    (stackFresh_of_frame hsf8 fun _ _ => f9 _) (feTightVal_of_frame hr3_8 (f9 _)) (feTightVal_of_frame hr4_8' (f9 _))
  have htmp10 : geAlloc h10 { x := ax_bz, y := bx_az, z := ay_bz, t := by_az } :=
    ⟨htmpAlloc4.1,
     feAlloc_of_frame h0_5 ((f10 _).trans ((f9 _).trans ((f8 _ (slot_ne (by decide))).trans ((f7 _ (slot_ne (by decide))).trans (f6 _ (slot_ne (by decide))))))),
     feAlloc_of_frame h1_6 ((f10 _).trans ((f9 _).trans ((f8 _ (slot_ne (by decide))).trans (f7 _ (slot_ne (by decide)))))),
     feAlloc_of_frame h2_7 ((f10 _).trans ((f9 _).trans (f8 _ (slot_ne (by decide))))),
     feAlloc_of_frame h3_8 ((f10 _).trans (f9 _))⟩
  -- Note order of zeroBytes in ge_equal: ax_bz (0), ay_bz (2), bx_az (1), by_az (3)
  obtain ⟨h11, hz0, ⟨bz0, hlz0, hsz0⟩, fz0⟩ := zeroBytes_spec (p := ax_bz) (n := 40) rfl htmp10.2.1.2
  obtain ⟨h12, hz2, ⟨bz2, hlz2, hsz2⟩, fz2⟩ := zeroBytes_spec (p := ay_bz) (n := 40) rfl (feAlloc_of_frame htmp10.2.2.2.1 (fz0 _ (slot_ne (by decide)))).2
  obtain ⟨h13, hz1, ⟨bz1, hlz1, hsz1⟩, fz1⟩ := zeroBytes_spec (p := bx_az) (n := 40) rfl (feAlloc_of_frame htmp10.2.2.1 ((fz2 _ (slot_ne (by decide))).trans (fz0 _ (slot_ne (by decide))))).2
  obtain ⟨h14, hz3, ⟨bz3, hlz3, hsz3⟩, fz3⟩ := zeroBytes_spec (p := by_az) (n := 40) rfl (feAlloc_of_frame htmp10.2.2.2.2 ((fz1 _ (slot_ne (by decide))).trans ((fz2 _ (slot_ne (by decide))).trans (fz0 _ (slot_ne (by decide)))))).2
  have htmp14 : geAlloc h14 { x := ax_bz, y := bx_az, z := ay_bz, t := by_az } :=
    ⟨htmpAlloc4.1,
     ⟨rfl, bz0, by rw [fz3 _ (slot_ne (by decide)), fz1 _ (slot_ne (by decide)), fz2 _ (slot_ne (by decide))]; exact hlz0, hsz0⟩,
     ⟨rfl, bz1, by rw [fz3 _ (slot_ne (by decide))]; exact hlz1, hsz1⟩,
     ⟨rfl, bz2, by rw [fz3 _ (slot_ne (by decide)), fz1 _ (slot_ne (by decide))]; exact hlz2, hsz2⟩,
     ⟨rfl, bz3, hlz3, hsz3⟩⟩
  obtain ⟨h15, h16, h17, h18, hf3, hf2, hf1, hf0, hsf18, ffr⟩ := free_ge_stack htmp14
  rw [haxv, hbzv] at hr1V; rw [hbxv, hazv] at hr2V; rw [hayv, hbzv] at hr3V; rw [hbyv, hazv] at hr4V
  rw [hr1V, hr2V] at hc1; rw [hr3V, hr4V] at hc2
  refine ⟨c1 &&& c2, h18, ?_, ?_, ?_, ?_⟩
  · unfold ge_equal field_fe_relax_cast
    dsimp only [ax_bz, bx_az, ay_bz, by_az] at s1 s2 s3 s4 heq1 heq2 hz0 hz2 hz1 hz3
    simp only [pure_bind_eq, ha0, ha1, ha2, ha3, s1, s2, s3, s4, heq1, heq2, hz0, hz2, hz1, hz3, hf3, hf2, hf1, hf0, bind_ok_eq]; rfl
  · intro k
    by_cases hsl : ∃ j : Nat, j < 4 ∧ k = stackBase + j
    · rcases hsl with ⟨j, hj, rfl⟩; rw [hsf18 j hj, hsf j (by omega)]
    · have hall : ∀ j : Nat, j < 4 → k ≠ stackBase + j := fun j hj e => hsl ⟨j, hj, e⟩
      rw [ffr k hall, fz3 k (hall 3 (by decide)), fz1 k (hall 1 (by decide)),
          fz2 k (hall 2 (by decide)), fz0 k (hall 0 (by decide)), f10 k, f9 k,
          hfr_48 k hall, f04 k hall]
  · rw [hc1, hc2]
    by_cases hx : (P.X * Q.Z) % p25519 = (Q.X * P.Z) % p25519 <;>
    by_cases hy : (P.Y * Q.Z) % p25519 = (Q.Y * P.Z) % p25519
    · right; simp only [hx, hy, ↓reduceIte]; decide
    · left; simp only [hx, hy, ↓reduceIte]; decide
    · left; simp only [hx, hy, ↓reduceIte]; decide
    · left; simp only [hx, hy, ↓reduceIte]; decide
  · rw [hc1, hc2]; unfold extEq
    by_cases hx : (P.X * Q.Z) % p25519 = (Q.X * P.Z) % p25519 <;>
    by_cases hy : (P.Y * Q.Z) % p25519 = (Q.Y * P.Z) % p25519
    · simp only [hx, hy, and_self, ↓reduceIte, iff_true]; decide
    · simp only [hx, hy, and_false, ↓reduceIte, iff_false]; decide
    · simp only [hx, hy, false_and, ↓reduceIte, iff_false]; decide
    · simp only [hx, hy, and_self, ↓reduceIte, iff_false]; decide

theorem ge_is_small_order_spec (h : SepHeap) (stackBase : AllocId) (ge : Group_Element) (P : ExtPt)
    (hsf : stackFresh h stackBase 21) (hP : geAt h ge P) :
    ∃ ret h', ge_is_small_order h stackBase ge = .ok (ret, h') ∧
      (∀ k, h' k = h k) ∧
      (ret = true ↔ isSmallOrderPt P) := by
  have hne_ge : ∀ j : Nat, j < 21 → ¬ geAllocMem ge (stackBase + j) := fun j hj => geAt_ne_of_none hP (hsf j hj)
  obtain ⟨h1, hr0, ha0, hat0, f1⟩ := allocConstU64Arr_5_spec (h := h) (id := stackBase + 0)
    0 0 0 0 0 (hsf 0 (by decide))
  obtain ⟨h2, hr1, ha1, hat1, f2⟩ := allocConstU64Arr_5_spec (h := h1) (id := stackBase + 1)
    1 0 0 0 0 (by rw [f1 _ (slot_ne (by decide))]; exact hsf 1 (by decide))
  obtain ⟨h3, hr2, ha2, hat2, f3⟩ := allocConstU64Arr_5_spec (h := h2) (id := stackBase + 2)
    1 0 0 0 0 (by rw [f2 _ (slot_ne (by decide)), f1 _ (slot_ne (by decide))]; exact hsf 2 (by decide))
  obtain ⟨h4, hr3, ha3, hat3, f4⟩ := allocConstU64Arr_5_spec (h := h3) (id := stackBase + 3)
    0 0 0 0 0 (by rw [f3 _ (slot_ne (by decide)), f2 _ (slot_ne (by decide)), f1 _ (slot_ne (by decide))]; exact hsf 3 (by decide))
  have hfr_04 : ∀ k, (∀ j : Nat, j < 4 → k ≠ stackBase + j) → h4 k = h k := fun k hk => by
    rw [f4 k (hk 3 (by decide)), f3 k (hk 2 (by decide)), f2 k (hk 1 (by decide)), f1 k (hk 0 (by decide))]
  let ro : Group_Element :=
    { x := { alloc := stackBase + 0, offset := (0 : I64) },
      y := { alloc := stackBase + 1, offset := (0 : I64) },
      z := { alloc := stackBase + 2, offset := (0 : I64) },
      t := { alloc := stackBase + 3, offset := (0 : I64) } }
  have hroAlloc4 : geAlloc h4 ro :=
    ⟨⟨slot_ne (by decide), slot_ne (by decide), slot_ne (by decide),
      slot_ne (by decide), slot_ne (by decide), slot_ne (by decide)⟩,
     feAlloc_of_frame ha0 ((f4 _ (slot_ne (by decide))).trans ((f3 _ (slot_ne (by decide))).trans (f2 _ (slot_ne (by decide))))),
     feAlloc_of_frame ha1 ((f4 _ (slot_ne (by decide))).trans (f3 _ (slot_ne (by decide)))),
     feAlloc_of_frame ha2 (f4 _ (slot_ne (by decide))), ha3⟩
  have hroAt4 : geAt h4 ro extIdentity :=
    ⟨⟨0, 0, 0, 0, 0, feAt_of_frame hat0 ((f4 _ (slot_ne (by decide))).trans ((f3 _ (slot_ne (by decide))).trans (f2 _ (slot_ne (by decide))))),
      ⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩,
     ⟨1, 0, 0, 0, 0, feAt_of_frame hat1 ((f4 _ (slot_ne (by decide))).trans (f3 _ (slot_ne (by decide)))),
      ⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩,
     ⟨1, 0, 0, 0, 0, feAt_of_frame hat2 (f4 _ (slot_ne (by decide))),
      ⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩,
     ⟨0, 0, 0, 0, 0, hat3, ⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩⟩
  have hsf4 : stackFresh h4 (stackBase + 4) 4 := fun j hj => by
    rw [Nat.add_assoc, hfr_04 _ (fun m hm => slot_ne (by omega))]; exact hsf (4 + j) (by omega)
  obtain ⟨h5, h6, h7, h8, ha4, ha5, ha6, ha7, htmpAlloc8, f48⟩ := alloc_ge_stack hsf4
  have hfr_48' : ∀ k, (∀ j : Nat, 4 ≤ j → j < 8 → k ≠ stackBase + j) → h8 k = h4 k := fun k hk =>
    f48 k fun j hj => by rw [Nat.add_assoc]; exact hk (4 + j) (by omega) (by omega)
  have hfr_08 : ∀ k, (∀ j : Nat, j < 8 → k ≠ stackBase + j) → h8 k = h k := fun k hk =>
    (hfr_48' k fun j _ hj => hk j hj).trans (hfr_04 k fun j hj => hk j (by omega))
  let tmp : Group_Element :=
    { x := { alloc := stackBase + 4, offset := (0 : I64) },
      y := { alloc := stackBase + 5, offset := (0 : I64) },
      z := { alloc := stackBase + 6, offset := (0 : I64) },
      t := { alloc := stackBase + 7, offset := (0 : I64) } }
  have htmpAlloc8' : geAlloc h8 tmp := by
    simpa only [tmp, Nat.add_assoc] using htmpAlloc8
  have hsf8_13 : stackFresh h8 (stackBase + 8) 13 := fun j hj => by
    rw [Nat.add_assoc, hfr_08 _ (fun m hm => slot_ne (by omega))]; exact hsf (8 + j) (by omega)
  have hP8 := geAt_of_frame hP fun k hk => hfr_08 k fun j hj e => hne_ge j (by omega) (e ▸ hk)
  obtain ⟨h9, hd1, htmpAlloc9, hsf9_13, f9, P2, hP2_9, hP2Mod⟩ :=
    ge_double_spec h8 (stackBase + 8) tmp ge none P hsf8_13 htmpAlloc8' hP8 (fun _ hc => nomatch hc)
  obtain ⟨h10, hd2, htmpAlloc10, hsf10_13, f10, P4, hP4_10, hP4Mod⟩ :=
    ge_double_spec h9 (stackBase + 8) tmp tmp none P2 hsf9_13 htmpAlloc9 hP2_9 (fun _ hc => nomatch hc)
  obtain ⟨h11, hd3, htmpAlloc11, hsf11_13, f11, P8, hP8_11, hP8Mod⟩ :=
    ge_double_spec h10 (stackBase + 8) tmp tmp none P4 hsf10_13 htmpAlloc10 hP4_10 (fun _ hc => nomatch hc)
  have hfr_8_11 : ∀ k, ¬ geAllocMem tmp k → h11 k = h8 k := fun k hk => by
    rw [f11 k hk (fun _ hc => nomatch hc), f10 k hk (fun _ hc => nomatch hc), f9 k hk (fun _ hc => nomatch hc)]
  have hro_ntmp : ∀ k, geAllocMem ro k → ¬ geAllocMem tmp k := by
    intro k hk ht
    dsimp only [geAllocMem, ro, tmp] at hk ht
    rcases hk with rfl | rfl | rfl | rfl <;> rcases ht with e | e | e | e <;>
      first | exact slot_ne (by decide) e | (rw [← Nat.add_zero k] at e; exact slot_ne (by decide) e)
  have hroAt11 : geAt h11 ro extIdentity :=
    geAt_of_frame hroAt4 fun k hk => (hfr_8_11 k (hro_ntmp k hk)).trans (hfr_48' k fun j hlo _ => by
      dsimp only [geAllocMem, ro] at hk
      rcases hk with rfl | rfl | rfl | rfl <;>
        first | exact slot_ne (by omega) | (intro e; rw [← Nat.add_zero k] at e; exact slot_ne (by omega) e))
  have hroAlloc11 : geAlloc h11 ro :=
    geAlloc_of_frame hroAlloc4 fun k hk => (hfr_8_11 k (hro_ntmp k hk)).trans (hfr_48' k fun j hlo _ => by
      dsimp only [geAllocMem, ro] at hk
      rcases hk with rfl | rfl | rfl | rfl <;>
        first | exact slot_ne (by omega) | (intro e; rw [← Nat.add_zero k] at e; exact slot_ne (by omega) e))
  simp only [Option.isNone_none, ↓reduceIte] at hsf11_13
  have hsf11_6 : stackFresh h11 (stackBase + 8) 6 := fun j hj => hsf11_13 j (by omega)
  obtain ⟨eqv, h12, heq, f12, heqv01, heqv⟩ := ge_equal_spec h11 (stackBase + 8) tmp ro P8 extIdentity hsf11_6 hP8_11 hroAt11
  have htmpAlloc12 : geAlloc h12 { x := { alloc := (stackBase + 4) + 0, offset := 0 },
                                   y := { alloc := (stackBase + 4) + 1, offset := 0 },
                                   z := { alloc := (stackBase + 4) + 2, offset := 0 },
                                   t := { alloc := (stackBase + 4) + 3, offset := 0 } } := by
    have h' := geAlloc_of_frame htmpAlloc11 (fun k _ => f12 k)
    simpa only [tmp, Nat.add_assoc] using h'
  obtain ⟨h13, h14, h15, h16, hf7, hf6, hf5, hf4, hsf16_4, ffr_47⟩ := free_ge_stack htmpAlloc12
  have hroAlloc16 : geAlloc h16 ro := geAlloc_of_frame hroAlloc11 fun k hk => by
    dsimp only [geAllocMem, ro] at hk
    rw [ffr_47 k fun j hj => by
      rw [Nat.add_assoc]
      rcases hk with rfl | rfl | rfl | rfl <;>
        first | exact slot_ne (by omega) | (intro e; rw [← Nat.add_zero k] at e; exact slot_ne (by omega) e), f12 k]
  obtain ⟨h17, h18, h19, h20, hf3, hf2, hf1, hf0, hsf20_0, ffr_03⟩ := free_ge_stack hroAlloc16
  have hP8_eq : extModEq P8 (extMul8 P) :=
    extModEq_trans hP8Mod (extDouble_congr (extModEq_trans hP4Mod (extDouble_congr hP2Mod)))
  have hiff : extEq P8 extIdentity ↔ isSmallOrderPt P :=
    extEq_congr hP8_eq ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨eqv == (1 : I64), h20, ?_, ?_, ?_⟩
  · unfold ge_is_small_order
    dsimp only [ro, tmp] at hd1 hd2 hd3 heq
    simp only [Nat.add_assoc] at ha4 ha5 ha6 ha7 hf7 hf6 hf5 hf4
    simp only [hr0, hr1, hr2, hr3, ha4, ha5, ha6, ha7, hd1, hd2, hd3, heq,
      hf7, hf6, hf5, hf4, hf3, hf2, hf1, hf0, bind_ok_eq]; rfl
  · intro k
    by_cases h03 : ∃ j : Nat, j < 4 ∧ k = stackBase + j
    · rcases h03 with ⟨j, hj, rfl⟩; rw [hsf20_0 j hj, hsf j (by omega)]
    · by_cases h47 : ∃ j : Nat, j < 4 ∧ k = stackBase + 4 + j
      · rcases h47 with ⟨j, hj, rfl⟩
        rw [ffr_03 _ (fun m hm => by rw [Nat.add_assoc]; exact slot_ne (by omega)), hsf16_4 j hj, Nat.add_assoc, hsf (4 + j) (by omega)]
      · have hall03 : ∀ j : Nat, j < 4 → k ≠ stackBase + j := fun j hj e => h03 ⟨j, hj, e⟩
        have hall47 : ∀ j : Nat, j < 4 → k ≠ stackBase + 4 + j := fun j hj e => h47 ⟨j, hj, e⟩
        have hnt : ¬ geAllocMem tmp k := by
          rintro (e | e | e | e)
          · exact hall47 0 (by decide) e
          · exact hall47 1 (by decide) (by simpa [Nat.add_assoc] using e)
          · exact hall47 2 (by decide) (by simpa [Nat.add_assoc] using e)
          · exact hall47 3 (by decide) (by simpa [Nat.add_assoc] using e)
        have hall8 : ∀ j : Nat, j < 8 → k ≠ stackBase + j := fun j hj e => by
          by_cases h4' : j < 4
          · exact hall03 j h4' e
          · exact hall47 (j - 4) (by omega) (by rw [Nat.add_assoc, show 4 + (j - 4) = j by omega]; exact e)
        rw [ffr_03 k hall03, ffr_47 k hall47, f12 k, hfr_8_11 k hnt, hfr_08 k hall8]
  · rw [← hiff, ← heqv]
    exact beq_iff_eq

/-! ## Strengthened `field_fe_carry_sqrt_ratio_m1_spec` -/

private def sqrtM1Val : Nat :=
  eval51 (1718705420411056 : U64) (234908883556509 : U64) (2233514472574048 : U64)
    (2117202627021982 : U64) (765476049583133 : U64)

private theorem sqrtM1_sq_add_one : (sqrtM1Val * sqrtM1Val + 1) % p25519 = 0 := by decide

private theorem sqrtM1_one_add_inv2 :
    ((1 + sqrtM1Val) * (p25519 + 1 - sqrtM1Val)) % p25519 = 2 := by decide

private theorem chain_pow_step {a W e k : Nat}
    (ha : a % p25519 = (W ^ e) % p25519)
    {b : Nat} (hb : b % p25519 = (a ^ (2 ^ k)) % p25519) :
    b % p25519 = (W ^ (e * 2 ^ k)) % p25519 := by
  rw [hb, Nat.pow_mod, ha, ← Nat.pow_mod, ← Nat.pow_mul]

private theorem chain_mul_step {a b W e1 e2 c : Nat}
    (ha : a % p25519 = (W ^ e1) % p25519)
    (hb : b % p25519 = (W ^ e2) % p25519)
    (hc : c % p25519 = (a * b) % p25519) :
    c % p25519 = (W ^ (e1 + e2)) % p25519 := by
  rw [hc, mod_mul_congr ha hb, ← Nat.pow_add]

private theorem pow2_sub1_step (a b : Nat) :
    (2 ^ a - 1) * 2 ^ b + (2 ^ b - 1) = 2 ^ (a + b) - 1 := by
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hb : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add]
  have hle : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left b a)
  omega

private theorem pow250_to_252_sub3 :
    (2 ^ 250 - 1) * 2 ^ 2 + 1 = 2 ^ 252 - 3 := by
  have h1 : 2 ^ 250 * 4 = 2 ^ 252 := by rw [show (252 : Nat) = 250 + 2 by decide, Nat.pow_add]
  have h2 : 4 ≤ 2 ^ 252 := by
    have : 2 ^ 2 ≤ 2 ^ 252 := Nat.pow_le_pow_right (by decide) (by decide)
    exact this
  omega

private theorem mod_neg_iff {a b : Nat} (hsum : (a + b) % p25519 = 0) (c : Nat) :
    a % p25519 = c % p25519 ↔ (c + b) % p25519 = 0 := by
  constructor
  · intro heq
    rw [Nat.add_mod, ← heq, ← Nat.add_mod]; exact hsum
  · intro hcb
    apply nat_mod_eq_of_int_mod_eq
    apply int_mod_eq_of_sub_zero
    have h1 : ((a : Int) + (b : Int)) % (p25519 : Int) = 0 := by
      rw [← Int.natCast_add, ← Int.natCast_emod, hsum]; rfl
    have h2 : ((c : Int) + (b : Int)) % (p25519 : Int) = 0 := by
      rw [← Int.natCast_add, ← Int.natCast_emod, hcb]; rfl
    have hsub : (a : Int) - (c : Int) = ((a : Int) + (b : Int)) - ((c : Int) + (b : Int)) := by omega
    rw [hsub, Int.sub_emod, h1, h2]; rfl

private theorem sqrt_ratio_chain_spec (h : SepHeap) (w tmp1 tmp2 tmp3 arg1 : Ptr)
    (w0 w1 w2 w3 w4 u0 u1 u2 u3 u4 : U64)
    (hw1 : w.alloc ≠ tmp1.alloc) (hw2 : w.alloc ≠ tmp2.alloc) (hw3 : w.alloc ≠ tmp3.alloc)
    (h12 : tmp1.alloc ≠ tmp2.alloc) (h13 : tmp1.alloc ≠ tmp3.alloc) (h23 : tmp2.alloc ≠ tmp3.alloc)
    (ha1 : arg1.alloc ≠ tmp1.alloc) (ha2 : arg1.alloc ≠ tmp2.alloc) (ha3 : arg1.alloc ≠ tmp3.alloc)
    (hwAlloc : feAlloc h w) (ht1Alloc : feAlloc h tmp1) (ht2Alloc : feAlloc h tmp2) (ht3Alloc : feAlloc h tmp3)
    (hwAt : feAt h w w0 w1 w2 w3 w4) (hwTB : TightBound w0 w1 w2 w3 w4)
    (huAt : feAt h arg1 u0 u1 u2 u3 u4) (huLB : LooseBound u0 u1 u2 u3 u4) :
    ∃ h',
      (∀ (α : Type) (k : SepHeap → Result α),
        (do
          let __hupd_680 ← field_fe_carry_pow2k h tmp1 (← field_fe_relax_cast h w) (1 : U64)
          let __hupd_681 ← field_fe_carry_pow2k __hupd_680 tmp2 (← field_fe_relax_cast __hupd_680 tmp1) (2 : U64)
          let __hupd_682 ← field_fe_carry_mul __hupd_681 tmp2 (← field_fe_relax_cast __hupd_681 w) (← field_fe_relax_cast __hupd_681 tmp2)
          let __hupd_683 ← field_fe_carry_mul __hupd_682 tmp1 (← field_fe_relax_cast __hupd_682 tmp1) (← field_fe_relax_cast __hupd_682 tmp2)
          let __hupd_684 ← field_fe_carry_pow2k __hupd_683 tmp1 (← field_fe_relax_cast __hupd_683 tmp1) (1 : U64)
          let __hupd_685 ← field_fe_carry_mul __hupd_684 tmp1 (← field_fe_relax_cast __hupd_684 tmp2) (← field_fe_relax_cast __hupd_684 tmp1)
          let __hupd_686 ← field_fe_carry_pow2k __hupd_685 tmp2 (← field_fe_relax_cast __hupd_685 tmp1) (5 : U64)
          let __hupd_687 ← field_fe_carry_mul __hupd_686 tmp1 (← field_fe_relax_cast __hupd_686 tmp2) (← field_fe_relax_cast __hupd_686 tmp1)
          let __hupd_688 ← field_fe_carry_pow2k __hupd_687 tmp2 (← field_fe_relax_cast __hupd_687 tmp1) (10 : U64)
          let __hupd_689 ← field_fe_carry_mul __hupd_688 tmp2 (← field_fe_relax_cast __hupd_688 tmp2) (← field_fe_relax_cast __hupd_688 tmp1)
          let __hupd_690 ← field_fe_carry_pow2k __hupd_689 tmp3 (← field_fe_relax_cast __hupd_689 tmp2) (20 : U64)
          let __hupd_691 ← field_fe_carry_mul __hupd_690 tmp2 (← field_fe_relax_cast __hupd_690 tmp3) (← field_fe_relax_cast __hupd_690 tmp2)
          let __hupd_692 ← field_fe_carry_pow2k __hupd_691 tmp2 (← field_fe_relax_cast __hupd_691 tmp2) (10 : U64)
          let __hupd_693 ← field_fe_carry_mul __hupd_692 tmp1 (← field_fe_relax_cast __hupd_692 tmp2) (← field_fe_relax_cast __hupd_692 tmp1)
          let __hupd_694 ← field_fe_carry_pow2k __hupd_693 tmp2 (← field_fe_relax_cast __hupd_693 tmp1) (50 : U64)
          let __hupd_695 ← field_fe_carry_mul __hupd_694 tmp2 (← field_fe_relax_cast __hupd_694 tmp2) (← field_fe_relax_cast __hupd_694 tmp1)
          let __hupd_696 ← field_fe_carry_pow2k __hupd_695 tmp3 (← field_fe_relax_cast __hupd_695 tmp2) (100 : U64)
          let __hupd_697 ← field_fe_carry_mul __hupd_696 tmp2 (← field_fe_relax_cast __hupd_696 tmp3) (← field_fe_relax_cast __hupd_696 tmp2)
          let __hupd_698 ← field_fe_carry_pow2k __hupd_697 tmp2 (← field_fe_relax_cast __hupd_697 tmp2) (50 : U64)
          let __hupd_699 ← field_fe_carry_mul __hupd_698 tmp1 (← field_fe_relax_cast __hupd_698 tmp2) (← field_fe_relax_cast __hupd_698 tmp1)
          let __hupd_700 ← field_fe_carry_pow2k __hupd_699 tmp1 (← field_fe_relax_cast __hupd_699 tmp1) (2 : U64)
          let __hupd_701 ← field_fe_carry_mul __hupd_700 tmp1 (← field_fe_relax_cast __hupd_700 tmp1) (← field_fe_relax_cast __hupd_700 w)
          let __hupd_702 ← field_fe_carry_mul __hupd_701 tmp1 (← field_fe_relax_cast __hupd_701 tmp1) arg1
          k __hupd_702) = k h') ∧
      feAlloc h' w ∧ feAlloc h' tmp1 ∧ feAlloc h' tmp2 ∧ feAlloc h' tmp3 ∧
      (∀ id, id ≠ tmp1.alloc → id ≠ tmp2.alloc → id ≠ tmp3.alloc → h' id = h id) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' tmp1 r0 r1 r2 r3 r4 ∧ TightBound r0 r1 r2 r3 r4 ∧
        eval51 r0 r1 r2 r3 r4 % p25519 =
          (eval51 u0 u1 u2 u3 u4 * (eval51 w0 w1 w2 w3 w4 ^ (2 ^ 252 - 3))) % p25519 := by
  let W := eval51 w0 w1 w2 w3 w4
  have hW1 : W % p25519 = (W ^ 1) % p25519 := by rw [Nat.pow_one]
  obtain ⟨h1, s1, ht1_1, f1, a1_0, a1_1, a1_2, a1_3, a1_4, ha1_1, htb1_1, hv1⟩ :=
    field_fe_carry_pow2k_spec h tmp1 w (1 : U64) w0 w1 w2 w3 w4 ht1Alloc hwAt (tight_to_loose hwTB) (by decide)
  have he1 : eval51 a1_0 a1_1 a1_2 a1_3 a1_4 % p25519 = (W ^ 2) % p25519 := hv1
  obtain ⟨h2, s2, ht2_2, f2, b1_0, b1_1, b1_2, b1_3, b1_4, hb1_2, htb2_2, hv2⟩ :=
    field_fe_carry_pow2k_spec h1 tmp2 tmp1 (2 : U64) a1_0 a1_1 a1_2 a1_3 a1_4 (feAlloc_of_frame ht2Alloc (f1 _ h12.symm)) ha1_1 (tight_to_loose htb1_1) (by decide)
  have he2 : eval51 b1_0 b1_1 b1_2 b1_3 b1_4 % p25519 = (W ^ 8) % p25519 := chain_pow_step he1 hv2
  obtain ⟨h3, s3, ht2_3, f3, b2_0, b2_1, b2_2, b2_3, b2_4, hb2_3, htb2_3, hv3⟩ :=
    field_fe_carry_mul_spec h2 tmp2 w tmp2 w0 w1 w2 w3 w4 b1_0 b1_1 b1_2 b1_3 b1_4 ht2_2
      (feAt_of_frame (feAt_of_frame hwAt (f1 _ hw1)) (f2 _ hw2)) hb1_2 (tight_to_loose hwTB) (tight_to_loose htb2_2)
  have he3 : eval51 b2_0 b2_1 b2_2 b2_3 b2_4 % p25519 = (W ^ 9) % p25519 := chain_mul_step hW1 he2 hv3
  obtain ⟨h4, s4, ht1_4, f4, a2_0, a2_1, a2_2, a2_3, a2_4, ha2_4, htb1_4, hv4⟩ :=
    field_fe_carry_mul_spec h3 tmp1 tmp1 tmp2 a1_0 a1_1 a1_2 a1_3 a1_4 b2_0 b2_1 b2_2 b2_3 b2_4
      (feAlloc_of_frame (feAlloc_of_frame ht1_1 (f2 _ h12)) (f3 _ h12))
      (feAt_of_frame (feAt_of_frame ha1_1 (f2 _ h12)) (f3 _ h12)) hb2_3 (tight_to_loose htb1_1) (tight_to_loose htb2_3)
  have he4 : eval51 a2_0 a2_1 a2_2 a2_3 a2_4 % p25519 = (W ^ 11) % p25519 := chain_mul_step he1 he3 hv4
  obtain ⟨h5, s5, ht1_5, f5, a3_0, a3_1, a3_2, a3_3, a3_4, ha3_5, htb1_5, hv5⟩ :=
    field_fe_carry_pow2k_spec h4 tmp1 tmp1 (1 : U64) a2_0 a2_1 a2_2 a2_3 a2_4 ht1_4 ha2_4 (tight_to_loose htb1_4) (by decide)
  have he5 : eval51 a3_0 a3_1 a3_2 a3_3 a3_4 % p25519 = (W ^ 22) % p25519 := chain_pow_step he4 hv5
  obtain ⟨h6, s6, ht1_6, f6, a4_0, a4_1, a4_2, a4_3, a4_4, ha4_6, htb1_6, hv6⟩ :=
    field_fe_carry_mul_spec h5 tmp1 tmp2 tmp1 b2_0 b2_1 b2_2 b2_3 b2_4 a3_0 a3_1 a3_2 a3_3 a3_4 ht1_5
      (feAt_of_frame (feAt_of_frame hb2_3 (f4 _ h12.symm)) (f5 _ h12.symm)) ha3_5 (tight_to_loose htb2_3) (tight_to_loose htb1_5)
  have he6 : eval51 a4_0 a4_1 a4_2 a4_3 a4_4 % p25519 = (W ^ (2 ^ 5 - 1)) % p25519 := chain_mul_step he3 he5 hv6
  obtain ⟨h7, s7, ht2_7, f7, b3_0, b3_1, b3_2, b3_3, b3_4, hb3_7, htb2_7, hv7⟩ :=
    field_fe_carry_pow2k_spec h6 tmp2 tmp1 (5 : U64) a4_0 a4_1 a4_2 a4_3 a4_4
      (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht2_3 (f4 _ h12.symm)) (f5 _ h12.symm)) (f6 _ h12.symm))
      ha4_6 (tight_to_loose htb1_6) (by decide)
  have he7 : eval51 b3_0 b3_1 b3_2 b3_3 b3_4 % p25519 = (W ^ ((2 ^ 5 - 1) * 2 ^ 5)) % p25519 := chain_pow_step he6 hv7
  obtain ⟨h8, s8, ht1_8, f8, a5_0, a5_1, a5_2, a5_3, a5_4, ha5_8, htb1_8, hv8⟩ :=
    field_fe_carry_mul_spec h7 tmp1 tmp2 tmp1 b3_0 b3_1 b3_2 b3_3 b3_4 a4_0 a4_1 a4_2 a4_3 a4_4
      (feAlloc_of_frame ht1_6 (f7 _ h12)) hb3_7 (feAt_of_frame ha4_6 (f7 _ h12)) (tight_to_loose htb2_7) (tight_to_loose htb1_6)
  have he8 : eval51 a5_0 a5_1 a5_2 a5_3 a5_4 % p25519 = (W ^ (2 ^ 10 - 1)) % p25519 := by
    rw [chain_mul_step he7 he6 hv8, pow2_sub1_step 5 5]
  obtain ⟨h9, s9, ht2_9, f9, b4_0, b4_1, b4_2, b4_3, b4_4, hb4_9, htb2_9, hv9⟩ :=
    field_fe_carry_pow2k_spec h8 tmp2 tmp1 (10 : U64) a5_0 a5_1 a5_2 a5_3 a5_4
      (feAlloc_of_frame ht2_7 (f8 _ h12.symm)) ha5_8 (tight_to_loose htb1_8) (by decide)
  have he9 : eval51 b4_0 b4_1 b4_2 b4_3 b4_4 % p25519 = (W ^ ((2 ^ 10 - 1) * 2 ^ 10)) % p25519 := chain_pow_step he8 hv9
  obtain ⟨h10, s10, ht2_10, f10, b5_0, b5_1, b5_2, b5_3, b5_4, hb5_10, htb2_10, hv10⟩ :=
    field_fe_carry_mul_spec h9 tmp2 tmp2 tmp1 b4_0 b4_1 b4_2 b4_3 b4_4 a5_0 a5_1 a5_2 a5_3 a5_4
      ht2_9 hb4_9 (feAt_of_frame ha5_8 (f9 _ h12)) (tight_to_loose htb2_9) (tight_to_loose htb1_8)
  have he10 : eval51 b5_0 b5_1 b5_2 b5_3 b5_4 % p25519 = (W ^ (2 ^ 20 - 1)) % p25519 := by
    rw [chain_mul_step he9 he8 hv10, pow2_sub1_step 10 10]
  have hfr_1_10 : ∀ k, k ≠ tmp1.alloc → k ≠ tmp2.alloc → h10 k = h k := fun k hk1 hk2 => by
    rw [f10 k hk2, f9 k hk2, f8 k hk1, f7 k hk2, f6 k hk1, f5 k hk1, f4 k hk1, f3 k hk2, f2 k hk2, f1 k hk1]
  obtain ⟨h11, s11, ht3_11, f11, c1_0, c1_1, c1_2, c1_3, c1_4, hc1_11, htb3_11, hv11⟩ :=
    field_fe_carry_pow2k_spec h10 tmp3 tmp2 (20 : U64) b5_0 b5_1 b5_2 b5_3 b5_4
      (feAlloc_of_frame ht3Alloc (hfr_1_10 _ h13.symm h23.symm)) hb5_10 (tight_to_loose htb2_10) (by decide)
  have he11 : eval51 c1_0 c1_1 c1_2 c1_3 c1_4 % p25519 = (W ^ ((2 ^ 20 - 1) * 2 ^ 20)) % p25519 := chain_pow_step he10 hv11
  obtain ⟨h12', s12, ht2_12, f12, b6_0, b6_1, b6_2, b6_3, b6_4, hb6_12, htb2_12, hv12⟩ :=
    field_fe_carry_mul_spec h11 tmp2 tmp3 tmp2 c1_0 c1_1 c1_2 c1_3 c1_4 b5_0 b5_1 b5_2 b5_3 b5_4
      (feAlloc_of_frame ht2_10 (f11 _ h23)) hc1_11 (feAt_of_frame hb5_10 (f11 _ h23)) (tight_to_loose htb3_11) (tight_to_loose htb2_10)
  have he12 : eval51 b6_0 b6_1 b6_2 b6_3 b6_4 % p25519 = (W ^ (2 ^ 40 - 1)) % p25519 := by
    rw [chain_mul_step he11 he10 hv12, pow2_sub1_step 20 20]
  obtain ⟨h13', s13, ht2_13, f13, b7_0, b7_1, b7_2, b7_3, b7_4, hb7_13, htb2_13, hv13⟩ :=
    field_fe_carry_pow2k_spec h12' tmp2 tmp2 (10 : U64) b6_0 b6_1 b6_2 b6_3 b6_4 ht2_12 hb6_12 (tight_to_loose htb2_12) (by decide)
  have he13 : eval51 b7_0 b7_1 b7_2 b7_3 b7_4 % p25519 = (W ^ ((2 ^ 40 - 1) * 2 ^ 10)) % p25519 := chain_pow_step he12 hv13
  obtain ⟨h14, s14, ht1_14, f14, a6_0, a6_1, a6_2, a6_3, a6_4, ha6_14, htb1_14, hv14⟩ :=
    field_fe_carry_mul_spec h13' tmp1 tmp2 tmp1 b7_0 b7_1 b7_2 b7_3 b7_4 a5_0 a5_1 a5_2 a5_3 a5_4
      (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht1_8 (f9 _ h12)) (f10 _ h12)) (f11 _ h13)) (f12 _ h12)) (f13 _ h12))
      hb7_13 (feAt_of_frame (feAt_of_frame (feAt_of_frame (feAt_of_frame (feAt_of_frame ha5_8 (f9 _ h12)) (f10 _ h12)) (f11 _ h13)) (f12 _ h12)) (f13 _ h12))
      (tight_to_loose htb2_13) (tight_to_loose htb1_8)
  have he14 : eval51 a6_0 a6_1 a6_2 a6_3 a6_4 % p25519 = (W ^ (2 ^ 50 - 1)) % p25519 := by
    rw [chain_mul_step he13 he8 hv14, pow2_sub1_step 40 10]
  obtain ⟨h15, s15, ht2_15, f15, b8_0, b8_1, b8_2, b8_3, b8_4, hb8_15, htb2_15, hv15⟩ :=
    field_fe_carry_pow2k_spec h14 tmp2 tmp1 (50 : U64) a6_0 a6_1 a6_2 a6_3 a6_4
      (feAlloc_of_frame ht2_13 (f14 _ h12.symm)) ha6_14 (tight_to_loose htb1_14) (by decide)
  have he15 : eval51 b8_0 b8_1 b8_2 b8_3 b8_4 % p25519 = (W ^ ((2 ^ 50 - 1) * 2 ^ 50)) % p25519 := chain_pow_step he14 hv15
  obtain ⟨h16, s16, ht2_16, f16, b9_0, b9_1, b9_2, b9_3, b9_4, hb9_16, htb2_16, hv16⟩ :=
    field_fe_carry_mul_spec h15 tmp2 tmp2 tmp1 b8_0 b8_1 b8_2 b8_3 b8_4 a6_0 a6_1 a6_2 a6_3 a6_4
      ht2_15 hb8_15 (feAt_of_frame ha6_14 (f15 _ h12)) (tight_to_loose htb2_15) (tight_to_loose htb1_14)
  have he16 : eval51 b9_0 b9_1 b9_2 b9_3 b9_4 % p25519 = (W ^ (2 ^ 100 - 1)) % p25519 := by
    rw [chain_mul_step he15 he14 hv16, pow2_sub1_step 50 50]
  obtain ⟨h17, s17, ht3_17, f17, c2_0, c2_1, c2_2, c2_3, c2_4, hc2_17, htb3_17, hv17⟩ :=
    field_fe_carry_pow2k_spec h16 tmp3 tmp2 (100 : U64) b9_0 b9_1 b9_2 b9_3 b9_4
      (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht3_11 (f12 _ h23.symm)) (f13 _ h23.symm)) (f14 _ h13.symm)) (f15 _ h23.symm)) (f16 _ h23.symm))
      hb9_16 (tight_to_loose htb2_16) (by decide)
  have he17 : eval51 c2_0 c2_1 c2_2 c2_3 c2_4 % p25519 = (W ^ ((2 ^ 100 - 1) * 2 ^ 100)) % p25519 := chain_pow_step he16 hv17
  obtain ⟨h18, s18, ht2_18, f18, b10_0, b10_1, b10_2, b10_3, b10_4, hb10_18, htb2_18, hv18⟩ :=
    field_fe_carry_mul_spec h17 tmp2 tmp3 tmp2 c2_0 c2_1 c2_2 c2_3 c2_4 b9_0 b9_1 b9_2 b9_3 b9_4
      (feAlloc_of_frame ht2_16 (f17 _ h23)) hc2_17 (feAt_of_frame hb9_16 (f17 _ h23)) (tight_to_loose htb3_17) (tight_to_loose htb2_16)
  have he18 : eval51 b10_0 b10_1 b10_2 b10_3 b10_4 % p25519 = (W ^ (2 ^ 200 - 1)) % p25519 := by
    rw [chain_mul_step he17 he16 hv18, pow2_sub1_step 100 100]
  obtain ⟨h19, s19, ht2_19, f19, b11_0, b11_1, b11_2, b11_3, b11_4, hb11_19, htb2_19, hv19⟩ :=
    field_fe_carry_pow2k_spec h18 tmp2 tmp2 (50 : U64) b10_0 b10_1 b10_2 b10_3 b10_4 ht2_18 hb10_18 (tight_to_loose htb2_18) (by decide)
  have he19 : eval51 b11_0 b11_1 b11_2 b11_3 b11_4 % p25519 = (W ^ ((2 ^ 200 - 1) * 2 ^ 50)) % p25519 := chain_pow_step he18 hv19
  obtain ⟨h20, s20, ht1_20, f20, a7_0, a7_1, a7_2, a7_3, a7_4, ha7_20, htb1_20, hv20⟩ :=
    field_fe_carry_mul_spec h19 tmp1 tmp2 tmp1 b11_0 b11_1 b11_2 b11_3 b11_4 a6_0 a6_1 a6_2 a6_3 a6_4
      (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht1_14 (f15 _ h12)) (f16 _ h12)) (f17 _ h13)) (f18 _ h12)) (f19 _ h12))
      hb11_19 (feAt_of_frame (feAt_of_frame (feAt_of_frame (feAt_of_frame (feAt_of_frame ha6_14 (f15 _ h12)) (f16 _ h12)) (f17 _ h13)) (f18 _ h12)) (f19 _ h12))
      (tight_to_loose htb2_19) (tight_to_loose htb1_14)
  have he20 : eval51 a7_0 a7_1 a7_2 a7_3 a7_4 % p25519 = (W ^ (2 ^ 250 - 1)) % p25519 := by
    rw [chain_mul_step he19 he14 hv20, pow2_sub1_step 200 50]
  obtain ⟨h21, s21, ht1_21, f21, a8_0, a8_1, a8_2, a8_3, a8_4, ha8_21, htb1_21, hv21⟩ :=
    field_fe_carry_pow2k_spec h20 tmp1 tmp1 (2 : U64) a7_0 a7_1 a7_2 a7_3 a7_4 ht1_20 ha7_20 (tight_to_loose htb1_20) (by decide)
  have he21 : eval51 a8_0 a8_1 a8_2 a8_3 a8_4 % p25519 = (W ^ ((2 ^ 250 - 1) * 2 ^ 2)) % p25519 := chain_pow_step he20 hv21
  have hfr_1_21 : ∀ k, k ≠ tmp1.alloc → k ≠ tmp2.alloc → k ≠ tmp3.alloc → h21 k = h k := fun k hk1 hk2 hk3 => by
    rw [f21 k hk1, f20 k hk1, f19 k hk2, f18 k hk2, f17 k hk3, f16 k hk2, f15 k hk2,
      f14 k hk1, f13 k hk2, f12 k hk2, f11 k hk3, hfr_1_10 k hk1 hk2]
  obtain ⟨h22, s22, ht1_22, f22, a9_0, a9_1, a9_2, a9_3, a9_4, ha9_22, htb1_22, hv22⟩ :=
    field_fe_carry_mul_spec h21 tmp1 tmp1 w a8_0 a8_1 a8_2 a8_3 a8_4 w0 w1 w2 w3 w4 ht1_21 ha8_21
      (feAt_of_frame hwAt (hfr_1_21 _ hw1 hw2 hw3)) (tight_to_loose htb1_21) (tight_to_loose hwTB)
  have he22 : eval51 a9_0 a9_1 a9_2 a9_3 a9_4 % p25519 = (W ^ (2 ^ 252 - 3)) % p25519 := by
    rw [chain_mul_step he21 hW1 hv22, pow250_to_252_sub3]
  obtain ⟨h23', s23, ht1_23, f23, r0, r1, r2, r3, r4, hr_23, htb_23, hv23⟩ :=
    field_fe_carry_mul_spec h22 tmp1 tmp1 arg1 a9_0 a9_1 a9_2 a9_3 a9_4 u0 u1 u2 u3 u4 ht1_22 ha9_22
      (feAt_of_frame huAt ((f22 _ ha1).trans (hfr_1_21 _ ha1 ha2 ha3))) (tight_to_loose htb1_22) huLB
  have hfr_all : ∀ k, k ≠ tmp1.alloc → k ≠ tmp2.alloc → k ≠ tmp3.alloc → h23' k = h k := fun k hk1 hk2 hk3 => by
    rw [f23 k hk1, f22 k hk1, hfr_1_21 k hk1 hk2 hk3]
  refine ⟨h23', ?_, feAlloc_of_frame hwAlloc (hfr_all _ hw1 hw2 hw3), ht1_23,
    feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht2_19 (f20 _ h12.symm)) (f21 _ h12.symm)) (f22 _ h12.symm)) (f23 _ h12.symm),
    feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht3_17 (f18 _ h23.symm)) (f19 _ h23.symm)) (f20 _ h13.symm)) (f21 _ h13.symm)) (f22 _ h13.symm)) (f23 _ h13.symm),
    hfr_all, r0, r1, r2, r3, r4, hr_23, htb_23, ?_⟩
  · intro α k
    unfold field_fe_relax_cast
    simp only [pure_bind_eq, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
      s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, bind_ok_eq]
  · rw [hv23, Nat.mul_comm, mod_mul_congr rfl he22]

private theorem sqrt_ratio_m1_alg (U V rInit chk oSq : Nat) (flag : Bool)
    (hchk : chk = (rInit * rInit * V) % p25519)
    (hri0 : U % p25519 = 0 → rInit = 0)
    (hsq_o : oSq % p25519 = if flag then (rInit * rInit) % p25519
      else ((rInit * rInit) * (sqrtM1Val * sqrtM1Val)) % p25519)
    (hflag_iff : flag = false ↔ ((chk + U) % p25519 = 0 ∨ (chk + U * sqrtM1Val) % p25519 = 0))
    (hret : chk = U % p25519 ∨ (chk + U) % p25519 = 0) :
    (oSq * V) % p25519 = U % p25519 := by
  have hsm_neg : (sqrtM1Val * sqrtM1Val : Int) % (p25519 : Int) = (-1 : Int) % (p25519 : Int) := by
    apply int_mod_eq_of_sub_zero
    have : ((sqrtM1Val * sqrtM1Val : Nat) : Int) - (-1 : Int) = ((sqrtM1Val * sqrtM1Val + 1 : Nat) : Int) := by omega
    rw [← Int.natCast_mul, this, ← Int.natCast_emod, sqrtM1_sq_add_one]; rfl
  have h_u0_case : U % p25519 = 0 → (oSq * V) % p25519 = U % p25519 := by
    intro hu0
    rw [Nat.mul_mod, hsq_o, hri0 hu0]; split <;> simp [hu0]
  rcases hret with hchk_eq_U | hchk_neg_U
  · by_cases hfl_case : (chk + U) % p25519 = 0 ∨ (chk + U * sqrtM1Val) % p25519 = 0
    · apply h_u0_case
      rw [← Nat.zero_mod p25519]
      apply nat_mod_eq_of_int_mod_eq
      rw [Int.natCast_zero, Int.zero_emod]
      apply int_mod_zero_of_mul_two
      rcases hfl_case with h1' | h2'
      · have hsum : (2 * (U : Int)) % (p25519 : Int) = ((chk + U : Nat) : Int) % (p25519 : Int) := by
          rw [Int.natCast_add, Int.add_emod, hchk_eq_U, Int.natCast_emod, Int.emod_emod, ← Int.add_emod]
          exact congrArg (· % (p25519 : Int)) (Int.two_mul (U : Int))
        rw [hsum, ← Int.natCast_emod, h1']; rfl
      · have hsum : ((U : Int) * (1 + (sqrtM1Val : Int))) % (p25519 : Int) = 0 := by
          have he : ((U : Int) * (1 + (sqrtM1Val : Int))) % (p25519 : Int) =
              ((chk + U * sqrtM1Val : Nat) : Int) % (p25519 : Int) := by
            rw [Int.natCast_add, Int.natCast_mul, Int.add_emod, hchk_eq_U, Int.natCast_emod, Int.emod_emod, ← Int.add_emod]
            exact congrArg (· % (p25519 : Int)) (by rw [Int.mul_add, Int.mul_one])
          rw [he, ← Int.natCast_emod, h2']; rfl
        have hmul : (((1 + sqrtM1Val) * (p25519 + 1 - sqrtM1Val) : Nat) : Int) % (p25519 : Int) = (2 : Int) % (p25519 : Int) := by
          rw [← Int.natCast_emod, sqrtM1_one_add_inv2]; rfl
        have h1 : (2 * (U : Int)) % (p25519 : Int) =
            ((U : Int) * (1 + (sqrtM1Val : Int)) * ((p25519 + 1 - sqrtM1Val : Nat) : Int)) % (p25519 : Int) := by
          have hcast : (1 + (sqrtM1Val : Int)) * ((p25519 + 1 - sqrtM1Val : Nat) : Int) =
              (((1 + sqrtM1Val) * (p25519 + 1 - sqrtM1Val) : Nat) : Int) := by push_cast; rfl
          rw [Int.mul_assoc, hcast, Int.mul_comm (U : Int)]
          exact (imod_mul hmul rfl).symm
        rw [h1, Int.mul_emod, hsum, Int.zero_mul, Int.zero_emod]
    · have hbf : flag = true := by
        cases hf : flag
        · exact False.elim (hfl_case (hflag_iff.mp hf))
        · rfl
      rw [Nat.mul_mod, hsq_o, hbf]; simp only [↓reduceIte, ← Nat.mul_mod]
      rw [← hchk]; exact hchk_eq_U
  · have hbf : flag = false := hflag_iff.mpr (Or.inl hchk_neg_U)
    rw [Nat.mul_mod, hsq_o, hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
    apply nat_mod_eq_of_int_mod_eq
    change ((rInit * rInit * (sqrtM1Val * sqrtM1Val) % p25519 * (V % p25519) : Nat) : Int) % (p25519 : Int) =
      (U : Int) % (p25519 : Int)
    have h1 : ((rInit * rInit * (sqrtM1Val * sqrtM1Val) % p25519 * (V % p25519) : Nat) : Int) % (p25519 : Int) =
        (((rInit * rInit * V) : Nat) : Int) * ((sqrtM1Val : Int) * (sqrtM1Val : Int)) % (p25519 : Int) := by
      rw [Int.natCast_mul, imod_mul (imod_natMod _) (imod_natMod _)]
      apply congrArg (· % (p25519 : Int))
      simp only [Int.natCast_mul]
      rw [Int.mul_assoc ((rInit : Int) * (rInit : Int)), Int.mul_comm ((sqrtM1Val : Int) * (sqrtM1Val : Int)) (V : Int), ← Int.mul_assoc]
    have h2 : (((rInit * rInit * V) : Nat) : Int) % (p25519 : Int) = (chk : Int) % (p25519 : Int) := by
      rw [hchk, imod_natMod]
    rw [h1, imod_mul h2 hsm_neg]
    apply int_mod_eq_of_sub_zero
    have hsub : ((chk : Int) * (-1 : Int) - (U : Int)) = -(((chk + U : Nat) : Int)) := by omega
    have hneg0 : (-((chk + U : Nat) : Int)) % (p25519 : Int) = 0 := by
      rw [show (-((chk + U : Nat) : Int)) = (0 : Int) - ((chk + U : Nat) : Int) by omega, Int.sub_emod,
          show (((chk + U : Nat) : Int)) % (p25519 : Int) = 0 by rw [← Int.natCast_emod, hchk_neg_U]; rfl]; rfl
    rw [hsub, hneg0]

theorem field_fe_carry_sqrt_ratio_m1_spec (h : SepHeap) (stackBase : AllocId)
    (out1 arg1 arg2 : Ptr)
    (u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 : U64)
    (hsf : stackFresh h stackBase 7)
    (hout : feAlloc h out1)
    (hu : feAt h arg1 u0 u1 u2 u3 u4) (hv : feAt h arg2 v0 v1 v2 v3 v4)
    (huLB : LooseBound u0 u1 u2 u3 u4) (hvLB : LooseBound v0 v1 v2 v3 v4) :
    ∃ ret h', field_fe_carry_sqrt_ratio_m1 h stackBase out1 arg1 arg2 = .ok (ret, h') ∧
      feAlloc h' out1 ∧
      stackFresh h' stackBase 7 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      (ret = (0 : I64) ∨ ret = (1 : I64)) ∧
      ∃ r0 r1 r2 r3 r4 : U64, feAt h' out1 r0 r1 r2 r3 r4 ∧ TightBound r0 r1 r2 r3 r4 ∧
        let U := eval51 u0 u1 u2 u3 u4
        let V := eval51 v0 v1 v2 v3 v4
        let rInit := (U * ((U * V) ^ (2 ^ 252 - 3))) % p25519
        let chk := (rInit * rInit * V) % p25519
        (ret = (1 : I64) ↔ (chk = U % p25519 ∨ (chk + U) % p25519 = 0)) ∧
        (ret = (1 : I64) → (eval51 r0 r1 r2 r3 r4 * eval51 r0 r1 r2 r3 r4 * V) % p25519 = U % p25519) ∧
        (eval51 r0 r1 r2 r3 r4 % p25519) % 2 = 0 ∧
        (U % p25519 = 0 → eval51 r0 r1 r2 r3 r4 % p25519 = 0) ∧
        ((chk + U) % p25519 ≠ 0 → (chk + U * feSqrtM1Val) % p25519 ≠ 0 → rInit % 2 = 0 →
          eval51 r0 r1 r2 r3 r4 % p25519 = rInit) := by
  have hnone : ∀ j : Nat, j < 7 → h (stackBase + j) = none := hsf
  have hne_out : ∀ j : Nat, j < 7 → out1.alloc ≠ stackBase + j := fun j hj => feAlloc_ne_of_none hout (hnone j hj)
  have hne_u : ∀ j : Nat, j < 7 → arg1.alloc ≠ stackBase + j := fun j hj => feAt_ne_of_none hu (hnone j hj)
  have hne_v : ∀ j : Nat, j < 7 → arg2.alloc ≠ stackBase + j := fun j hj => feAt_ne_of_none hv (hnone j hj)
  obtain ⟨h1, hro, hroAlloc, hroAt, fro⟩ := allocConstU64Arr_5_spec
    (1718705420411056 : U64) (234908883556509 : U64) (2233514472574048 : U64)
    (2117202627021982 : U64) (765476049583133 : U64) (hnone 0 (by decide))
  let roP : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  have hroLB : LooseBound (1718705420411056 : U64) (234908883556509 : U64)
      (2233514472574048 : U64) (2117202627021982 : U64) (765476049583133 : U64) :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨h2, haw, ⟨blkw, hlw, hszw⟩, fw⟩ := allocBlock_spec (h := h1) (id := stackBase + 1) (sz := 40)
    (by rw [fro _ (slot_ne (by decide))]; exact hnone 1 (by decide))
  let wP : Ptr := { alloc := stackBase + 1, offset := (0 : I64) }
  have hwAlloc2 : feAlloc h2 wP := ⟨rfl, blkw, hlw, by omega⟩
  have hu2 := feAt_of_frame (feAt_of_frame hu (fro _ (hne_u 0 (by decide)))) (fw _ (hne_u 1 (by decide)))
  have hv2 := feAt_of_frame (feAt_of_frame hv (fro _ (hne_v 0 (by decide)))) (fw _ (hne_v 1 (by decide)))
  obtain ⟨h3, hmw, hwAlloc3, fmw, w0, w1, w2, w3, w4, hwAt3, hwTB3, hwVal3⟩ :=
    field_fe_carry_mul_spec h2 wP arg1 arg2 u0 u1 u2 u3 u4 v0 v1 v2 v3 v4 hwAlloc2 hu2 hv2 huLB hvLB
  have hfr_03 : ∀ k, k ≠ stackBase + 0 → k ≠ stackBase + 1 → h3 k = h k := fun k h0 h1' => by
    rw [fmw k h1', fw k h1', fro k h0]
  obtain ⟨h4, hat1, ⟨blkt1, hlt1, hszt1⟩, ft1⟩ := allocBlock_spec (h := h3) (id := stackBase + 2) (sz := 40)
    (by rw [hfr_03 _ (slot_ne (by decide)) (slot_ne (by decide))]; exact hnone 2 (by decide))
  obtain ⟨h5, hat2, ⟨blkt2, hlt2, hszt2⟩, ft2⟩ := allocBlock_spec (h := h4) (id := stackBase + 3) (sz := 40)
    (by rw [ft1 _ (slot_ne (by decide)), hfr_03 _ (slot_ne (by decide)) (slot_ne (by decide))]; exact hnone 3 (by decide))
  obtain ⟨h6, hat3, ⟨blkt3, hlt3, hszt3⟩, ft3⟩ := allocBlock_spec (h := h5) (id := stackBase + 4) (sz := 40)
    (by rw [ft2 _ (slot_ne (by decide)), ft1 _ (slot_ne (by decide)), hfr_03 _ (slot_ne (by decide)) (slot_ne (by decide))]; exact hnone 4 (by decide))
  let t1P : Ptr := { alloc := stackBase + 2, offset := (0 : I64) }
  let t2P : Ptr := { alloc := stackBase + 3, offset := (0 : I64) }
  let t3P : Ptr := { alloc := stackBase + 4, offset := (0 : I64) }
  have hfr_36 : ∀ k, k ≠ stackBase + 2 → k ≠ stackBase + 3 → k ≠ stackBase + 4 → h6 k = h3 k := fun k h2' h3' h4' => by
    rw [ft3 k h4', ft2 k h3', ft1 k h2']
  have hwAlloc6 := feAlloc_of_frame hwAlloc3 (hfr_36 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide)))
  have hwAt6 := feAt_of_frame hwAt3 (hfr_36 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide)))
  have ht1Alloc6 : feAlloc h6 t1P := ⟨rfl, blkt1, by rw [ft3 _ (slot_ne (by decide)), ft2 _ (slot_ne (by decide))]; exact hlt1, by omega⟩
  have ht2Alloc6 : feAlloc h6 t2P := ⟨rfl, blkt2, by rw [ft3 _ (slot_ne (by decide))]; exact hlt2, by omega⟩
  have ht3Alloc6 : feAlloc h6 t3P := ⟨rfl, blkt3, hlt3, by omega⟩
  have hu6 := feAt_of_frame hu ((hfr_36 _ (hne_u 2 (by decide)) (hne_u 3 (by decide)) (hne_u 4 (by decide))).trans (hfr_03 _ (hne_u 0 (by decide)) (hne_u 1 (by decide))))
  obtain ⟨h7, hchain, hwAlloc7, ht1Alloc7, ht2Alloc7, ht3Alloc7, fchain, r0, r1, r2, r3, r4, hrAt7, hrTB7, hrVal7⟩ :=
    sqrt_ratio_chain_spec h6 wP t1P t2P t3P arg1 w0 w1 w2 w3 w4 u0 u1 u2 u3 u4
      (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))
      (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))
      (hne_u 2 (by decide)) (hne_u 3 (by decide)) (hne_u 4 (by decide))
      hwAlloc6 ht1Alloc6 ht2Alloc6 ht3Alloc6 hwAt6 hwTB3 hu6 huLB
  have hfr_07 : ∀ k, (∀ j : Nat, j < 5 → k ≠ stackBase + j) → h7 k = h k := fun k hall => by
    rw [fchain k (hall 2 (by decide)) (hall 3 (by decide)) (hall 4 (by decide)),
        hfr_36 k (hall 2 (by decide)) (hall 3 (by decide)) (hall 4 (by decide)),
        hfr_03 k (hall 0 (by decide)) (hall 1 (by decide))]
  obtain ⟨h8, hab, ⟨blkb, hlb, hszb⟩, fb⟩ := allocBlock_spec (h := h7) (id := stackBase + 5) (sz := 32)
    (by rw [hfr_07 _ (fun j hj => slot_ne (by omega))]; exact hnone 5 (by decide))
  let bP : Ptr := { alloc := stackBase + 5, offset := (0 : I64) }
  have hbAlloc8 : bytes32Alloc h8 bP := ⟨rfl, blkb, hlb, by omega⟩
  obtain ⟨h9, hcsq, ht2Alloc9, fcsq, s0, s1, s2, s3, s4, hsAt9, hsTB9, hsVal9⟩ :=
    field_fe_carry_square_spec h8 t2P t1P r0 r1 r2 r3 r4
      (feAlloc_of_frame ht2Alloc7 (fb _ (slot_ne (by decide))))
      (feAt_of_frame hrAt7 (fb _ (slot_ne (by decide)))) (tight_to_loose hrTB7)
  have hv9 := feAt_of_frame hv ((fcsq _ (hne_v 3 (by decide))).trans ((fb _ (hne_v 5 (by decide))).trans (hfr_07 _ (fun j hj => hne_v j (by omega)))))
  obtain ⟨h10, hcmul, ht2Alloc10, fcmul, c0, c1, c2, c3, c4, hcAt10, hcTB10, hcVal10⟩ :=
    field_fe_carry_mul_spec h9 t2P t2P arg2 s0 s1 s2 s3 s4 v0 v1 v2 v3 v4 ht2Alloc9 hsAt9 hv9 (tight_to_loose hsTB9) hvLB
  obtain ⟨h11, htb_b, hbAlloc11, ftb_b, bsB, hbsB11, hevB, _⟩ :=
    field_fe_to_bytes_spec h10 bP t2P c0 c1 c2 c3 c4
      (bytes32Alloc_of_frame hbAlloc8 ((fcmul _ (slot_ne (by decide))).trans (fcsq _ (slot_ne (by decide)))))
      hcAt10 hcTB10
  have hfr_7_11 : ∀ k, k ≠ stackBase + 3 → k ≠ stackBase + 5 → h11 k = h7 k := fun k h3' h5' => by
    rw [ftb_b k h5', fcmul k h3', fcsq k h3', fb k h5']
  -- u, neg_u, neg_u_i
  have hu11 := feAt_of_frame hu ((hfr_7_11 _ (hne_u 3 (by decide)) (hne_u 5 (by decide))).trans (hfr_07 _ (fun j hj => hne_u j (by omega))))
  obtain ⟨h12, hcu, ht3Alloc12, fcu, cu0, cu1, cu2, cu3, cu4, hcuAt12, hcuTB12, hcuVal12⟩ :=
    field_fe_carry_spec h11 t3P arg1 u0 u1 u2 u3 u4
      (feAlloc_of_frame ht3Alloc7 (hfr_7_11 _ (slot_ne (by decide)) (slot_ne (by decide)))) hu11 huLB
  obtain ⟨h13, hnegu, hwAlloc13, fnegu, nu0, nu1, nu2, nu3, nu4, hnuAt13, hnuTB13, hnuSum13⟩ :=
    field_fe_carry_opp_spec h12 wP t3P cu0 cu1 cu2 cu3 cu4
      (feAlloc_of_frame hwAlloc7 ((fcu _ (slot_ne (by decide))).trans (hfr_7_11 _ (slot_ne (by decide)) (slot_ne (by decide))))) hcuAt12 hcuTB12
  have hroAt13 := feAt_of_frame hroAt ((fnegu _ (slot_ne (by decide))).trans ((fcu _ (slot_ne (by decide))).trans ((hfr_7_11 _ (slot_ne (by decide)) (slot_ne (by decide))).trans ((fchain _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans ((hfr_36 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans ((fmw _ (slot_ne (by decide))).trans (fw _ (slot_ne (by decide)))))))))
  obtain ⟨h14, hnegui, ht2Alloc14, fnegui, nui0, nui1, nui2, nui3, nui4, hnuiAt14, hnuiTB14, hnuiVal14⟩ :=
    field_fe_carry_mul_spec h13 t2P wP roP nu0 nu1 nu2 nu3 nu4
      (1718705420411056 : U64) (234908883556509 : U64) (2233514472574048 : U64)
      (2117202627021982 : U64) (765476049583133 : U64)
      (feAlloc_of_frame ht2Alloc10 ((fnegu _ (slot_ne (by decide))).trans ((fcu _ (slot_ne (by decide))).trans (ftb_b _ (slot_ne (by decide))))))
      hnuAt13 hroAt13 (tight_to_loose hnuTB13) hroLB
  have hfr_11_14 : ∀ k, k ≠ stackBase + 4 → k ≠ stackBase + 1 → k ≠ stackBase + 3 → h14 k = h11 k := fun k h4' h1' h3' => by
    rw [fnegui k h3', fnegu k h1', fcu k h4']
  have hbAlloc14 := bytes32Alloc_of_frame hbAlloc11 (hfr_11_14 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide)))
  have hbsB14 := bytes32At_of_frame hbsB11 (hfr_11_14 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide)))
  have hsf14 : stackFresh h14 (stackBase + 6) 1 := fun j hj => by
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj; rw [hj0, Nat.add_zero]
    rw [hfr_11_14 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide)),
        hfr_7_11 _ (slot_ne (by decide)) (slot_ne (by decide)),
        hfr_07 _ (fun m hm => slot_ne (by omega))]
    exact hnone 6 (by decide)
  obtain ⟨c_ok, h15, heq1, f15, hc_ok⟩ :=
    field_fe_equal_bytes_spec h14 (stackBase + 6) t3P bP cu0 cu1 cu2 cu3 cu4 bsB hsf14
      (feAt_of_frame hcuAt12 ((fnegui _ (slot_ne (by decide))).trans (fnegu _ (slot_ne (by decide))))) hcuTB12 hbAlloc14 hbsB14
  obtain ⟨c_fl, h16, heq2, f16, hc_fl⟩ :=
    field_fe_equal_bytes_spec h15 (stackBase + 6) wP bP nu0 nu1 nu2 nu3 nu4 bsB
      (stackFresh_of_frame hsf14 fun _ _ => f15 _)
      (feAt_of_frame hnuAt13 ((f15 _).trans (fnegui _ (slot_ne (by decide))))) hnuTB13
      (bytes32Alloc_of_frame hbAlloc14 (f15 _)) (bytes32At_of_frame hbsB14 (f15 _))
  obtain ⟨c_fli, h17, heq3, f17, hc_fli⟩ :=
    field_fe_equal_bytes_spec h16 (stackBase + 6) t2P bP nui0 nui1 nui2 nui3 nui4 bsB
      (stackFresh_of_frame hsf14 fun _ _ => (f16 _).trans (f15 _))
      (feAt_of_frame hnuiAt14 ((f16 _).trans (f15 _))) hnuiTB14
      (bytes32Alloc_of_frame hbAlloc14 ((f16 _).trans (f15 _))) (bytes32At_of_frame hbsB14 ((f16 _).trans (f15 _)))
  have hfr_14_17 : ∀ k, h17 k = h14 k := fun k => by rw [f17 k, f16 k, f15 k]
  -- r_prime = r * SQRT_M1; cond_assign; carry_abs
  have hrAt17 := feAt_of_frame hrAt7 ((hfr_14_17 _).trans ((hfr_11_14 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans (hfr_7_11 _ (slot_ne (by decide)) (slot_ne (by decide)))))
  have hroAt17 := feAt_of_frame hroAt13 ((hfr_14_17 _).trans (fnegui _ (slot_ne (by decide))))
  obtain ⟨h18, hrp, ht2Alloc18, frp, rp0, rp1, rp2, rp3, rp4, hrpAt18, hrpTB18, hrpVal18⟩ :=
    field_fe_carry_mul_spec h17 t2P t1P roP r0 r1 r2 r3 r4
      (1718705420411056 : U64) (234908883556509 : U64) (2233514472574048 : U64)
      (2117202627021982 : U64) (765476049583133 : U64)
      (feAlloc_of_frame ht2Alloc14 (hfr_14_17 _)) hrAt17 hroAt17 (tight_to_loose hrTB7) hroLB
  have hflag_or : (c_fl ||| c_fli) = (0 : I64) ∨ (c_fl ||| c_fli) = (1 : I64) := by
    rw [hc_fl, hc_fli]; split <;> split <;> first | (left; decide) | (right; decide)
  have hret_or : (c_ok ||| c_fl) = (0 : I64) ∨ (c_ok ||| c_fl) = (1 : I64) := by
    rw [hc_ok, hc_fl]; split <;> split <;> first | (left; decide) | (right; decide)
  have ht1Alloc18 := feAlloc_of_frame ht1Alloc7 ((frp _ (slot_ne (by decide))).trans ((hfr_14_17 _).trans ((hfr_11_14 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans (hfr_7_11 _ (slot_ne (by decide)) (slot_ne (by decide))))))
  obtain ⟨h19, hca, ht1Alloc19, fca, hrSelAt19⟩ :=
    field_fe_cond_assign_spec h18 t1P t2P (c_fl ||| c_fli) r0 r1 r2 r3 r4 rp0 rp1 rp2 rp3 rp4
      ht1Alloc18 (feAt_of_frame hrAt17 (frp _ (slot_ne (by decide)))) hrpAt18 hflag_or
  have hrSelTB : TightBound
      (if (c_fl ||| c_fli) == (0 : I64) then r0 else rp0)
      (if (c_fl ||| c_fli) == (0 : I64) then r1 else rp1)
      (if (c_fl ||| c_fli) == (0 : I64) then r2 else rp2)
      (if (c_fl ||| c_fli) == (0 : I64) then r3 else rp3)
      (if (c_fl ||| c_fli) == (0 : I64) then r4 else rp4) := by
    rcases hflag_or with h0 | h1'
    · rw [h0]; simp only [beq_self_eq_true, ↓reduceIte]; exact hrTB7
    · rw [h1']; simp only [show ((1 : I64) == (0 : I64)) = false by decide, Bool.false_eq_true, ↓reduceIte]; exact hrpTB18
  have hfr_0_19 : ∀ k, (∀ j : Nat, j < 6 → k ≠ stackBase + j) → h19 k = h k := fun k hall => by
    rw [fca k (hall 2 (by decide)), frp k (hall 3 (by decide)), hfr_14_17 k,
        hfr_11_14 k (hall 4 (by decide)) (hall 1 (by decide)) (hall 3 (by decide)),
        hfr_7_11 k (hall 3 (by decide)) (hall 5 (by decide)),
        hfr_07 k (fun m hm => hall m (by omega))]
  have hsf19 : stackFresh h19 (stackBase + 6) 1 := fun j hj => by
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj; rw [hj0, Nat.add_zero]
    rw [hfr_0_19 _ (fun m hm => slot_ne (by omega))]; exact hnone 6 (by decide)
  obtain ⟨h20, habs, hout20, hsf20, fabs, o0, o1, o2, o3, o4, hoAt20, hoTB20, hoSq20, hoEven20, hoZero20, hoEvenId20⟩ :=
    field_fe_carry_abs_spec h19 (stackBase + 6) out1 t1P _ _ _ _ _ hsf19
      (feAlloc_of_frame hout (hfr_0_19 _ (fun m hm => hne_out m (by omega)))) hrSelAt19 hrSelTB
  -- Zero and free stackBase + 0..5
  have hfr_19_20 : ∀ j : Nat, j < 6 → h20 (stackBase + j) = h19 (stackBase + j) := fun j hj =>
    fabs _ (hne_out j (by omega)).symm
  have hwAlloc20 := feAlloc_of_frame hwAlloc13 ((hfr_19_20 1 (by decide)).trans ((fca _ (slot_ne (by decide))).trans ((frp _ (slot_ne (by decide))).trans ((hfr_14_17 _).trans (fnegui _ (slot_ne (by decide)))))))
  have ht1Alloc20 := feAlloc_of_frame ht1Alloc19 (hfr_19_20 2 (by decide))
  have ht2Alloc20 := feAlloc_of_frame ht2Alloc18 ((hfr_19_20 3 (by decide)).trans (fca _ (slot_ne (by decide))))
  have ht3Alloc20 := feAlloc_of_frame ht3Alloc12 ((hfr_19_20 4 (by decide)).trans ((fca _ (slot_ne (by decide))).trans ((frp _ (slot_ne (by decide))).trans ((hfr_14_17 _).trans ((fnegui _ (slot_ne (by decide))).trans (fnegu _ (slot_ne (by decide))))))))
  have hbAlloc20 := bytes32Alloc_of_frame hbAlloc14 ((hfr_19_20 5 (by decide)).trans ((fca _ (slot_ne (by decide))).trans ((frp _ (slot_ne (by decide))).trans (hfr_14_17 _))))
  have hroAlloc20 := feAlloc_of_frame hroAlloc ((hfr_19_20 0 (by decide)).trans ((fca _ (slot_ne (by decide))).trans ((frp _ (slot_ne (by decide))).trans ((hfr_14_17 _).trans ((hfr_11_14 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans ((hfr_7_11 _ (slot_ne (by decide)) (slot_ne (by decide))).trans ((fchain _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans ((hfr_36 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans ((fmw _ (slot_ne (by decide))).trans (fw _ (slot_ne (by decide))))))))))))
  obtain ⟨h21, hz1, ⟨bzw, hlzw, _⟩, fz1⟩ := zeroBytes_spec (p := wP) (n := 40) rfl hwAlloc20.2
  obtain ⟨h22, hz2, ⟨bzt1, hlzt1, _⟩, fz2⟩ := zeroBytes_spec (p := t1P) (n := 40) rfl (feAlloc_of_frame ht1Alloc20 (fz1 _ (slot_ne (by decide)))).2
  obtain ⟨h23, hz3, ⟨bzt2, hlzt2, _⟩, fz3⟩ := zeroBytes_spec (p := t2P) (n := 40) rfl (feAlloc_of_frame ht2Alloc20 ((fz2 _ (slot_ne (by decide))).trans (fz1 _ (slot_ne (by decide))))).2
  obtain ⟨h24, hz4, ⟨bzt3, hlzt3, _⟩, fz4⟩ := zeroBytes_spec (p := t3P) (n := 40) rfl (feAlloc_of_frame ht3Alloc20 ((fz3 _ (slot_ne (by decide))).trans ((fz2 _ (slot_ne (by decide))).trans (fz1 _ (slot_ne (by decide)))))).2
  obtain ⟨h25, hz5, ⟨bzb, hlzb, _⟩, fz5⟩ := zeroBytes_spec (p := bP) (n := 32) rfl (bytes32Alloc_of_frame hbAlloc20 ((fz4 _ (slot_ne (by decide))).trans ((fz3 _ (slot_ne (by decide))).trans ((fz2 _ (slot_ne (by decide))).trans (fz1 _ (slot_ne (by decide))))))).2
  obtain ⟨h26, hf5, hn5', ff5⟩ := freeBlock_spec (h := h25) (id := stackBase + 5) ⟨bzb, hlzb⟩
  obtain ⟨h27, hf4, hn4', ff4⟩ := freeBlock_spec (h := h26) (id := stackBase + 4) ⟨bzt3, by rw [ff5 _ (slot_ne (by decide)), fz5 _ (slot_ne (by decide))]; exact hlzt3⟩
  obtain ⟨h28, hf3, hn3', ff3⟩ := freeBlock_spec (h := h27) (id := stackBase + 3) ⟨bzt2, by rw [ff4 _ (slot_ne (by decide)), ff5 _ (slot_ne (by decide)), fz5 _ (slot_ne (by decide)), fz4 _ (slot_ne (by decide))]; exact hlzt2⟩
  obtain ⟨h29, hf2, hn2', ff2⟩ := freeBlock_spec (h := h28) (id := stackBase + 2) ⟨bzt1, by rw [ff3 _ (slot_ne (by decide)), ff4 _ (slot_ne (by decide)), ff5 _ (slot_ne (by decide)), fz5 _ (slot_ne (by decide)), fz4 _ (slot_ne (by decide)), fz3 _ (slot_ne (by decide))]; exact hlzt1⟩
  obtain ⟨h30, hf1, hn1', ff1⟩ := freeBlock_spec (h := h29) (id := stackBase + 1) ⟨bzw, by rw [ff2 _ (slot_ne (by decide)), ff3 _ (slot_ne (by decide)), ff4 _ (slot_ne (by decide)), ff5 _ (slot_ne (by decide)), fz5 _ (slot_ne (by decide)), fz4 _ (slot_ne (by decide)), fz3 _ (slot_ne (by decide)), fz2 _ (slot_ne (by decide))]; exact hlzw⟩
  obtain ⟨h31, hf0, hn0', ff0⟩ := freeBlock_spec (h := h30) (id := stackBase + 0) (let ⟨_, b, hl, _⟩ := hroAlloc20; ⟨b, by rw [ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide)), ff3 _ (slot_ne (by decide)), ff4 _ (slot_ne (by decide)), ff5 _ (slot_ne (by decide)), fz5 _ (slot_ne (by decide)), fz4 _ (slot_ne (by decide)), fz3 _ (slot_ne (by decide)), fz2 _ (slot_ne (by decide)), fz1 _ (slot_ne (by decide))]; exact hl⟩)
  have hfr_20_31 : ∀ k, (∀ j : Nat, j < 6 → k ≠ stackBase + j) → h31 k = h20 k := fun k hall => by
    rw [ff0 k (hall 0 (by decide)), ff1 k (hall 1 (by decide)), ff2 k (hall 2 (by decide)),
        ff3 k (hall 3 (by decide)), ff4 k (hall 4 (by decide)), ff5 k (hall 5 (by decide)),
        fz5 k (hall 5 (by decide)), fz4 k (hall 4 (by decide)), fz3 k (hall 3 (by decide)),
        fz2 k (hall 2 (by decide)), fz1 k (hall 1 (by decide))]
  have hsf31 : stackFresh h31 stackBase 7 := by
    intro j hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hn0'
    · rw [ff0 _ (slot_ne (by decide))]; exact hn1'
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide))]; exact hn2'
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide))]; exact hn3'
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide)), ff3 _ (slot_ne (by decide))]; exact hn4'
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide)), ff3 _ (slot_ne (by decide)), ff4 _ (slot_ne (by decide))]; exact hn5'
    · rw [hfr_20_31 _ (fun m hm => slot_ne (by omega))]
      simpa only [Nat.add_zero] using hsf20 0 (by decide)
  have hfr_final : ∀ k ≠ out1.alloc, h31 k = h k := fun k hk => by
    by_cases hslot : ∃ j : Nat, j < 7 ∧ k = stackBase + j
    · rcases hslot with ⟨j, hj, rfl⟩; rw [hsf31 j hj, hnone j hj]
    · have hall : ∀ j : Nat, j < 6 → k ≠ stackBase + j := fun j hj e => hslot ⟨j, by omega, e⟩
      rw [hfr_20_31 k hall, fabs k hk, hfr_0_19 k hall]
  -- Algebraic properties of ret and output r
  let U := eval51 u0 u1 u2 u3 u4
  let V := eval51 v0 v1 v2 v3 v4
  let rInit := (U * ((U * V) ^ (2 ^ 252 - 3))) % p25519
  let chk := (rInit * rInit * V) % p25519
  have hr_eq : eval51 r0 r1 r2 r3 r4 % p25519 = rInit := by
    rw [hrVal7]; dsimp only [rInit, U, V]
    rw [Nat.mul_mod, Nat.pow_mod, hwVal3, ← Nat.pow_mod, ← Nat.mul_mod]
  have hchk_eq : evalBytes32 bsB = chk := by
    rw [hevB, hcVal10]
    dsimp only [chk, rInit, U, V]
    rw [mod_mul_congr hsVal9 rfl, mod_mul_congr (mod_mul_congr hr_eq hr_eq) rfl]
    rw [mod_mul_congr (mod_mul_congr (Nat.mod_mod _ _).symm (Nat.mod_mod _ _).symm) rfl]
  have hnu_sum : (eval51 nu0 nu1 nu2 nu3 nu4 + U) % p25519 = 0 := by
    rw [Nat.add_mod, ← hcuVal12, ← Nat.add_mod]; exact hnuSum13
  have hnui_sum : (eval51 nui0 nui1 nui2 nui3 nui4 + U * sqrtM1Val) % p25519 = 0 := by
    have hsm : eval51 (1718705420411056 : U64) (234908883556509 : U64) (2233514472574048 : U64)
        (2117202627021982 : U64) (765476049583133 : U64) = sqrtM1Val := rfl
    rw [hsm] at hnuiVal14
    rw [Nat.add_mod, hnuiVal14, ← Nat.add_mod, ← Nat.add_mul, Nat.mul_mod, hnu_sum, Nat.zero_mul, Nat.zero_mod]
  have hok_iff : eval51 cu0 cu1 cu2 cu3 cu4 % p25519 = evalBytes32 bsB ↔ chk = U % p25519 := by
    rw [hcuVal12, hchk_eq]; exact eq_comm
  have hfl_iff : eval51 nu0 nu1 nu2 nu3 nu4 % p25519 = evalBytes32 bsB ↔ (chk + U) % p25519 = 0 := by
    rw [hchk_eq]
    have h1' := mod_neg_iff hnu_sum chk
    rw [Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos)] at h1'; exact h1'
  have hfli_iff : eval51 nui0 nui1 nui2 nui3 nui4 % p25519 = evalBytes32 bsB ↔ (chk + U * sqrtM1Val) % p25519 = 0 := by
    rw [hchk_eq]
    have h1' := mod_neg_iff hnui_sum chk
    rw [Nat.mod_eq_of_lt (Nat.mod_lt _ p25519_pos)] at h1'; exact h1'
  have hret_iff : (c_ok ||| c_fl) = (1 : I64) ↔ (chk = U % p25519 ∨ (chk + U) % p25519 = 0) := by
    rw [hc_ok, hc_fl]
    by_cases hA : eval51 cu0 cu1 cu2 cu3 cu4 % p25519 = evalBytes32 bsB <;>
    by_cases hB : eval51 nu0 nu1 nu2 nu3 nu4 % p25519 = evalBytes32 bsB
    · simp only [hA, hB, ↓reduceIte, hok_iff.mp hA, true_or, iff_true]; decide
    · simp only [hA, hB, ↓reduceIte, hok_iff.mp hA, true_or, iff_true]; decide
    · simp only [hA, hB, ↓reduceIte, hfl_iff.mp hB, or_true, iff_true]; decide
    · have hnA : ¬ (chk = U % p25519) := fun h => hA (hok_iff.mpr h)
      have hnB : ¬ ((chk + U) % p25519 = 0) := fun h => hB (hfl_iff.mpr h)
      simp only [hA, hB, ↓reduceIte, hnA, hnB, or_self, iff_false]; decide
  have hfl_or_iff : ((c_fl ||| c_fli) == (0 : I64)) = false ↔
      ((chk + U) % p25519 = 0 ∨ (chk + U * sqrtM1Val) % p25519 = 0) := by
    rw [hc_fl, hc_fli]
    by_cases hA : eval51 nu0 nu1 nu2 nu3 nu4 % p25519 = evalBytes32 bsB <;>
    by_cases hB : eval51 nui0 nui1 nui2 nui3 nui4 % p25519 = evalBytes32 bsB
    · simp only [hA, hB, ↓reduceIte, hfl_iff.mp hA, true_or, iff_true]; decide
    · simp only [hA, hB, ↓reduceIte, hfl_iff.mp hA, true_or, iff_true]; decide
    · simp only [hA, hB, ↓reduceIte, hfli_iff.mp hB, or_true, iff_true]; decide
    · have hnA : ¬ ((chk + U) % p25519 = 0) := fun h => hA (hfl_iff.mpr h)
      have hnB : ¬ ((chk + U * sqrtM1Val) % p25519 = 0) := fun h => hB (hfli_iff.mpr h)
      simp only [hA, hB, ↓reduceIte, hnA, hnB, or_self, iff_false]; decide
  refine ⟨c_ok ||| c_fl, h31, ?_,
    feAlloc_of_frame hout20 (hfr_20_31 _ (fun m hm => hne_out m (by omega))),
    hsf31, hfr_final, hret_or, o0, o1, o2, o3, o4,
    feAt_of_frame hoAt20 (hfr_20_31 _ (fun m hm => hne_out m (by omega))), hoTB20,
    hret_iff, ?_, hoEven20, ?_, ?_⟩
  · unfold field_fe_carry_sqrt_ratio_m1
    dsimp only [roP, wP, t1P, t2P, t3P, bP] at hmw hchain hcsq hcmul htb_b hcu hnegu hnegui heq1 heq2 heq3 hrp hca habs hz1 hz2 hz3 hz4 hz5
    simp only [hro, haw, hmw, hat1, hat2, hat3, bind_ok_eq]
    rw [hchain]
    unfold field_fe_relax_cast
    simp only [pure_bind_eq, bind_ok_eq, hab, hcsq, hcmul, htb_b, hcu, hnegu, hnegui, heq1, heq2, heq3,
      hrp, hca, habs, hz1, hz2, hz3, hz4, hz5, hf5, hf4, hf3, hf2, hf1, hf0]; rfl
  · intro hret1
    have hsq_o : (eval51 o0 o1 o2 o3 o4 * eval51 o0 o1 o2 o3 o4) % p25519 =
        if ((c_fl ||| c_fli) == (0 : I64)) then (rInit * rInit) % p25519
        else (rInit * rInit * (sqrtM1Val * sqrtM1Val)) % p25519 := by
      rw [hoSq20]
      rcases hflag_or with h0 | h1'
      · rw [h0]; simp only [beq_self_eq_true, ↓reduceIte]
        exact (mod_mul_congr hr_eq hr_eq).trans (mod_mul_congr (Nat.mod_mod _ _).symm (Nat.mod_mod _ _).symm)
      · rw [h1']; simp only [show ((1 : I64) == (0 : I64)) = false by decide, Bool.false_eq_true, ↓reduceIte]
        have hsm : eval51 (1718705420411056 : U64) (234908883556509 : U64) (2233514472574048 : U64)
            (2117202627021982 : U64) (765476049583133 : U64) = sqrtM1Val := rfl
        rw [hsm] at hrpVal18
        rw [mod_mul_congr hrpVal18 hrpVal18]
        have hre : eval51 r0 r1 r2 r3 r4 * sqrtM1Val * (eval51 r0 r1 r2 r3 r4 * sqrtM1Val) =
            (eval51 r0 r1 r2 r3 r4 * eval51 r0 r1 r2 r3 r4) * (sqrtM1Val * sqrtM1Val) := by
          rw [Nat.mul_assoc (eval51 r0 r1 r2 r3 r4), Nat.mul_left_comm sqrtM1Val (eval51 r0 r1 r2 r3 r4), ← Nat.mul_assoc]
        rw [hre, mod_mul_congr (mod_mul_congr hr_eq hr_eq) rfl]
        exact mod_mul_congr (mod_mul_congr (Nat.mod_mod _ _).symm (Nat.mod_mod _ _).symm) rfl
    exact sqrt_ratio_m1_alg U V rInit chk (eval51 o0 o1 o2 o3 o4 * eval51 o0 o1 o2 o3 o4)
      ((c_fl ||| c_fli) == (0 : I64)) rfl
      (fun hu0 => by dsimp only [rInit]; rw [Nat.mul_mod, hu0, Nat.zero_mul, Nat.zero_mod])
      hsq_o hfl_or_iff (hret_iff.mp hret1)
  · intro hu0
    apply hoZero20
    have hri0 : rInit = 0 := by dsimp only [rInit]; rw [Nat.mul_mod, hu0, Nat.zero_mul, Nat.zero_mod]
    have hr0 : eval51 r0 r1 r2 r3 r4 % p25519 = 0 := by rw [hr_eq, hri0]
    rcases hflag_or with h0 | h1'
    · rw [h0]; simp only [beq_self_eq_true, ↓reduceIte]; exact hr0
    · rw [h1']; simp only [show ((1 : I64) == (0 : I64)) = false by decide, Bool.false_eq_true, ↓reduceIte]
      rw [hrpVal18, Nat.mul_mod, hr0, Nat.zero_mul, Nat.zero_mod]
  · intro hnfl hnfli hrEven
    have hbf : ((c_fl ||| c_fli) == (0 : I64)) = true := by
      cases hb : ((c_fl ||| c_fli) == (0 : I64))
      · rcases hfl_or_iff.mp hb with h1' | h2'
        · exact False.elim (hnfl h1')
        · exact False.elim (hnfli h2')
      · rfl
    have hsel_eq : eval51 (if (c_fl ||| c_fli) == (0 : I64) then r0 else rp0)
        (if (c_fl ||| c_fli) == (0 : I64) then r1 else rp1)
        (if (c_fl ||| c_fli) == (0 : I64) then r2 else rp2)
        (if (c_fl ||| c_fli) == (0 : I64) then r3 else rp3)
        (if (c_fl ||| c_fli) == (0 : I64) then r4 else rp4) % p25519 = rInit := by
      simp only [hbf, ↓reduceIte]; exact hr_eq
    rw [hoEvenId20 (by rw [hsel_eq]; exact hrEven), hsel_eq]

/-! ## Bit-Level & Curve Helpers for RFC 8032 Encoding/Decoding -/

private theorem nat_testBit_eq (n i : Nat) : n.testBit i = decide ((n / 2 ^ i) % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.and_comm, Nat.and_one_is_mod]
  cases h : (n / 2 ^ i) % 2 with
  | zero => rfl
  | succ k =>
    have hlt : (n / 2 ^ i) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k = 0 := by omega
    subst hk; rfl

private theorem byte31_lt_128_of_evalBytes32_lt_p25519 {bs : Fin 32 → U8}
    (hlt : evalBytes32 bs < p25519) : (bs ⟨31, by decide⟩).toNat < 128 := by
  have hge : (bs ⟨31, by decide⟩).toNat * 2 ^ 248 ≤ evalBytes32 bs := by
    unfold evalBytes32 evalBytes32Aux; simp only [show (31 : Nat) < 32 by decide, ↓reduceDIte]
    omega
  have hp : p25519 < 128 * 2 ^ 248 := by decide
  omega

private theorem u8_or_shl7_and127 {b bit : U8} (hb : b.toNat < 128) (hbit : bit = 0 ∨ bit = 1) :
    ((b ||| (bit <<< 7)) &&& (127 : U8)) = b := by
  have h127val : (127 : U8).toNat = 127 := rfl
  have h1 : ∀ i : Nat, 7 ≤ i → (127 : U8).toNat < 2 ^ i := fun i hi =>
    Nat.lt_of_lt_of_le (by decide : (127 : U8).toNat < 2 ^ 7) (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  have h2 : ∀ i : Nat, 7 ≤ i → b.toNat < 2 ^ i := fun i hi =>
    Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq; intro i
  rw [UInt8.toNat_and, UInt8.toNat_or, Nat.testBit_and, Nat.testBit_or]
  rcases hbit with rfl | rfl
  · have hsh : ((0 : U8) <<< (7 : U8)).toNat = 0 := by decide
    rw [hsh, Nat.zero_testBit, Bool.or_false]
    by_cases hi : i < 7
    · have h127 : (127 : U8).toNat.testBit i = true := by
        have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [h127, Bool.and_true]
    · rw [Nat.testBit_lt_two_pow (h1 i (by omega)), Nat.testBit_lt_two_pow (h2 i (by omega)), Bool.and_false]
  · have hsh : ((1 : U8) <<< (7 : U8)).toNat = 128 := by decide
    rw [hsh]
    by_cases hi : i < 7
    · have h127 : (127 : U8).toNat.testBit i = true := by
        have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have h128 : (128 : Nat).testBit i = false := by
        have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [h127, h128, Bool.or_false, Bool.and_true]
    · rw [Nat.testBit_lt_two_pow (h1 i (by omega)), Nat.testBit_lt_two_pow (h2 i (by omega)), Bool.and_false]

private theorem u8_or_shl7_div128 {b bit : U8} (hb : b.toNat < 128) (hbit : bit = 0 ∨ bit = 1) :
    (b ||| (bit <<< 7)).toNat / 128 = bit.toNat := by
  have hor : (b ||| (bit <<< 7)).toNat = b.toNat + bit.toNat * 128 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [UInt8.toNat_or, Nat.testBit_or]
    rcases hbit with rfl | rfl
    · have hsh : ((0 : U8) <<< (7 : U8)).toNat = 0 := by decide
      rw [hsh, Nat.zero_testBit, Bool.or_false]; simp
    · have hsh : ((1 : U8) <<< (7 : U8)).toNat = 128 := by decide
      rw [hsh]; change (b.toNat.testBit i || (128 : Nat).testBit i) = (b.toNat + 1 * 128).testBit i
      rw [Nat.one_mul]
      by_cases hi7 : i < 7
      · have h128 : (128 : Nat).testBit i = false := by
          have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [h128, Bool.or_false, nat_testBit_eq, nat_testBit_eq]
        have hmod : (b.toNat + 128) / 2 ^ i % 2 = b.toNat / 2 ^ i % 2 := by
          have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
          rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        rw [hmod]
      · by_cases hi : i = 7
        · subst hi
          have hb0 : b.toNat.testBit 7 = false := Nat.testBit_lt_two_pow hb
          rw [hb0, show (128 : Nat).testBit 7 = true by decide, Bool.false_or, nat_testBit_eq]
          have h1 : (b.toNat + 128) / 2 ^ 7 % 2 = 1 := by omega
          rw [h1]; decide
        · have hge8 : 8 ≤ i := by omega
          have hpow : 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hge8
          rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
          rfl
  rw [hor, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem u8_and127_or_shr7 (b : U8) :
    ((b &&& (127 : U8)) ||| ((b >>> 7) <<< 7)) = b := by
  have h2 : (b >>> (7 : U8)).toNat = b.toNat / 128 := by
    rw [UInt8.toNat_shiftRight, show (7 : U8).toNat % 8 = 7 by decide, Nat.shiftRight_eq_div_pow]
  have hbit : (b >>> (7 : U8)) = (0 : U8) ∨ (b >>> (7 : U8)) = (1 : U8) := by
    have hlt := b.toNat_lt
    have hdiv : (b >>> (7 : U8)).toNat = 0 ∨ (b >>> (7 : U8)).toNat = 1 := by omega
    rcases hdiv with h0 | h1'
    · left; exact UInt8.toNat_inj.mp h0
    · right; exact UInt8.toNat_inj.mp h1'
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq; intro i
  rw [UInt8.toNat_or, Nat.testBit_or, UInt8.toNat_and, Nat.testBit_and]
  by_cases hi : i < 7
  · have h127 : (127 : U8).toNat.testBit i = true := by
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hsh : ((b >>> 7) <<< 7).toNat.testBit i = false := by
      rcases hbit with h0 | h1'
      · rw [h0, show ((0 : U8) <<< (7 : U8)).toNat = 0 by decide, Nat.zero_testBit]
      · rw [h1', show ((1 : U8) <<< (7 : U8)).toNat = 128 by decide]
        have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h127, hsh, Bool.and_true, Bool.or_false]
  · have h127 : (127 : U8).toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (127 : U8).toNat < 2 ^ 7) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    rw [h127, Bool.and_false, Bool.false_or]
    by_cases hi7 : i = 7
    · subst hi7
      have hlt := b.toNat_lt
      have hb7 : b.toNat.testBit 7 = decide (b.toNat / 128 = 1) := by
        rw [nat_testBit_eq]
        have hm : b.toNat / 2 ^ 7 % 2 = b.toNat / 128 := by omega
        rw [hm]
      rcases hbit with h0 | h1'
      · have hd : b.toNat / 128 = 0 := by rw [← h2, h0]; rfl
        rw [h0, hb7, hd]; decide
      · have hd : b.toNat / 128 = 1 := by rw [← h2, h1']; rfl
        rw [h1', hb7, hd]; decide
    · have hge8 : 8 ≤ i := by omega
      have hpow : 256 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide : 0 < 2) hge8
      have hb0 : b.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt hpow)
      have hsh0 : ((b >>> 7) <<< 7).toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ((b >>> 7) <<< 7).toNat_lt hpow)
      rw [hb0, hsh0]

private theorem eval51_mod2_eq_limb0_mod2 (a0 a1 a2 a3 a4 : U64) :
    eval51 a0 a1 a2 a3 a4 % 2 = a0.toNat % 2 := by
  unfold eval51
  have h1 : (a1.toNat * 2 ^ 51 + a2.toNat * 2 ^ 102 + a3.toNat * 2 ^ 153 + a4.toNat * 2 ^ 204) % 2 = 0 := by
    have p1 : 2 ^ 51 % 2 = 0 := by decide
    have p2 : 2 ^ 102 % 2 = 0 := by decide
    have p3 : 2 ^ 153 % 2 = 0 := by decide
    have p4 : 2 ^ 204 % 2 = 0 := by decide
    omega
  omega

private theorem onEdwardsCurve_of_validExtPt {P : ExtPt} {z_inv : Nat}
    (hv : ValidExtPt P) (hzinv : (z_inv * P.Z) % p25519 = 1) :
    OnEdwardsCurve ((P.X * z_inv) % p25519) ((P.Y * z_inv) % p25519) := by
  rcases hv with ⟨_, hxy_tz, hcurve⟩
  unfold OnEdwardsCurve
  let x := (P.X * z_inv) % p25519
  let y := (P.Y * z_inv) % p25519
  have hzi : ((z_inv : Int) * (P.Z : Int)) % (p25519 : Int) = (1 : Int) % (p25519 : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_emod, hzinv]; rfl
  have hxy : ((P.X : Int) * (P.Y : Int)) % (p25519 : Int) = ((P.T : Int) * (P.Z : Int)) % (p25519 : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod, hxy_tz]
  have hTz : ((P.T : Int) * (z_inv : Int)) % (p25519 : Int) = ((x : Int) * (y : Int)) % (p25519 : Int) := by
    have hx : (x : Int) % (p25519 : Int) = ((P.X : Int) * (z_inv : Int)) % (p25519 : Int) := by
      dsimp only [x]; rw [imod_natMod, Int.natCast_mul]
    have hy : (y : Int) % (p25519 : Int) = ((P.Y : Int) * (z_inv : Int)) % (p25519 : Int) := by
      dsimp only [y]; rw [imod_natMod, Int.natCast_mul]
    calc ((P.T : Int) * (z_inv : Int)) % (p25519 : Int)
        = ((P.T : Int) * (z_inv : Int) * (1 : Int)) % (p25519 : Int) := by rw [Int.mul_one]
      _ = ((P.T : Int) * (z_inv : Int) * ((z_inv : Int) * (P.Z : Int))) % (p25519 : Int) := imod_mul rfl hzi.symm
      _ = (((P.T : Int) * (P.Z : Int)) * ((z_inv : Int) * (z_inv : Int))) % (p25519 : Int) := by congr 1; grind
      _ = (((P.X : Int) * (P.Y : Int)) * ((z_inv : Int) * (z_inv : Int))) % (p25519 : Int) := imod_mul hxy.symm rfl
      _ = (((P.X : Int) * (z_inv : Int)) * ((P.Y : Int) * (z_inv : Int))) % (p25519 : Int) := by congr 1; grind
      _ = ((x : Int) * (y : Int)) % (p25519 : Int) := imod_mul hx.symm hy.symm
  have hcurv : ((P.Y : Int) * (P.Y : Int)) % (p25519 : Int) =
      ((P.Z : Int) * (P.Z : Int) + (P.X : Int) * (P.X : Int) + (ed25519D : Int) * ((P.T : Int) * (P.T : Int))) % (p25519 : Int) := by
    have h := congrArg (fun n : Nat => (n : Int)) hcurve
    rw [Int.natCast_emod, Int.natCast_emod, Int.natCast_mul] at h
    rw [h, Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul]
    exact imod_add rfl (imod_mul rfl (by rw [imod_natMod, Int.natCast_mul]))
  apply nat_mod_eq_of_int_mod_eq
  have hl : ((y * y : Nat) : Int) % (p25519 : Int) =
      (((P.Y : Int) * (P.Y : Int)) * ((z_inv : Int) * (z_inv : Int))) % (p25519 : Int) := by
    dsimp only [y]; rw [Int.natCast_mul, imod_mul (imod_natMod _) (imod_natMod _)]
    congr 1; simp only [Int.natCast_mul]; grind
  have hr : ((1 + x * x + ed25519D * (x * x % p25519) * (y * y % p25519) : Nat) : Int) % (p25519 : Int) =
      (((P.Z : Int) * (P.Z : Int) + (P.X : Int) * (P.X : Int) + (ed25519D : Int) * ((P.T : Int) * (P.T : Int))) *
        ((z_inv : Int) * (z_inv : Int))) % (p25519 : Int) := by
    have h1' : (1 : Int) % (p25519 : Int) = (((P.Z : Int) * (P.Z : Int)) * ((z_inv : Int) * (z_inv : Int))) % (p25519 : Int) := by
      calc (1 : Int) % (p25519 : Int)
          = ((1 : Int) * (1 : Int)) % (p25519 : Int) := by rfl
        _ = (((z_inv : Int) * (P.Z : Int)) * ((z_inv : Int) * (P.Z : Int))) % (p25519 : Int) := imod_mul hzi.symm hzi.symm
        _ = (((P.Z : Int) * (P.Z : Int)) * ((z_inv : Int) * (z_inv : Int))) % (p25519 : Int) := by congr 1; grind
    have h2' : ((x * x : Nat) : Int) % (p25519 : Int) = (((P.X : Int) * (P.X : Int)) * ((z_inv : Int) * (z_inv : Int))) % (p25519 : Int) := by
      dsimp only [x]; rw [Int.natCast_mul, imod_mul (imod_natMod _) (imod_natMod _)]
      congr 1; simp only [Int.natCast_mul]; grind
    have h3' : ((ed25519D * (x * x % p25519) * (y * y % p25519) : Nat) : Int) % (p25519 : Int) =
        (((ed25519D : Int) * ((P.T : Int) * (P.T : Int))) * ((z_inv : Int) * (z_inv : Int))) % (p25519 : Int) := by
      have hxy2 : ((x * x % p25519 : Nat) : Int) * ((y * y % p25519 : Nat) : Int) % (p25519 : Int) =
          (((P.T : Int) * (z_inv : Int)) * ((P.T : Int) * (z_inv : Int))) % (p25519 : Int) := by
        rw [imod_mul (imod_natMod _) (imod_natMod _)]
        have hre : ((x * x : Nat) : Int) * ((y * y : Nat) : Int) = ((x : Int) * (y : Int)) * ((x : Int) * (y : Int)) := by
          simp only [Int.natCast_mul]; grind
        rw [hre]; exact imod_mul hTz.symm hTz.symm
      rw [Int.natCast_mul, Int.natCast_mul, Int.mul_assoc]
      rw [imod_mul rfl hxy2]; congr 1; grind
    rw [Int.natCast_add, Int.natCast_add, Int.natCast_one, imod_add (imod_add h1' h2') h3']
    congr 1; grind
  rw [hl, hr]; exact imod_mul hcurv rfl

/-! ## Verified `ge_bytes` & `ge_set_bytes` (RFC 8032 Point Encoding & Canonical Decoding) -/

private theorem ite_i64_01 (P : Prop) [Decidable P] :
    (if P then (1 : I64) else (0 : I64)) = (0 : I64) ∨ (if P then (1 : I64) else (0 : I64)) = (1 : I64) := by
  by_cases h : P
  · right; simp only [h, ↓reduceIte]
  · left; simp only [h, ↓reduceIte]

private theorem ite_i64_eq_one_iff (P : Prop) [Decidable P] :
    (if P then (1 : I64) else (0 : I64)) = (1 : I64) ↔ P := by
  by_cases h : P
  · exact ⟨fun _ => h, fun _ => by simp only [h, ↓reduceIte]⟩
  · exact ⟨fun he => by simp only [h, ↓reduceIte] at he; exact absurd he (by decide),
           fun hc => absurd hc h⟩

theorem ge_bytes_spec (h : SepHeap) (stackBase : AllocId) (ge : Group_Element) (dst : Ptr) (P : ExtPt)
    (hsf : stackFresh h stackBase 12)
    (hP : geAt h ge P) (hdst : bytes32Alloc h dst)
    (_hdisj : geDisjointFrom ge (fun k => k = dst.alloc))
    (hz : eulerNonZeroP25519 P.Z) :
    ∃ h', ge_bytes h stackBase ge (dst, (32 : I64)) = .ok h' ∧
      bytes32Alloc h' dst ∧
      stackFresh h' stackBase 12 ∧
      (∀ k ≠ dst.alloc, h' k = h k) ∧
      ∃ (bs : Fin 32 → U8) (x0 x1 x2 x3 x4 : U64),
        bytes32At h' dst bs ∧
        TightBound x0 x1 x2 x3 x4 ∧
        eval51 x0 x1 x2 x3 x4 % p25519 = (P.X * P.Z ^ (p25519 - 2)) % p25519 ∧
        evalBytes32 (maskTopBit32 bs) = (P.Y * P.Z ^ (p25519 - 2)) % p25519 ∧
        (bs ⟨31, by decide⟩).toNat / 128 = x0.toNat % 2 ∧
        (ValidExtPt P → eval51 x0 x1 x2 x3 x4 < p25519 →
          rfc8032Encodes bs ((P.X * P.Z ^ (p25519 - 2)) % p25519) ((P.Y * P.Z ^ (p25519 - 2)) % p25519)) := by
  have hne_ge : ∀ j : Nat, j < 12 → ¬ geAllocMem ge (stackBase + j) := fun j hj => geAt_ne_of_none hP (hsf j hj)
  have hne_dst : ∀ j : Nat, j < 12 → dst.alloc ≠ stackBase + j := fun j hj e => by
    rcases hdst with ⟨_, b, hl, _⟩; rw [e, hsf j hj] at hl; cases hl
  rcases hP with ⟨⟨px0, px1, px2, px3, px4, hpx, htpx, hpxv⟩,
                  ⟨py0, py1, py2, py3, py4, hpy, htpy, hpyv⟩,
                  ⟨pz0, pz1, pz2, pz3, pz4, hpz, htpz, hpzv⟩, _⟩
  obtain ⟨h1, ha0, ⟨b0, hl0, hs0⟩, fa0⟩ := allocBlock_spec (sz := 40) (hsf 0 (by decide))
  obtain ⟨h2, ha1, ⟨b1, hl1, hs1⟩, fa1⟩ := allocBlock_spec (h := h1) (id := stackBase + 1) (sz := 40)
    (by rw [fa0 _ (slot_ne (by decide))]; exact hsf 1 (by decide))
  obtain ⟨h3, ha2, ⟨b2, hl2, hs2⟩, fa2⟩ := allocBlock_spec (h := h2) (id := stackBase + 2) (sz := 40)
    (by rw [fa1 _ (slot_ne (by decide)), fa0 _ (slot_ne (by decide))]; exact hsf 2 (by decide))
  have hfr_03 : ∀ k, k ≠ stackBase + 0 → k ≠ stackBase + 1 → k ≠ stackBase + 2 → h3 k = h k := fun k h0 h1' h2' => by
    rw [fa2 k h2', fa1 k h1', fa0 k h0]
  let xP : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  let yP : Ptr := { alloc := stackBase + 1, offset := (0 : I64) }
  let ziP : Ptr := { alloc := stackBase + 2, offset := (0 : I64) }
  have hxA3 : feAlloc h3 xP := ⟨rfl, b0, by rw [fa2 _ (slot_ne (by decide)), fa1 _ (slot_ne (by decide))]; exact hl0, by omega⟩
  have hyA3 : feAlloc h3 yP := ⟨rfl, b1, by rw [fa2 _ (slot_ne (by decide))]; exact hl1, by omega⟩
  have hziA3 : feAlloc h3 ziP := ⟨rfl, b2, hl2, by omega⟩
  have hsf3 : stackFresh h3 (stackBase + 3) 9 := fun j hj => by
    rw [Nat.add_assoc, hfr_03 _ (slot_ne (by omega)) (slot_ne (by omega)) (slot_ne (by omega))]
    exact hsf (3 + j) (by omega)
  have hpz3 := feAt_of_frame hpz (hfr_03 _ (fun e => hne_ge 0 (by decide) (e ▸ Or.inr (Or.inr (Or.inl rfl))))
    (fun e => hne_ge 1 (by decide) (e ▸ Or.inr (Or.inr (Or.inl rfl))))
    (fun e => hne_ge 2 (by decide) (e ▸ Or.inr (Or.inr (Or.inl rfl)))))
  obtain ⟨h4, hinv, hziA4, hsf4, finv, z0, z1, z2, z3, z4, hzAt4, hzTB4, _, hzInv⟩ :=
    field_fe_carry_inv_spec h3 (stackBase + 3) ziP ge.z pz0 pz1 pz2 pz3 pz4 hsf3 hziA3 hpz3 (tight_to_loose htpz)
  rw [hpzv] at hzInv
  obtain ⟨hzi_mul, hzi_pow⟩ := hzInv hz
  have hpx4 := feAt_of_frame hpx ((finv _ (fun e => hne_ge 2 (by decide) (by dsimp [ziP] at e; rw [← e]; exact Or.inl rfl))).trans
    (hfr_03 _ (fun e => hne_ge 0 (by decide) (by rw [← e]; exact Or.inl rfl)) (fun e => hne_ge 1 (by decide) (by rw [← e]; exact Or.inl rfl)) (fun e => hne_ge 2 (by decide) (by rw [← e]; exact Or.inl rfl))))
  obtain ⟨h5, hmulx, hxA5, fmulx, x0, x1, x2, x3, x4, hxAt5, hxTB5, hxVal5⟩ :=
    field_fe_carry_mul_spec h4 xP ge.x ziP px0 px1 px2 px3 px4 z0 z1 z2 z3 z4
      (feAlloc_of_frame hxA3 (finv _ (slot_ne (by decide)))) hpx4 hzAt4 (tight_to_loose htpx) (tight_to_loose hzTB4)
  have hpy5 := feAt_of_frame hpy ((fmulx _ (fun e => hne_ge 0 (by decide) (by dsimp [xP] at e; rw [← e]; exact Or.inr (Or.inl rfl)))).trans
    ((finv _ (fun e => hne_ge 2 (by decide) (by dsimp [ziP] at e; rw [← e]; exact Or.inr (Or.inl rfl)))).trans
    (hfr_03 _ (fun e => hne_ge 0 (by decide) (by rw [← e]; exact Or.inr (Or.inl rfl))) (fun e => hne_ge 1 (by decide) (by rw [← e]; exact Or.inr (Or.inl rfl))) (fun e => hne_ge 2 (by decide) (by rw [← e]; exact Or.inr (Or.inl rfl))))))
  obtain ⟨h6, hmuly, hyA6, fmuly, y0, y1, y2, y3, y4, hyAt6, hyTB6, hyVal6⟩ :=
    field_fe_carry_mul_spec h5 yP ge.y ziP py0 py1 py2 py3 py4 z0 z1 z2 z3 z4
      (feAlloc_of_frame hyA3 ((fmulx _ (slot_ne (by decide))).trans (finv _ (slot_ne (by decide)))))
      hpy5 (feAt_of_frame hzAt4 (fmulx _ (slot_ne (by decide)))) (tight_to_loose htpy) (tight_to_loose hzTB4)
  have hfr_06 : ∀ k, k ≠ stackBase + 0 → k ≠ stackBase + 1 → k ≠ stackBase + 2 → h6 k = h k := fun k h0 h1' h2' => by
    rw [fmuly k h1', fmulx k h0, finv k h2', hfr_03 k h0 h1' h2']
  obtain ⟨h7, htb, hdst7, ftb, bsY, hbsY7, hevY, hltY⟩ :=
    field_fe_to_bytes_spec h6 dst yP y0 y1 y2 y3 y4
      (bytes32Alloc_of_frame hdst (hfr_06 _ (hne_dst 0 (by decide)) (hne_dst 1 (by decide)) (hne_dst 2 (by decide))))
      hyAt6 hyTB6
  have hx0_7 : readArrU64LE h7 xP 5 (0 : I64) = .ok x0 := by
    rw [readArrU64LE_of_frame ((ftb _ (hne_dst 0 (by decide)).symm).trans (fmuly _ (slot_ne (by decide))))]
    exact hxAt5.1
  have hsh_ok : u64Shl (x0 &&& (1 : U64)) (7 : U64) = .ok ((x0 &&& (1 : U64)) <<< (7 : U64)) := by
    unfold u64Shl; rw [ite_eq_right (fun h => absurd h (by decide))]
  let bit8 : U8 := u64ToU8 (x0 &&& (1 : U64))
  have hbit_nat : bit8.toNat = x0.toNat % 2 := by
    dsimp only [bit8, u64ToU8]
    rw [UInt64.toNat_toUInt8, UInt64.toNat_and, show (1 : U64).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hbit_or : bit8 = (0 : U8) ∨ bit8 = (1 : U8) := by
    have h01 : bit8.toNat = 0 ∨ bit8.toNat = 1 := by omega
    rcases h01 with h0 | h1'
    · left; exact UInt8.toNat_inj.mp h0
    · right; exact UInt8.toNat_inj.mp h1'
  have hasgn_eq : u64ToU8 ((x0 &&& (1 : U64)) <<< (7 : U64)) = bit8 <<< (7 : U8) := by
    have hxand : (x0 &&& (1 : U64)) = (0 : U64) ∨ (x0 &&& (1 : U64)) = (1 : U64) := by
      have ha : (x0 &&& (1 : U64)).toNat = x0.toNat % 2 := by
        rw [UInt64.toNat_and, show (1 : U64).toNat = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      rcases Nat.mod_two_eq_zero_or_one x0.toNat with h0 | h1'
      · left; exact UInt64.toNat_inj.mp (by rw [ha, h0]; rfl)
      · right; exact UInt64.toNat_inj.mp (by rw [ha, h1']; rfl)
    rcases hxand with h0 | h1'
    · have hb0 : bit8 = (0 : U8) := by dsimp only [bit8]; rw [h0]; rfl
      rw [h0, hb0]; decide
    · have hb1 : bit8 = (1 : U8) := by dsimp only [bit8]; rw [h1']; rfl
      rw [h1', hb1]; decide
  have hhold : readArrByte h7 dst 32 (31 : I64) = .ok (bsY ⟨31, by decide⟩) := hbsY7 ⟨31, by decide⟩
  obtain ⟨h8, hwb, hdst8, hbs8, fwb⟩ :=
    writeArrByte_32_step hdst7 hbsY7 (j := 31) (v := bsY ⟨31, by decide⟩ ||| (bit8 <<< (7 : U8))) (by decide)
  -- Zero & free x, y, z_inv
  have hfr_68 : ∀ j : Nat, j < 3 → h8 (stackBase + j) = h6 (stackBase + j) := fun j hj =>
    (fwb _ (hne_dst j (by omega)).symm).trans (ftb _ (hne_dst j (by omega)).symm)
  obtain ⟨h9, hz0, ⟨bz0, hlz0, _⟩, fz0⟩ := zeroBytes_spec (p := xP) (n := 40) rfl
    (feAlloc_of_frame hxA5 ((hfr_68 0 (by decide)).trans (fmuly _ (slot_ne (by decide))))).2
  obtain ⟨h10, hz1, ⟨bz1, hlz1, _⟩, fz1⟩ := zeroBytes_spec (p := yP) (n := 40) rfl
    (feAlloc_of_frame hyA6 ((fz0 _ (slot_ne (by decide))).trans (hfr_68 1 (by decide)))).2
  obtain ⟨h11, hz2, ⟨bz2, hlz2, _⟩, fz2⟩ := zeroBytes_spec (p := ziP) (n := 40) rfl
    (feAlloc_of_frame hziA4 ((fz1 _ (slot_ne (by decide))).trans ((fz0 _ (slot_ne (by decide))).trans ((hfr_68 2 (by decide)).trans ((fmuly _ (slot_ne (by decide))).trans (fmulx _ (slot_ne (by decide)))))))).2
  obtain ⟨h12, hf2, hn2, ff2⟩ := freeBlock_spec (h := h11) (id := stackBase + 2) ⟨bz2, hlz2⟩
  obtain ⟨h13, hf1, hn1, ff1⟩ := freeBlock_spec (h := h12) (id := stackBase + 1) ⟨bz1, by rw [ff2 _ (slot_ne (by decide)), fz2 _ (slot_ne (by decide))]; exact hlz1⟩
  obtain ⟨h14, hf0, hn0, ff0⟩ := freeBlock_spec (h := h13) (id := stackBase + 0) ⟨bz0, by rw [ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide)), fz2 _ (slot_ne (by decide)), fz1 _ (slot_ne (by decide))]; exact hlz0⟩
  have hfr_8_14 : ∀ k, k ≠ stackBase + 0 → k ≠ stackBase + 1 → k ≠ stackBase + 2 → h14 k = h8 k := fun k h0 h1' h2' => by
    rw [ff0 k h0, ff1 k h1', ff2 k h2', fz2 k h2', fz1 k h1', fz0 k h0]
  have hsf14 : stackFresh h14 stackBase 12 := by
    intro j hj
    by_cases hlt3 : j < 3
    · have hc : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hc with rfl | rfl | rfl
      · exact hn0
      · rw [ff0 _ (slot_ne (by decide))]; exact hn1
      · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide))]; exact hn2
    · rw [hfr_8_14 _ (slot_ne (by omega)) (slot_ne (by omega)) (slot_ne (by omega)),
          fwb _ (hne_dst j hj).symm, ftb _ (hne_dst j hj).symm,
          fmuly _ (slot_ne (by omega)), fmulx _ (slot_ne (by omega))]
      have hj' : j - 3 < 9 := by omega
      have hja : stackBase + 3 + (j - 3) = stackBase + j := by rw [Nat.add_assoc]; congr 1; omega
      rw [← hja]; exact hsf4 (j - 3) hj'
  let bsOut : Fin 32 → U8 := fun i => if i.val = 31 then bsY ⟨31, by decide⟩ ||| (bit8 <<< (7 : U8)) else bsY i
  have hb31_lt : (bsY ⟨31, by decide⟩).toNat < 128 := byte31_lt_128_of_evalBytes32_lt_p25519 hltY
  have hmask_eq : maskTopBit32 bsOut = bsY := by
    funext i; unfold maskTopBit32; dsimp only [bsOut]
    by_cases hi : i.val = 31
    · simp only [hi, ↓reduceIte]
      have hi' : i = ⟨31, by decide⟩ := Fin.ext hi
      rw [hi']; exact u8_or_shl7_and127 hb31_lt hbit_or
    · simp only [hi, ↓reduceIte]
  have hx_eq : eval51 x0 x1 x2 x3 x4 % p25519 = (P.X * P.Z ^ (p25519 - 2)) % p25519 := by
    rw [hpxv] at hxVal5; rw [hxVal5]; exact mod_mul_congr rfl hzi_pow
  have hy_eq : eval51 y0 y1 y2 y3 y4 % p25519 = (P.Y * P.Z ^ (p25519 - 2)) % p25519 := by
    rw [hpyv] at hyVal6; rw [hyVal6]; exact mod_mul_congr rfl hzi_pow
  have hdiv128 : (bsOut ⟨31, by decide⟩).toNat / 128 = x0.toNat % 2 := by
    dsimp only [bsOut]; simp only [↓reduceIte]
    rw [u8_or_shl7_div128 hb31_lt hbit_or, hbit_nat]
  refine ⟨h14, ?_,
    bytes32Alloc_of_frame hdst8 (hfr_8_14 _ (hne_dst 0 (by decide)) (hne_dst 1 (by decide)) (hne_dst 2 (by decide))),
    hsf14, ?_, bsOut, x0, x1, x2, x3, x4,
    bytes32At_of_frame hbs8 (hfr_8_14 _ (hne_dst 0 (by decide)) (hne_dst 1 (by decide)) (hne_dst 2 (by decide))),
    hxTB5, hx_eq, ?_, hdiv128, ?_⟩
  · unfold ge_bytes field_fe_relax_cast
    dsimp only [xP, yP, ziP] at hinv hmulx hmuly htb hx0_7 hz0 hz1 hz2
    rw [show Int64.ofInt ((31 : Nat) : Int) = (31 : I64) by decide] at hwb
    have hlt32 : ((32 : I64) < (32 : I64)) = false := by decide
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt32,
      pure_bind_eq, ha0, ha1, ha2, hinv, hmulx, hmuly, htb, hx0_7, hsh_ok, hasgn_eq, hhold,
      hwb, hz0, hz1, hz2, hf2, hf1, hf0, bind_ok_eq]; rfl
  · intro k hk
    by_cases h02 : ∃ j : Nat, j < 3 ∧ k = stackBase + j
    · rcases h02 with ⟨j, hj, rfl⟩; rw [hsf14 j (by omega), hsf j (by omega)]
    · have hall : ∀ j : Nat, j < 3 → k ≠ stackBase + j := fun j hj e => h02 ⟨j, hj, e⟩
      rw [hfr_8_14 k (hall 0 (by decide)) (hall 1 (by decide)) (hall 2 (by decide)),
          fwb k hk, ftb k hk, hfr_06 k (hall 0 (by decide)) (hall 1 (by decide)) (hall 2 (by decide))]
  · rw [hmask_eq, hevY, hy_eq]
  · intro hval hxlt
    have hxe : eval51 x0 x1 x2 x3 x4 = (P.X * P.Z ^ (p25519 - 2)) % p25519 := by
      rw [← hx_eq, Nat.mod_eq_of_lt hxlt]
    refine ⟨Nat.mod_lt _ p25519_pos, Nat.mod_lt _ p25519_pos, ?_, by rw [hmask_eq, hevY, hy_eq], ?_⟩
    · have hzm : (P.Z ^ (p25519 - 2) * P.Z) % p25519 = 1 := by
        rw [mod_mul_congr hzi_pow.symm rfl]; exact hzi_mul
      exact onEdwardsCurve_of_validExtPt hval hzm
    · rw [hdiv128, ← eval51_mod2_eq_limb0_mod2 x0 x1 x2 x3 x4, hxe]

theorem ge_set_bytes_spec (h : SepHeap) (stackBase : AllocId) (ge : Group_Element) (b : Ptr)
    (P0 : ExtPt) (bs : Fin 32 → U8)
    (hsf : stackFresh h stackBase 12)
    (hge : geAlloc h ge) (hP0 : geAt h ge P0)
    (hb : bytes32Alloc h b) (hbs : bytes32At h b bs)
    (_hdisj : geDisjointFrom ge (fun k => k = b.alloc)) :
    ∃ ret h', ge_set_bytes h stackBase ge (b, (32 : I64)) = .ok (ret, h') ∧
      geAlloc h' ge ∧
      stackFresh h' stackBase 12 ∧
      (∀ k, ¬ geAllocMem ge k → h' k = h k) ∧
      (ret = true →
        ∃ x y : Nat, rfc8032Encodes bs x y ∧
          ∃ P : ExtPt, geAt h' ge P ∧
            extModEq P { X := x, Y := y, Z := 1, T := (x * y) % p25519 } ∧
            ValidExtPt P ∧
            (let Y := evalBytes32 (maskTopBit32 bs)
             let U := modSubP (Y * Y % p25519) 1
             let V := (ed25519D * (Y * Y % p25519) + 1) % p25519
             let rInit := (U * ((U * V) ^ (2 ^ 252 - 3))) % p25519
             let chk := (rInit * rInit * V) % p25519
             (chk + U) % p25519 ≠ 0 → (chk + U * feSqrtM1Val) % p25519 ≠ 0 →
               rInit % 2 = 0 → (bs ⟨31, by decide⟩).toNat / 128 = 0 → x = rInit)) ∧
      (ret = false → geAt h' ge P0) ∧
      (let Y := evalBytes32 (maskTopBit32 bs)
       let U := modSubP (Y * Y % p25519) 1
       let V := (ed25519D * (Y * Y % p25519) + 1) % p25519
       let rInit := (U * ((U * V) ^ (2 ^ 252 - 3))) % p25519
       let chk := (rInit * rInit * V) % p25519
       ret = true ↔
         (Y < p25519 ∧
          (chk = U % p25519 ∨ (chk + U) % p25519 = 0) ∧
          (U % p25519 = 0 → (bs ⟨31, by decide⟩).toNat / 128 = 0))) := by
  have hne_ge : ∀ j : Nat, j < 12 → ¬ geAllocMem ge (stackBase + j) := fun j hj => geAlloc_ne_of_none hge (hsf j hj)
  have hne_b : ∀ j : Nat, j < 12 → b.alloc ≠ stackBase + j := fun j hj e => by
    rcases hb with ⟨_, blk, hl, _⟩; rw [e, hsf j hj] at hl; cases hl
  -- Allocate FE_D at stackBase + 0
  obtain ⟨h0, hro, hroAlloc, hroAt, fro⟩ := allocConstU64Arr_5_spec (h := h) (id := stackBase + 0)
    (929955233495203 : U64) (466365720129213 : U64) (1662059464998953 : U64)
    (2033849074728123 : U64) (1442794654840575 : U64) (hsf 0 (by decide))
  let roD : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  have hroLB : LooseBound (929955233495203 : U64) (466365720129213 : U64)
      (1662059464998953 : U64) (2033849074728123 : U64) (1442794654840575 : U64) :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hroVal : eval51 (929955233495203 : U64) (466365720129213 : U64) (1662059464998953 : U64)
      (2033849074728123 : U64) (1442794654840575 : U64) = ed25519D := by decide
  -- Allocate tmp at stackBase + 1..4
  have hsf0_4 : stackFresh h0 (stackBase + 1) 4 := fun j hj => by
    rw [Nat.add_assoc, fro _ (slot_ne (by omega))]; exact hsf (1 + j) (by omega)
  obtain ⟨h1, h2, h3, h4, ha1, ha2, ha3, ha4, htmpAlloc4', fa14⟩ := alloc_ge_stack hsf0_4
  let tmp : Group_Element :=
    { x := { alloc := stackBase + 1, offset := (0 : I64) },
      y := { alloc := stackBase + 2, offset := (0 : I64) },
      z := { alloc := stackBase + 3, offset := (0 : I64) },
      t := { alloc := stackBase + 4, offset := (0 : I64) } }
  have htmpAlloc4 : geAlloc h4 tmp := by simpa only [tmp, Nat.add_assoc] using htmpAlloc4'
  have hfr_04 : ∀ k, (∀ j : Nat, j < 5 → k ≠ stackBase + j) → h4 k = h k := fun k hk => by
    rw [fa14 k (fun j hj => by rw [Nat.add_assoc]; exact hk (1 + j) (by omega)), fro k (hk 0 (by decide))]
  -- tmp.z = 1; tmp.y = fe_from_bytes(b)
  obtain ⟨h5, hfe1, htz5, f5, htzAt5, htzTB5, htzVal5⟩ := field_fe_one_spec h4 tmp.z htmpAlloc4.2.2.2.1
  have hsf5_1 : stackFresh h5 (stackBase + 5) 1 := fun j hj => by
    rw [Nat.add_assoc, f5 _ (slot_ne (by omega)), hfr_04 _ (fun m hm => slot_ne (by omega))]
    exact hsf (5 + j) (by omega)
  obtain ⟨h6, hfb, hty6, hsf6_1, f6, y0, y1, y2, y3, y4, htyAt6, htyTB6, htyVal6⟩ :=
    field_fe_from_bytes_spec h5 (stackBase + 5) tmp.y b bs hsf5_1
      (feAlloc_of_frame htmpAlloc4.2.2.1 (f5 _ (slot_ne (by decide))))
      (bytes32Alloc_of_frame hb ((f5 _ (hne_b 3 (by decide))).trans (hfr_04 _ (fun j hj => hne_b j (by omega)))))
      (bytes32At_of_frame hbs ((f5 _ (hne_b 3 (by decide))).trans (hfr_04 _ (fun j hj => hne_b j (by omega)))))
  -- fe_tmp (= tmp.t) = y^2; tmp.x = y^2 - 1; fe_tmp = y^2 * d; fe_tmp = fe_tmp + 1
  obtain ⟨h7, hsq, htt7, f7, y2_0, y2_1, y2_2, y2_3, y2_4, hy2At7, hy2TB7, hy2Val7⟩ :=
    field_fe_carry_square_spec h6 tmp.t tmp.y y0 y1 y2 y3 y4
      (feAlloc_of_frame htmpAlloc4.2.2.2.2 ((f6 _ (slot_ne (by decide))).trans (f5 _ (slot_ne (by decide)))))
      htyAt6 (tight_to_loose htyTB6)
  have htzAt7 := feAt_of_frame htzAt5 ((f7 _ (slot_ne (by decide))).trans (f6 _ (slot_ne (by decide))))
  obtain ⟨h8, hsub, htx8, f8, Uv, ⟨u0, u1, u2, u3, u4, huAt8, huTB8, hUv_eq⟩, hUV8⟩ :=
    field_fe_carry_sub_spec h7 tmp.x tmp.t tmp.z (eval51 y2_0 y2_1 y2_2 y2_3 y2_4) 1
      (feAlloc_of_frame htmpAlloc4.2.1 ((f7 _ (slot_ne (by decide))).trans ((f6 _ (slot_ne (by decide))).trans (f5 _ (slot_ne (by decide))))))
      ⟨y2_0, y2_1, y2_2, y2_3, y2_4, hy2At7, hy2TB7, rfl⟩ ⟨1, 0, 0, 0, 0, htzAt7, htzTB5, htzVal5⟩
  have hfr_48 : ∀ k, k ≠ stackBase + 1 → k ≠ stackBase + 2 → k ≠ stackBase + 3 → k ≠ stackBase + 4 → h8 k = h4 k :=
    fun k h1' h2' h3' h4' => by rw [f8 k h1', f7 k h4', f6 k h2', f5 k h3']
  have hroAt8 := feAt_of_frame hroAt ((hfr_48 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans
    (fa14 _ (fun j hj => by rw [Nat.add_assoc]; exact slot_ne (by omega))))
  obtain ⟨h9, hmd, htt9, f9, dy0, dy1, dy2, dy3, dy4, hdyAt9, hdyTB9, hdyVal9⟩ :=
    field_fe_carry_mul_spec h8 tmp.t tmp.t roD y2_0 y2_1 y2_2 y2_3 y2_4
      (929955233495203 : U64) (466365720129213 : U64) (1662059464998953 : U64)
      (2033849074728123 : U64) (1442794654840575 : U64)
      (feAlloc_of_frame htt7 (f8 _ (slot_ne (by decide))))
      (feAt_of_frame hy2At7 (f8 _ (slot_ne (by decide)))) hroAt8 (tight_to_loose hy2TB7) hroLB
  obtain ⟨h10, hadd, htt10, f10, Vv, ⟨v0, v1, v2, v3, v4, hvAt10, hvTB10, hVv_eq⟩, hVV10⟩ :=
    field_fe_carry_add_spec h9 tmp.t tmp.t tmp.z (eval51 dy0 dy1 dy2 dy3 dy4) 1 htt9
      ⟨dy0, dy1, dy2, dy3, dy4, hdyAt9, hdyTB9, rfl⟩
      ⟨1, 0, 0, 0, 0, feAt_of_frame htzAt7 ((f9 _ (slot_ne (by decide))).trans (f8 _ (slot_ne (by decide)))), htzTB5, htzVal5⟩
  have hfr_0_10 : ∀ k, (∀ j : Nat, j < 5 → k ≠ stackBase + j) → h10 k = h k := fun k hk => by
    rw [f10 k (hk 4 (by decide)), f9 k (hk 4 (by decide)),
        hfr_48 k (hk 1 (by decide)) (hk 2 (by decide)) (hk 3 (by decide)) (hk 4 (by decide)), hfr_04 k hk]
  -- is_square := fe_carry_sqrt_ratio_m1(&tmp.x, &tmp.x, &tmp.t)
  have hsf10_7 : stackFresh h10 (stackBase + 5) 7 := fun j hj => by
    rw [Nat.add_assoc, hfr_0_10 _ (fun m hm => slot_ne (by omega))]; exact hsf (5 + j) (by omega)
  have htx10 := feAlloc_of_frame htx8 ((f10 _ (slot_ne (by decide))).trans (f9 _ (slot_ne (by decide))))
  have huAt10 := feAt_of_frame huAt8 ((f10 _ (slot_ne (by decide))).trans (f9 _ (slot_ne (by decide))))
  obtain ⟨is_sq, h11, hsqrt, htx11, hsf11_7, f11, his_sq01, r0, r1, r2, r3, r4, hrAt11, hrTB11, hsq_iff, hsq_ok, hrEven11, hrZero11, hrId11⟩ :=
    field_fe_carry_sqrt_ratio_m1_spec h10 (stackBase + 5) tmp.x tmp.x tmp.t u0 u1 u2 u3 u4 v0 v1 v2 v3 v4
      hsf10_7 htx10 huAt10 hvAt10 (tight_to_loose huTB8) (tight_to_loose hvTB10)
  have hfr_0_11 : ∀ k, (∀ j : Nat, j < 5 → k ≠ stackBase + j) → h11 k = h k := fun k hk => by
    rw [f11 k (hk 1 (by decide)), hfr_0_10 k hk]
  -- Relate U_raw := eval51 u0..u4 and V_raw := eval51 v0..v4 to Y := evalBytes32 (maskTopBit32 bs)
  let Y := evalBytes32 (maskTopBit32 bs)
  let U := modSubP (Y * Y % p25519) 1
  let V := (ed25519D * (Y * Y % p25519) + 1) % p25519
  let rInit := (U * ((U * V) ^ (2 ^ 252 - 3))) % p25519
  let chk := (rInit * rInit * V) % p25519
  have hU_mod : eval51 u0 u1 u2 u3 u4 % p25519 = U % p25519 := by
    rw [← hUv_eq] at hUV8; rw [htyVal6] at hy2Val7
    rw [hUV8, modSubP_congr (hy2Val7.trans (Nat.mod_mod _ _).symm) rfl, modSubP_mod]
  have hV_mod : eval51 v0 v1 v2 v3 v4 % p25519 = V % p25519 := by
    rw [← hVv_eq] at hVV10; rw [hroVal] at hdyVal9; rw [htyVal6] at hy2Val7
    rw [hVV10, mod_add_congr hdyVal9 rfl, Nat.mul_comm (eval51 y2_0 _ _ _ _),
        mod_add_congr (mod_mul_congr rfl (hy2Val7.trans (Nat.mod_mod _ _).symm)) rfl, Nat.mod_mod]
  have hrInit_eq : (eval51 u0 u1 u2 u3 u4 * ((eval51 u0 u1 u2 u3 u4 * eval51 v0 v1 v2 v3 v4) ^ (2 ^ 252 - 3))) % p25519 = rInit := by
    dsimp only [rInit]
    rw [Nat.mul_mod, hU_mod, Nat.pow_mod, mod_mul_congr hU_mod hV_mod, ← Nat.pow_mod, ← Nat.mul_mod]
  have hchk_eq : (((eval51 u0 u1 u2 u3 u4 * ((eval51 u0 u1 u2 u3 u4 * eval51 v0 v1 v2 v3 v4) ^ (2 ^ 252 - 3))) % p25519) *
      ((eval51 u0 u1 u2 u3 u4 * ((eval51 u0 u1 u2 u3 u4 * eval51 v0 v1 v2 v3 v4) ^ (2 ^ 252 - 3))) % p25519) *
      eval51 v0 v1 v2 v3 v4) % p25519 = chk := by
    rw [hrInit_eq]; dsimp only [chk]
    rw [mod_mul_congr rfl hV_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have hsq_iff' : is_sq = (1 : I64) ↔ (chk = U % p25519 ∨ (chk + U) % p25519 = 0) := by
    rw [hsq_iff, hchk_eq, hU_mod, Nat.add_mod chk (eval51 u0 _ _ _ _), hU_mod, ← Nat.add_mod]
  -- Useful allocation facts at h11
  have htmpAlloc11 : geAlloc h11 tmp :=
    ⟨htmpAlloc4.1, htx11,
     feAlloc_of_frame hty6 ((f11 _ (slot_ne (by decide))).trans ((f10 _ (slot_ne (by decide))).trans ((f9 _ (slot_ne (by decide))).trans ((f8 _ (slot_ne (by decide))).trans (f7 _ (slot_ne (by decide))))))),
     feAlloc_of_frame htz5 ((f11 _ (slot_ne (by decide))).trans ((f10 _ (slot_ne (by decide))).trans ((f9 _ (slot_ne (by decide))).trans ((f8 _ (slot_ne (by decide))).trans ((f7 _ (slot_ne (by decide))).trans (f6 _ (slot_ne (by decide)))))))),
     feAlloc_of_frame htt10 (f11 _ (slot_ne (by decide)))⟩
  have hroAlloc11 := feAlloc_of_frame hroAlloc ((f11 _ (slot_ne (by decide))).trans ((f10 _ (slot_ne (by decide))).trans ((f9 _ (slot_ne (by decide))).trans ((hfr_48 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans (fa14 _ (fun j hj => by rw [Nat.add_assoc]; exact slot_ne (by omega)))))))
  -- Split on is_sq = 0 vs is_sq = 1
  rcases his_sq01 with his0 | his1
  · -- Early return: is_square == 0 -> ge_clear(&tmp), free 4..0, return false
    obtain ⟨h12, hclr, htmpAlloc12, f12⟩ := ge_clear_spec h11 tmp htmpAlloc11
    have htmpAlloc12' : geAlloc h12 ({ x := { alloc := (stackBase + 1) + 0, offset := 0 },
                                       y := { alloc := (stackBase + 1) + 1, offset := 0 },
                                       z := { alloc := (stackBase + 1) + 2, offset := 0 },
                                       t := { alloc := (stackBase + 1) + 3, offset := 0 } } : Group_Element) := by
      simpa only [tmp, Nat.add_assoc] using htmpAlloc12
    obtain ⟨h13, h14, h15, h16, hf4, hf3, hf2, hf1, hsf16_4, ffr14⟩ := free_ge_stack htmpAlloc12'
    have hro16 := feAlloc_of_frame hroAlloc11 ((ffr14 _ (fun j hj => by rw [Nat.add_assoc]; exact slot_ne (by omega))).trans
      (f12 _ (by rintro (e | e | e | e) <;> exact slot_ne (by decide) e)))
    obtain ⟨h17, hf0, hn0, ff0⟩ := freeBlock_spec (h := h16) (id := stackBase + 0) (let ⟨_, blk, hl, _⟩ := hro16; ⟨blk, hl⟩)
    have h17_eq : ∀ k, h17 k = h k := by
      intro k
      by_cases hk0 : k = stackBase + 0
      · rw [hk0, hn0, hsf 0 (by decide)]
      · by_cases hk14 : ∃ j : Nat, j < 4 ∧ k = stackBase + 1 + j
        · rcases hk14 with ⟨j, hj, rfl⟩
          rw [ff0 _ (by rw [Nat.add_assoc]; exact slot_ne (by omega)), hsf16_4 j hj, Nat.add_assoc, hsf (1 + j) (by omega)]
        · have hall14 : ∀ j : Nat, j < 4 → k ≠ stackBase + 1 + j := fun j hj e => hk14 ⟨j, hj, e⟩
          have hall5 : ∀ j : Nat, j < 5 → k ≠ stackBase + j := fun j hj e => by
            cases j with
            | zero => exact hk0 e
            | succ m => exact hall14 m (by omega) (by rw [Nat.add_assoc, show 1 + m = m + 1 by omega]; exact e)
          have hnt : ¬ geAllocMem tmp k := by
            rintro (e | e | e | e)
            · exact hall5 1 (by decide) e
            · exact hall5 2 (by decide) e
            · exact hall5 3 (by decide) e
            · exact hall5 4 (by decide) e
          rw [ff0 k hk0, ffr14 k hall14, f12 k hnt, hfr_0_11 k hall5]
    have hnot_sq : ¬ (chk = U % p25519 ∨ (chk + U) % p25519 = 0) := by
      intro hc; have h1' := hsq_iff'.mpr hc; rw [his0] at h1'; exact absurd h1' (by decide)
    refine ⟨false, h17, ?_, geAlloc_of_frame hge (fun k _ => h17_eq k),
      stackFresh_of_frame hsf (fun _ _ => h17_eq _), fun k _ => h17_eq k,
      fun hc => Bool.noConfusion hc, fun _ => geAt_of_frame hP0 (fun k _ => h17_eq k), ?_⟩
    · unfold ge_set_bytes field_fe_relax_cast
      dsimp only [roD, tmp] at hfe1 hfb hsq hsub hmd hadd hsqrt hclr
      simp only [Nat.add_assoc] at ha1 ha2 ha3 ha4 hf4 hf3 hf2 hf1
      have hlt32 : ((32 : I64) < (32 : I64)) = false := by decide
      simp only [hro, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt32,
        ha1, ha2, ha3, ha4, hfe1, hfb, hsq, hsub, hmd, hadd, hsqrt, his0, hclr,
        hf4, hf3, hf2, hf1, hf0, pure_bind_eq, bind_ok_eq]; rfl
    · constructor
      · intro hc; exact Bool.noConfusion hc
      · rintro ⟨_, hsqc, _⟩; exact False.elim (hnot_sq hsqc)
  · -- Main path: is_square == 1
    have hsq_true : chk = U % p25519 ∨ (chk + U) % p25519 = 0 := hsq_iff'.mp his1
    have hrx_sq : (eval51 r0 r1 r2 r3 r4 * eval51 r0 r1 r2 r3 r4 * V) % p25519 = U % p25519 := by
      have h1' := hsq_ok his1
      rw [hU_mod] at h1'
      rw [Nat.mul_mod, ← hV_mod, ← Nat.mul_mod]; exact h1'
    have hlt32_0 : ((32 : I64) < (0 : I64)) = false := by decide
    have h32nat : (32 : I64).toInt.toNat = 32 := by decide
    have hrb31 : readArrByte h11 b 32 (31 : I64) = .ok (bs ⟨31, by decide⟩) := by
      rw [readArrByte_of_frame (hfr_0_11 _ (fun j hj => hne_b j (by omega)))]
      exact hbs ⟨31, by decide⟩
    have hshr_ok : u8Shr (bs ⟨31, by decide⟩) (7 : U8) = .ok (bs ⟨31, by decide⟩ >>> (7 : U8)) := by
      unfold u8Shr; rw [ite_eq_right (fun h => absurd h (by decide))]
    let signBit8 : U8 := bs ⟨31, by decide⟩ >>> (7 : U8)
    let signBit : I64 := u8ToI64 signBit8
    have hsb_nat : signBit8.toNat = (bs ⟨31, by decide⟩).toNat / 128 := by
      dsimp only [signBit8]; rw [UInt8.toNat_shiftRight, show (7 : U8).toNat % 8 = 7 by decide, Nat.shiftRight_eq_div_pow]
    have hsb_or : signBit = (0 : I64) ∨ signBit = (1 : I64) := by
      have hlt := (bs ⟨31, by decide⟩).toNat_lt
      have h01 : signBit8.toNat = 0 ∨ signBit8.toNat = 1 := by omega
      rcases h01 with h0 | h1'
      · left; have : signBit8 = (0 : U8) := UInt8.toNat_inj.mp h0; dsimp only [signBit]; rw [this]; decide
      · right; have : signBit8 = (1 : U8) := UInt8.toNat_inj.mp h1'; dsimp only [signBit]; rw [this]; decide
    -- tmp.x = cond_negate(tmp.x, signBit)
    have hsf11_1 : stackFresh h11 (stackBase + 5) 1 := fun j hj => hsf11_7 j (by omega)
    obtain ⟨h12, hcneg, htx12, hsf12_1, f12, x0, x1, x2, x3, x4, hxAt12, hxTB12, hxNeg12⟩ :=
      field_fe_cond_negate_spec h11 (stackBase + 5) tmp.x tmp.x signBit r0 r1 r2 r3 r4 hsf11_1 htx11 hrAt11 hrTB11 hsb_or
    -- tmp.t = tmp.x * tmp.y
    have htyAt12 := feAt_of_frame htyAt6 ((f12 _ (slot_ne (by decide))).trans ((f11 _ (slot_ne (by decide))).trans ((f10 _ (slot_ne (by decide))).trans ((f9 _ (slot_ne (by decide))).trans ((f8 _ (slot_ne (by decide))).trans (f7 _ (slot_ne (by decide))))))))
    have htt12 := feAlloc_of_frame htt10 ((f12 _ (slot_ne (by decide))).trans (f11 _ (slot_ne (by decide))))
    obtain ⟨h13, hmt, htt13, f13, t0, t1, t2, t3, t4, htAt13, htTB13, htVal13⟩ :=
      field_fe_carry_mul_spec h12 tmp.t tmp.x tmp.y x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 htt12 hxAt12 htyAt12 (tight_to_loose hxTB12) (tight_to_loose htyTB6)
    -- Alloc buf at stackBase + 5
    have hfr_11_13 : ∀ k, k ≠ stackBase + 1 → k ≠ stackBase + 4 → h13 k = h11 k := fun k h1' h4' => by
      rw [f13 k h4', f12 k h1']
    obtain ⟨h14, habuf, ⟨bbuf, hlbuf, hszbuf⟩, fbuf⟩ := allocBlock_spec (h := h13) (id := stackBase + 5) (sz := 32)
      (by rw [hfr_11_13 _ (slot_ne (by decide)) (slot_ne (by decide))]; exact hsf11_7 0 (by decide))
    let bufP : Ptr := { alloc := stackBase + 5, offset := (0 : I64) }
    have hbufA14 : bytes32Alloc h14 bufP := ⟨rfl, bbuf, hlbuf, by omega⟩
    -- fe_to_bytes(buf, tmp.y)
    obtain ⟨h15, htb, hbufA15, ftb, bsY, hbsY15, hevY, hltY⟩ :=
      field_fe_to_bytes_spec h14 bufP tmp.y y0 y1 y2 y3 y4 hbufA14
        (feAt_of_frame htyAt12 ((fbuf _ (slot_ne (by decide))).trans (f13 _ (slot_ne (by decide))))) htyTB6
    -- neg := fe_is_negative(tmp.x) at stackBase + 6
    have hsf15_1 : stackFresh h15 (stackBase + 6) 1 := fun j hj => by
      have hj0 : j = 0 := Nat.lt_one_iff.mp hj; rw [hj0, Nat.add_zero]
      rw [ftb _ (slot_ne (by decide)), fbuf _ (slot_ne (by decide)),
          hfr_11_13 _ (slot_ne (by decide)) (slot_ne (by decide))]
      exact hsf11_7 1 (by decide)
    have hxAt15 := feAt_of_frame hxAt12 ((ftb _ (slot_ne (by decide))).trans ((fbuf _ (slot_ne (by decide))).trans (f13 _ (slot_ne (by decide)))))
    obtain ⟨negI, h16, hneg, fneg, hneg_eq⟩ :=
      field_fe_is_negative_spec h15 (stackBase + 6) tmp.x x0 x1 x2 x3 x4 hsf15_1 hxAt15 hxTB12
    let neg8 : U8 := i64ToU8 negI
    have hneg_or : neg8 = (0 : U8) ∨ neg8 = (1 : U8) := by
      dsimp only [neg8]; rw [hneg_eq]; split
      · left; decide
      · right; decide
    have hneg_nat : neg8.toNat = (eval51 x0 x1 x2 x3 x4 % p25519) % 2 := by
      dsimp only [neg8]; rw [hneg_eq]
      by_cases he : (eval51 x0 x1 x2 x3 x4 % p25519) % 2 = 0
      · simp only [he, ↓reduceIte]; decide
      · simp only [he, ↓reduceIte]
        have h1' : (eval51 x0 x1 x2 x3 x4 % p25519) % 2 = 1 := by omega
        rw [h1']; decide
    have hshl7 : u8Shl neg8 (7 : U8) = .ok (neg8 <<< (7 : U8)) := by
      unfold u8Shl; rw [ite_eq_right (fun h => absurd h (by decide))]
    have hbufA16 := bytes32Alloc_of_frame hbufA15 (fneg _)
    have hbsY16 := bytes32At_of_frame hbsY15 (fneg _)
    have hhold : readArrByte h16 bufP 32 (31 : I64) = .ok (bsY ⟨31, by decide⟩) := hbsY16 ⟨31, by decide⟩
    obtain ⟨h17, hwb, hbufA17, hbsBuf17, fwb⟩ :=
      writeArrByte_32_step hbufA16 hbsY16 (j := 31) (v := bsY ⟨31, by decide⟩ ||| (neg8 <<< (7 : U8))) (by decide)
    -- compareBytesCT(b, buf, 32)
    have hfr_0_17 : ∀ k, (∀ j : Nat, j < 6 → k ≠ stackBase + j) → h17 k = h k := fun k hk => by
      rw [fwb k (hk 5 (by decide)), fneg k, ftb k (hk 5 (by decide)), fbuf k (hk 5 (by decide)),
          hfr_11_13 k (hk 1 (by decide)) (hk 4 (by decide)), hfr_0_11 k (fun j hj => hk j (by omega))]
    have hbA17 := bytes32Alloc_of_frame hb (hfr_0_17 _ (fun j hj => hne_b j (by omega)))
    have hbs17 := bytes32At_of_frame hbs (hfr_0_17 _ (fun j hj => hne_b j (by omega)))
    let bsBuf : Fin 32 → U8 := fun i => if i.val = 31 then bsY ⟨31, by decide⟩ ||| (neg8 <<< (7 : U8)) else bsY i
    have hcmp := compareBytesCT_32_spec hbA17 hbufA17 hbs17 hbsBuf17
    let is_canon : I64 := if (∀ i : Fin 32, bs i = bsBuf i) then (1 : I64) else (0 : I64)
    have hcanon01 : is_canon = (0 : I64) ∨ is_canon = (1 : I64) :=
      ite_i64_01 (∀ i : Fin 32, bs i = bsBuf i)
    -- ge_cond_assign(ge, tmp, is_canonical)
    have hge17 := geAlloc_of_frame hge fun k hk => hfr_0_17 k fun j hj e => hne_ge j (by omega) (e ▸ hk)
    have hP0_17 := geAt_of_frame hP0 fun k hk => hfr_0_17 k fun j hj e => hne_ge j (by omega) (e ▸ hk)
    let Ptmp : ExtPt := { X := eval51 x0 x1 x2 x3 x4, Y := Y, Z := 1, T := eval51 t0 t1 t2 t3 t4 }
    have htmpAt17 : geAt h17 tmp Ptmp :=
      ⟨⟨x0, x1, x2, x3, x4, feAt_of_frame hxAt15 ((fwb _ (slot_ne (by decide))).trans (fneg _)), hxTB12, rfl⟩,
       ⟨y0, y1, y2, y3, y4, feAt_of_frame htyAt12 ((fwb _ (slot_ne (by decide))).trans ((fneg _).trans ((ftb _ (slot_ne (by decide))).trans ((fbuf _ (slot_ne (by decide))).trans (f13 _ (slot_ne (by decide))))))), htyTB6, htyVal6⟩,
       ⟨1, 0, 0, 0, 0, feAt_of_frame htzAt7 ((fwb _ (slot_ne (by decide))).trans ((fneg _).trans ((ftb _ (slot_ne (by decide))).trans ((fbuf _ (slot_ne (by decide))).trans ((f13 _ (slot_ne (by decide))).trans ((f12 _ (slot_ne (by decide))).trans ((f11 _ (slot_ne (by decide))).trans ((f10 _ (slot_ne (by decide))).trans ((f9 _ (slot_ne (by decide))).trans (f8 _ (slot_ne (by decide)))))))))))), htzTB5, htzVal5⟩,
       ⟨t0, t1, t2, t3, t4, feAt_of_frame htAt13 ((fwb _ (slot_ne (by decide))).trans ((fneg _).trans ((ftb _ (slot_ne (by decide))).trans (fbuf _ (slot_ne (by decide)))))), htTB13, rfl⟩⟩
    have hge_ntmp : geDisjointFrom ge (geAllocMem tmp) :=
      geDisjointFrom_stack4 fun j hj => by rw [Nat.add_assoc]; exact hne_ge (1 + j) (by omega)
    obtain ⟨h18, hca, hge18, f18, hgeAt18⟩ :=
      ge_cond_assign_spec h17 ge tmp is_canon P0 Ptmp hge17 hP0_17 htmpAt17 (Or.inr hge_ntmp) hcanon01
    -- zeroBytes(buf), ge_clear(tmp), free 5..0
    obtain ⟨h19, hzbuf, ⟨bzbuf, hlzbuf, _⟩, fzbuf⟩ := zeroBytes_spec (p := bufP) (n := 32) rfl
      (bytes32Alloc_of_frame hbufA17 (f18 _ (hne_ge 5 (by decide)))).2
    have htmpA19 : geAlloc h19 tmp :=
      ⟨htmpAlloc4.1,
       feAlloc_of_frame htx12 ((fzbuf _ (slot_ne (by decide))).trans ((f18 _ (hne_ge 1 (by decide))).trans ((fwb _ (slot_ne (by decide))).trans ((fneg _).trans ((ftb _ (slot_ne (by decide))).trans ((fbuf _ (slot_ne (by decide))).trans (f13 _ (slot_ne (by decide))))))))),
       feAlloc_of_frame htmpAlloc11.2.2.1 ((fzbuf _ (slot_ne (by decide))).trans ((f18 _ (hne_ge 2 (by decide))).trans ((fwb _ (slot_ne (by decide))).trans ((fneg _).trans ((ftb _ (slot_ne (by decide))).trans ((fbuf _ (slot_ne (by decide))).trans (hfr_11_13 _ (slot_ne (by decide)) (slot_ne (by decide))))))))),
       feAlloc_of_frame htmpAlloc11.2.2.2.1 ((fzbuf _ (slot_ne (by decide))).trans ((f18 _ (hne_ge 3 (by decide))).trans ((fwb _ (slot_ne (by decide))).trans ((fneg _).trans ((ftb _ (slot_ne (by decide))).trans ((fbuf _ (slot_ne (by decide))).trans (hfr_11_13 _ (slot_ne (by decide)) (slot_ne (by decide))))))))),
       feAlloc_of_frame htt13 ((fzbuf _ (slot_ne (by decide))).trans ((f18 _ (hne_ge 4 (by decide))).trans ((fwb _ (slot_ne (by decide))).trans ((fneg _).trans ((ftb _ (slot_ne (by decide))).trans (fbuf _ (slot_ne (by decide))))))))⟩
    obtain ⟨h20, hclr, htmpA20, f20⟩ := ge_clear_spec h19 tmp htmpA19
    obtain ⟨h21, hf5, hn5, ff5⟩ := freeBlock_spec (h := h20) (id := stackBase + 5)
      ⟨bzbuf, by rw [f20 _ (by rintro (e | e | e | e) <;> exact slot_ne (by decide) e)]; exact hlzbuf⟩
    have htmpA21' : geAlloc h21 ({ x := { alloc := (stackBase + 1) + 0, offset := 0 },
                                    y := { alloc := (stackBase + 1) + 1, offset := 0 },
                                    z := { alloc := (stackBase + 1) + 2, offset := 0 },
                                    t := { alloc := (stackBase + 1) + 3, offset := 0 } } : Group_Element) := by
      have h' := geAlloc_of_frame htmpA20 fun k hk => ff5 k fun e => by
        rcases hk with rfl | rfl | rfl | rfl <;> exact slot_ne (by decide) e
      simpa only [tmp, Nat.add_assoc] using h'
    obtain ⟨h22, h23, h24, h25, hf4, hf3, hf2, hf1, hsf25_4, ffr14⟩ := free_ge_stack htmpA21'
    have hro25 := feAlloc_of_frame hroAlloc11 ((ffr14 _ (fun j hj => by rw [Nat.add_assoc]; exact slot_ne (by omega))).trans
      ((ff5 _ (slot_ne (by decide))).trans ((f20 _ (by rintro (e | e | e | e) <;> exact slot_ne (by decide) e)).trans
      ((fzbuf _ (slot_ne (by decide))).trans ((f18 _ (hne_ge 0 (by decide))).trans ((fwb _ (slot_ne (by decide))).trans
      ((fneg _).trans ((ftb _ (slot_ne (by decide))).trans ((fbuf _ (slot_ne (by decide))).trans (hfr_11_13 _ (slot_ne (by decide)) (slot_ne (by decide))))))))))))
    obtain ⟨h26, hf0, hn0, ff0⟩ := freeBlock_spec (h := h25) (id := stackBase + 0) (let ⟨_, blk, hl, _⟩ := hro25; ⟨blk, hl⟩)
    have hfr_18_26 : ∀ k, (∀ j : Nat, j < 6 → k ≠ stackBase + j) → h26 k = h18 k := fun k hk => by
      have hnt : ¬ geAllocMem tmp k := by
        rintro (e | e | e | e)
        · exact hk 1 (by decide) e
        · exact hk 2 (by decide) e
        · exact hk 3 (by decide) e
        · exact hk 4 (by decide) e
      rw [ff0 k (hk 0 (by decide)), ffr14 k (fun j hj => by rw [Nat.add_assoc]; exact hk (1 + j) (by omega)),
          ff5 k (hk 5 (by decide)), f20 k hnt, fzbuf k (hk 5 (by decide))]
    have hsf26 : stackFresh h26 stackBase 12 := by
      intro j hj
      by_cases hlt6 : j < 6
      · have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hn0
        · rw [ff0 _ (slot_ne (by decide))]; exact hsf25_4 0 (by decide)
        · rw [ff0 _ (slot_ne (by decide))]; exact hsf25_4 1 (by decide)
        · rw [ff0 _ (slot_ne (by decide))]; exact hsf25_4 2 (by decide)
        · rw [ff0 _ (slot_ne (by decide))]; exact hsf25_4 3 (by decide)
        · rw [ff0 _ (slot_ne (by decide)), ffr14 _ (fun m hm => by rw [Nat.add_assoc]; exact slot_ne (by omega))]; exact hn5
      · rw [hfr_18_26 _ (fun m hm => slot_ne (by omega)), f18 _ (hne_ge j hj), hfr_0_17 _ (fun m hm => slot_ne (by omega))]
        exact hsf j hj
    -- Algebraic properties on the main path
    have hx_sq : (eval51 x0 x1 x2 x3 x4 * eval51 x0 x1 x2 x3 x4) % p25519 =
        (eval51 r0 r1 r2 r3 r4 * eval51 r0 r1 r2 r3 r4) % p25519 := by
      rcases hsb_or with h0 | h1'
      · rw [h0] at hxNeg12; simp only [beq_self_eq_true, ↓reduceIte] at hxNeg12
        exact mod_mul_congr hxNeg12 hxNeg12
      · rw [h1'] at hxNeg12; simp only [show ((1 : I64) == (0 : I64)) = false by decide, Bool.false_eq_true, ↓reduceIte] at hxNeg12
        apply nat_mod_eq_of_int_mod_eq; apply int_mod_eq_of_sub_zero
        have hfac : ((eval51 x0 x1 x2 x3 x4 * eval51 x0 x1 x2 x3 x4 : Nat) : Int) -
            ((eval51 r0 r1 r2 r3 r4 * eval51 r0 r1 r2 r3 r4 : Nat) : Int) =
            ((eval51 x0 x1 x2 x3 x4 : Int) - (eval51 r0 r1 r2 r3 r4 : Int)) *
            ((eval51 x0 x1 x2 x3 x4 + eval51 r0 r1 r2 r3 r4 : Nat) : Int) := by
          simp only [Int.natCast_mul, Int.natCast_add]
          rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (eval51 r0 r1 r2 r3 r4 : Int) (eval51 x0 x1 x2 x3 x4 : Int)]
          omega
        rw [hfac, Int.mul_emod, ← Int.natCast_emod, hxNeg12]; simp
    have hx_curve : OnEdwardsCurve (eval51 x0 x1 x2 x3 x4 % p25519) (Y % p25519) := by
      unfold OnEdwardsCurve
      have hxv : (eval51 x0 x1 x2 x3 x4 * eval51 x0 x1 x2 x3 x4 * V) % p25519 = U % p25519 := by
        rw [Nat.mul_mod, hx_sq, ← Nat.mul_mod]; exact hrx_sq
      apply nat_mod_eq_of_int_mod_eq
      have hU_int : ((U : Nat) : Int) % (p25519 : Int) = ((Y : Int) * (Y : Int) - 1) % (p25519 : Int) := by
        dsimp only [U]; rw [modSubP_int, Int.natCast_one]; exact imod_sub (by rw [imod_natMod, Int.natCast_mul]) rfl
      have hV_int : ((V : Nat) : Int) % (p25519 : Int) = (1 + (ed25519D : Int) * ((Y : Int) * (Y : Int))) % (p25519 : Int) := by
        dsimp only [V]; rw [imod_natMod, Int.natCast_add, Int.natCast_mul, Int.natCast_one]
        exact (imod_add (imod_mul rfl (by rw [imod_natMod, Int.natCast_mul])) rfl).trans (congrArg (· % (p25519 : Int)) (Int.add_comm _ 1))
      have hmul_int : (((eval51 x0 x1 x2 x3 x4 : Int) * (eval51 x0 x1 x2 x3 x4 : Int)) *
          (1 + (ed25519D : Int) * ((Y : Int) * (Y : Int)))) % (p25519 : Int) =
          ((Y : Int) * (Y : Int) - 1) % (p25519 : Int) := by
        calc (((eval51 x0 x1 x2 x3 x4 : Int) * (eval51 x0 x1 x2 x3 x4 : Int)) *
              (1 + (ed25519D : Int) * ((Y : Int) * (Y : Int)))) % (p25519 : Int)
            = ((eval51 x0 x1 x2 x3 x4 * eval51 x0 x1 x2 x3 x4 * V : Nat) : Int) % (p25519 : Int) := by
              rw [Int.natCast_mul, Int.natCast_mul]; exact imod_mul rfl hV_int.symm
          _ = ((U : Nat) : Int) % (p25519 : Int) := by rw [← Int.natCast_emod, hxv, Int.natCast_emod]
          _ = ((Y : Int) * (Y : Int) - 1) % (p25519 : Int) := hU_int
      have hLHS : ((Y % p25519 * (Y % p25519) : Nat) : Int) % (p25519 : Int) = ((Y : Int) * (Y : Int)) % (p25519 : Int) := by
        rw [Int.natCast_mul]; exact imod_mul (imod_natMod Y) (imod_natMod Y)
      have hRHS : ((1 + eval51 x0 x1 x2 x3 x4 % p25519 * (eval51 x0 x1 x2 x3 x4 % p25519) +
            ed25519D * (eval51 x0 x1 x2 x3 x4 % p25519 * (eval51 x0 x1 x2 x3 x4 % p25519) % p25519) *
            (Y % p25519 * (Y % p25519) % p25519) : Nat) : Int) % (p25519 : Int) =
          (1 + ((eval51 x0 x1 x2 x3 x4 : Int) * (eval51 x0 x1 x2 x3 x4 : Int)) *
            (1 + (ed25519D : Int) * ((Y : Int) * (Y : Int)))) % (p25519 : Int) := by
        have hx2 : ((eval51 x0 x1 x2 x3 x4 % p25519 * (eval51 x0 x1 x2 x3 x4 % p25519) : Nat) : Int) % (p25519 : Int) =
            ((eval51 x0 x1 x2 x3 x4 : Int) * (eval51 x0 x1 x2 x3 x4 : Int)) % (p25519 : Int) := by
          rw [Int.natCast_mul]; exact imod_mul (imod_natMod _) (imod_natMod _)
        have hstep : ((1 + eval51 x0 x1 x2 x3 x4 % p25519 * (eval51 x0 x1 x2 x3 x4 % p25519) +
              ed25519D * (eval51 x0 x1 x2 x3 x4 % p25519 * (eval51 x0 x1 x2 x3 x4 % p25519) % p25519) *
              (Y % p25519 * (Y % p25519) % p25519) : Nat) : Int) % (p25519 : Int) =
            ((1 : Int) + ((eval51 x0 x1 x2 x3 x4 : Int) * (eval51 x0 x1 x2 x3 x4 : Int)) +
              ((ed25519D : Int) * ((eval51 x0 x1 x2 x3 x4 : Int) * (eval51 x0 x1 x2 x3 x4 : Int))) * ((Y : Int) * (Y : Int))) % (p25519 : Int) := by
          rw [Int.natCast_add, Int.natCast_add, Int.natCast_one]
          apply imod_add (imod_add rfl hx2)
          rw [Int.natCast_mul, Int.natCast_mul]
          exact imod_mul (imod_mul rfl ((imod_natMod _).trans hx2)) ((imod_natMod _).trans hLHS)
        rw [hstep]
        apply congrArg (· % (p25519 : Int))
        rw [Int.mul_add, Int.mul_one, Int.add_assoc, Int.mul_left_comm ((eval51 x0 x1 x2 x3 x4 : Int) * (eval51 x0 x1 x2 x3 x4 : Int)) (ed25519D : Int), Int.mul_assoc (ed25519D : Int)]
      rw [hLHS, hRHS, imod_add rfl hmul_int]
      exact congrArg (· % (p25519 : Int)) (by omega)
    -- Parity of x1 vs signBit
    have hparity : (eval51 x0 x1 x2 x3 x4 % p25519) % 2 = (bs ⟨31, by decide⟩).toNat / 128 ↔
        (U % p25519 = 0 → (bs ⟨31, by decide⟩).toNat / 128 = 0) := by
      have hU0_iff_r0 : U % p25519 = 0 ↔ eval51 r0 r1 r2 r3 r4 % p25519 = 0 := by
        constructor
        · intro hu0; exact hrZero11 (by rw [hU_mod, hu0])
        · intro hr0; rw [← hrx_sq, Nat.mul_mod, Nat.mul_mod (eval51 r0 _ _ _ _), hr0]; simp
      have hlt_b31 := (bs ⟨31, by decide⟩).toNat_lt
      have hp_odd : p25519 % 2 = 1 := by decide
      have hdiv_or : (bs ⟨31, by decide⟩).toNat / 128 = 0 ∨ (bs ⟨31, by decide⟩).toNat / 128 = 1 := by omega
      rcases hdiv_or with hdiv0 | hdiv1
      · have hsb0 : signBit = (0 : I64) := by
          have : signBit8 = (0 : U8) := UInt8.toNat_inj.mp (by rw [hsb_nat, hdiv0]; rfl)
          dsimp only [signBit]; rw [this]; decide
        rw [hsb0] at hxNeg12; simp only [beq_self_eq_true, ↓reduceIte] at hxNeg12
        rw [hxNeg12, hrEven11, hdiv0]; exact ⟨fun _ _ => rfl, fun _ => rfl⟩
      · have hsb1 : signBit = (1 : I64) := by
          have : signBit8 = (1 : U8) := UInt8.toNat_inj.mp (by rw [hsb_nat, hdiv1]; rfl)
          dsimp only [signBit]; rw [this]; decide
        rw [hsb1] at hxNeg12; simp only [show ((1 : I64) == (0 : I64)) = false by decide, Bool.false_eq_true, ↓reduceIte] at hxNeg12
        rw [hdiv1]
        by_cases hr0 : eval51 r0 r1 r2 r3 r4 % p25519 = 0
        · have hx0 : eval51 x0 x1 x2 x3 x4 % p25519 = 0 := by
            rw [Nat.add_mod, hr0, Nat.add_zero, Nat.mod_mod] at hxNeg12; exact hxNeg12
          rw [hx0, hU0_iff_r0.mpr hr0]
          exact ⟨fun h => absurd h (by decide), fun h => absurd (h rfl) (by decide)⟩
        · have hneU : U % p25519 ≠ 0 := fun h => hr0 (hU0_iff_r0.mp h)
          have hr_lt := Nat.mod_lt (eval51 r0 r1 r2 r3 r4) p25519_pos
          have hx_lt := Nat.mod_lt (eval51 x0 x1 x2 x3 x4) p25519_pos
          have hsum : (eval51 x0 x1 x2 x3 x4 % p25519 + eval51 r0 r1 r2 r3 r4 % p25519) % p25519 = 0 := by
            rw [← Nat.add_mod]; exact hxNeg12
          have hsum_eq : eval51 x0 x1 x2 x3 x4 % p25519 + eval51 r0 r1 r2 r3 r4 % p25519 = p25519 := by
            by_cases hlt : eval51 x0 x1 x2 x3 x4 % p25519 + eval51 r0 r1 r2 r3 r4 % p25519 < p25519
            · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
            · have h2 : eval51 x0 x1 x2 x3 x4 % p25519 + eval51 r0 r1 r2 r3 r4 % p25519 =
                  (eval51 x0 x1 x2 x3 x4 % p25519 + eval51 r0 r1 r2 r3 r4 % p25519 - p25519) + p25519 := by omega
              have h3 : (eval51 x0 x1 x2 x3 x4 % p25519 + eval51 r0 r1 r2 r3 r4 % p25519) % p25519 =
                  eval51 x0 x1 x2 x3 x4 % p25519 + eval51 r0 r1 r2 r3 r4 % p25519 - p25519 := by
                conv => lhs; rw [h2]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h3] at hsum; omega
          have hx_odd : (eval51 x0 x1 x2 x3 x4 % p25519) % 2 = 1 := by omega
          rw [hx_odd]
          exact ⟨fun _ hu0 => False.elim (hneU hu0), fun _ => rfl⟩
    -- Equivalence of canonical byte comparison with Y < p25519 ∧ parity match
    have hbY31_lt : (bsY ⟨31, by decide⟩).toNat < 128 := byte31_lt_128_of_evalBytes32_lt_p25519 hltY
    have hmask_buf : maskTopBit32 bsBuf = bsY := by
      funext i; unfold maskTopBit32; dsimp only [bsBuf]
      by_cases hi : i.val = 31
      · simp only [hi, ↓reduceIte]
        have hi' : i = ⟨31, by decide⟩ := Fin.ext hi
        rw [hi']; exact u8_or_shl7_and127 hbY31_lt hneg_or
      · simp only [hi, ↓reduceIte]
    have hbuf31_div : (bsBuf ⟨31, by decide⟩).toNat / 128 = (eval51 x0 x1 x2 x3 x4 % p25519) % 2 := by
      dsimp only [bsBuf]; simp only [↓reduceIte]
      rw [u8_or_shl7_div128 hbY31_lt hneg_or, hneg_nat]
    have hcanon_iff : (∀ i : Fin 32, bs i = bsBuf i) ↔
        (Y < p25519 ∧ (eval51 x0 x1 x2 x3 x4 % p25519) % 2 = (bs ⟨31, by decide⟩).toNat / 128) := by
      constructor
      · intro hall
        have hbs_eq : bs = bsBuf := funext hall
        have hY_eq : Y = evalBytes32 bsY := by
          dsimp only [Y]; rw [hbs_eq, hmask_buf]
        refine ⟨by rw [hY_eq]; exact hltY, by rw [← hbuf31_div, hbs_eq]⟩
      · rintro ⟨hYlt, hpar⟩
        have hev_eq : evalBytes32 (maskTopBit32 bs) = evalBytes32 bsY := by
          rw [hevY, htyVal6, Nat.mod_eq_of_lt hYlt]
        have hmask_eq : ∀ i : Fin 32, maskTopBit32 bs i = bsY i := bytes32_eq_of_evalBytes32_eq hev_eq
        intro i
        by_cases hi : i.val = 31
        · have hi' : i = ⟨31, by decide⟩ := Fin.ext hi
          rw [hi']; dsimp only [bsBuf]; simp only [↓reduceIte]
          have h31 := hmask_eq ⟨31, by decide⟩
          unfold maskTopBit32 at h31; simp only [↓reduceIte] at h31
          rw [← h31]
          have hneg_eq_sb : neg8 = bs ⟨31, by decide⟩ >>> (7 : U8) := by
            apply UInt8.toNat_inj.mp
            rw [hneg_nat, hpar, UInt8.toNat_shiftRight, show (7 : U8).toNat % 8 = 7 by decide, Nat.shiftRight_eq_div_pow]
          rw [hneg_eq_sb, u8_and127_or_shr7]
        · dsimp only [bsBuf]; simp only [hi, ↓reduceIte]
          have hm := hmask_eq i
          unfold maskTopBit32 at hm; simp only [hi, ↓reduceIte] at hm
          exact hm
    -- Final assembly for the main path
    have hgeAt26 := geAt_of_frame hgeAt18 (fun k hk => hfr_18_26 k fun j hj e => hne_ge j (by omega) (e ▸ hk))
    refine ⟨is_canon == (1 : I64), h26, ?_,
      geAlloc_of_frame hge18 (fun k hk => hfr_18_26 k fun j hj e => hne_ge j (by omega) (e ▸ hk)),
      hsf26, ?_, ?_, ?_, ?_⟩
    · unfold ge_set_bytes field_fe_relax_cast
      dsimp only [roD, tmp, bufP, signBit, signBit8, neg8, is_canon, bsBuf] at hfe1 hfb hsq hsub hmd hadd hsqrt hcneg hmt htb hneg hshl7 hhold hwb hcmp hca hzbuf hclr
      simp only [Nat.add_assoc] at ha1 ha2 ha3 ha4 hf4 hf3 hf2 hf1
      have hlt32 : ((32 : I64) < (32 : I64)) = false := by decide
      have hne10 : ((1 : I64) == (0 : I64)) = false := by decide
      have hne32 : ((32 : I64) != (32 : I64)) = false := by decide
      have hrb31' : readArrByte h11 b (32 : I64).toInt.toNat (31 : I64) = .ok (bs ⟨31, by decide⟩) := by
        rw [h32nat]; exact hrb31
      rw [show Int64.ofInt ((31 : Nat) : Int) = (31 : I64) by decide] at hwb
      simp only [hro, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt32,
        ha1, ha2, ha3, ha4, hfe1, hfb, hsq, hsub, hmd, hadd, hsqrt, his1, hne10, hlt32_0,
        hrb31', hshr_ok, hcneg, hmt, habuf, htb, hneg, hshl7, hhold,
        hwb, hne32, hcmp, hca, hzbuf, hclr, hf5, hf4, hf3, hf2, hf1, hf0,
        pure_bind_eq, bind_ok_eq]; rfl
    · intro k hk
      by_cases h05 : ∃ j : Nat, j < 6 ∧ k = stackBase + j
      · rcases h05 with ⟨j, hj, rfl⟩; rw [hsf26 j (by omega), hsf j (by omega)]
      · have hall : ∀ j : Nat, j < 6 → k ≠ stackBase + j := fun j hj e => h05 ⟨j, hj, e⟩
        rw [hfr_18_26 k hall, f18 k hk, hfr_0_17 k hall]
    · intro hret_true
      have hisc1 : is_canon = (1 : I64) := beq_iff_eq.mp hret_true
      have hall : ∀ i : Fin 32, bs i = bsBuf i :=
        (ite_i64_eq_one_iff (∀ i : Fin 32, bs i = bsBuf i)).mp hisc1
      obtain ⟨hYlt, hpar⟩ := hcanon_iff.mp hall
      have hne0 : (is_canon == (0 : I64)) = false := by rw [hisc1]; decide
      rw [hne0] at hgeAt26; simp only [Bool.false_eq_true, ↓reduceIte] at hgeAt26
      refine ⟨eval51 x0 x1 x2 x3 x4 % p25519, Y, ?_, Ptmp, hgeAt26, ?_, ?_, ?_⟩
      · refine ⟨Nat.mod_lt _ p25519_pos, hYlt, ?_, rfl, hpar.symm⟩
        rw [Nat.mod_eq_of_lt hYlt] at hx_curve; exact hx_curve
      · rw [htyVal6] at htVal13
        exact ⟨(Nat.mod_mod _ _).symm, rfl, rfl,
               by dsimp only [Ptmp]; rw [htVal13, Nat.mod_mod]; exact mod_mul_congr (Nat.mod_mod _ _).symm rfl⟩
      · -- ValidExtPt Ptmp
        rw [htyVal6] at htVal13
        refine ⟨by dsimp only [Ptmp]; decide, ?_, ?_⟩
        · dsimp only [Ptmp]; rw [Nat.mul_one, htVal13]
        · dsimp only [Ptmp]
          rw [Nat.mod_eq_of_lt hYlt] at hx_curve
          unfold OnEdwardsCurve at hx_curve
          rw [Nat.one_mul, hx_curve]
          have htx2 : (eval51 x0 x1 x2 x3 x4 % p25519 * (eval51 x0 x1 x2 x3 x4 % p25519)) % p25519 =
              (eval51 x0 x1 x2 x3 x4 * eval51 x0 x1 x2 x3 x4) % p25519 := by
            rw [Nat.mul_mod (eval51 x0 x1 x2 x3 x4 % p25519), Nat.mod_mod, ← Nat.mul_mod]
          have ht2 : (eval51 t0 t1 t2 t3 t4 * eval51 t0 t1 t2 t3 t4) % p25519 =
              ((eval51 x0 x1 x2 x3 x4 * eval51 x0 x1 x2 x3 x4 % p25519) * (Y * Y % p25519)) % p25519 := by
            rw [mod_mul_congr htVal13 htVal13]
            have hre : eval51 x0 x1 x2 x3 x4 * Y * (eval51 x0 x1 x2 x3 x4 * Y) =
                (eval51 x0 x1 x2 x3 x4 * eval51 x0 x1 x2 x3 x4) * (Y * Y) := by
              rw [Nat.mul_assoc (eval51 x0 x1 x2 x3 x4), Nat.mul_left_comm Y (eval51 x0 x1 x2 x3 x4), ← Nat.mul_assoc]
            rw [hre, Nat.mul_mod]
          apply nat_mod_eq_of_int_mod_eq
          have h1 : ((1 + eval51 x0 x1 x2 x3 x4 % p25519 * (eval51 x0 x1 x2 x3 x4 % p25519) +
              ed25519D * (eval51 x0 x1 x2 x3 x4 % p25519 * (eval51 x0 x1 x2 x3 x4 % p25519) % p25519) * (Y * Y % p25519) : Nat) : Int) % (p25519 : Int) =
              ((1 + eval51 x0 x1 x2 x3 x4 * eval51 x0 x1 x2 x3 x4 + ed25519D * (eval51 t0 t1 t2 t3 t4 * eval51 t0 t1 t2 t3 t4 % p25519) : Nat) : Int) % (p25519 : Int) := by
            rw [Int.natCast_add, Int.natCast_add, Int.natCast_add, Int.natCast_add]
            apply imod_add
            · apply imod_add rfl
              rw [← Int.natCast_emod, htx2, Int.natCast_emod]
            · rw [Int.natCast_mul, Int.natCast_mul, Int.mul_assoc, Int.natCast_mul]
              apply imod_mul rfl
              rw [← Int.natCast_mul, ← Int.natCast_emod, ← Int.natCast_emod, ht2, Nat.mod_mod, htx2]
          exact h1
      · dsimp only
        intro hnfl hnfli hrEven hsb0_div
        have hsb0 : signBit = (0 : I64) := by
          have : signBit8 = (0 : U8) := UInt8.toNat_inj.mp (by rw [hsb_nat, hsb0_div]; rfl)
          dsimp only [signBit]; rw [this]; decide
        rw [hsb0] at hxNeg12; simp only [beq_self_eq_true, ↓reduceIte] at hxNeg12
        rw [hxNeg12]
        have hr_id := hrId11
          (by rw [hchk_eq, Nat.add_mod chk, hU_mod, ← Nat.add_mod]; exact hnfl)
          (by rw [hchk_eq, Nat.add_mod chk, Nat.mul_mod (eval51 u0 _ _ _ _), hU_mod, ← Nat.mul_mod, ← Nat.add_mod]; exact hnfli)
          (by rw [hrInit_eq]; exact hrEven)
        rw [hr_id, hrInit_eq]
    · intro hret_false
      have hisc0 : is_canon = (0 : I64) := by
        rcases hcanon01 with h0 | h1'
        · exact h0
        · rw [h1', beq_self_eq_true] at hret_false; exact nomatch hret_false
      rw [hisc0] at hgeAt26; simp only [beq_self_eq_true, ↓reduceIte] at hgeAt26
      exact hgeAt26
    · rw [beq_iff_eq, ite_i64_eq_one_iff, hcanon_iff, hparity]
      exact ⟨fun ⟨hY, hp⟩ => ⟨hY, hsq_true, hp⟩, fun ⟨hY, _, hp⟩ => ⟨hY, hp⟩⟩

/-! ## Concrete Exact-Limb Helpers & End-to-End RFC 8032 / Stdlib Bug Theorems -/

private theorem result_bind_pure' {α : Type} (x : Result α) : (x >>= pure) = x := by
  cases x <;> rfl

private theorem writeArrU64LE_eq_of_same_alloc {h1 h2 h1' : SepHeap} {p : Ptr} {n : Nat} {i : I64} {v : U64}
    (hsame : h1 p.alloc = h2 p.alloc) (hw : writeArrU64LE h1 p n i v = .ok h1') :
    writeArrU64LE h2 p n i v = .ok (fun k => if k = p.alloc then h1' p.alloc else h2 k) := by
  unfold writeArrU64LE at hw ⊢
  by_cases hbad : (decide (i.toInt < 0) || decide (i.toInt ≥ (n : Int))) = true
  · simp only [hbad, ↓reduceIte] at hw; cases hw
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hw ⊢
    cases hpa : ptrAdd p (Int64.ofInt (i.toInt * 8)) with
    | ub e => rw [hpa] at hw; cases hw
    | ok q =>
      rw [hpa] at hw
      simp only [bind_ok_eq] at hw ⊢
      obtain ⟨blk, hle, hl, hnn, hh'⟩ := exists_of_writeU64LE_eq_ok hw
      have hqeq : q.alloc = p.alloc := by
        unfold ptrAdd at hpa; dsimp only at hpa
        split at hpa
        · cases hpa
        · exact (congrArg Ptr.alloc (Result.ok.inj hpa)).symm
      rw [writeU64LE_of_lookup (by rw [hqeq, ← hsame, ← hqeq]; exact hl) hnn hle]
      congr 1; funext k
      by_cases hk : k = p.alloc
      · subst hk; rw [hh']; simp [hqeq]
      · simp [hk, hqeq]

private def writeFe5 (h : SepHeap) (p : Ptr) (v0 v1 v2 v3 v4 : U64) : Result SepHeap := do
  let h ← writeArrU64LE h p 5 (0 : I64) v0
  let h ← writeArrU64LE h p 5 (1 : I64) v1
  let h ← writeArrU64LE h p 5 (2 : I64) v2
  let h ← writeArrU64LE h p 5 (3 : I64) v3
  writeArrU64LE h p 5 (4 : I64) v4

private theorem writeFe5_exact {h : SepHeap} {p : Ptr} (hp : feAlloc h p) (v0 v1 v2 v3 v4 : U64) :
    ∃ h', writeFe5 h p v0 v1 v2 v3 v4 = .ok h' ∧
      feAlloc h' p ∧ feAt h' p v0 v1 v2 v3 v4 ∧ (∀ k ≠ p.alloc, h' k = h k) := by
  let dumId : AllocId := p.alloc + 1
  have hne : p.alloc ≠ dumId := Nat.ne_of_lt (Nat.lt_succ_self p.alloc)
  let h0 : SepHeap := fun k => if k = dumId then none else h k
  obtain ⟨h1, _, _, hsrc1, f1⟩ := allocConstU64Arr_5_spec v0 v1 v2 v3 v4 (h := h0) (id := dumId) (by simp [h0])
  have hp1 : feAlloc h1 p := feAlloc_of_frame hp (by rw [f1 p.alloc hne]; simp [h0, hne])
  obtain ⟨h1', hset, hp1', fset, hdst1'⟩ :=
    field_fe_set_spec h1 p { alloc := dumId, offset := (0 : I64) } v0 v1 v2 v3 v4 hp1 hsrc1
  unfold field_fe_set at hset
  simp only [hsrc1.1, hsrc1.2.1, hsrc1.2.2.1, hsrc1.2.2.2.1, hsrc1.2.2.2.2, bind_ok_eq] at hset
  cases hw0 : writeArrU64LE h1 p 5 (0 : I64) v0 with
  | ub e => rw [hw0] at hset; cases hset
  | ok a0 =>
    rw [hw0, bind_ok_eq] at hset
    cases hw1 : writeArrU64LE a0 p 5 (1 : I64) v1 with
    | ub e => rw [hw1] at hset; cases hset
    | ok a1 =>
      rw [hw1, bind_ok_eq] at hset
      cases hw2 : writeArrU64LE a1 p 5 (2 : I64) v2 with
      | ub e => rw [hw2] at hset; cases hset
      | ok a2 =>
        rw [hw2, bind_ok_eq] at hset
        cases hw3 : writeArrU64LE a2 p 5 (3 : I64) v3 with
        | ub e => rw [hw3] at hset; cases hset
        | ok a3 =>
          rw [hw3, bind_ok_eq] at hset
          cases hw4 : writeArrU64LE a3 p 5 (4 : I64) v4 with
          | ub e => rw [hw4] at hset; cases hset
          | ok a4 =>
            rw [hw4, bind_ok_eq] at hset
            have ha4eq : a4 = h1' := Result.ok.inj hset
            subst ha4eq
            have hs0 : h1 p.alloc = h p.alloc := by rw [f1 p.alloc hne]; simp [h0, hne]
            let u1 : SepHeap := fun k => if k = p.alloc then a0 p.alloc else h k
            let u2 : SepHeap := fun k => if k = p.alloc then a1 p.alloc else u1 k
            let u3 : SepHeap := fun k => if k = p.alloc then a2 p.alloc else u2 k
            let u4 : SepHeap := fun k => if k = p.alloc then a3 p.alloc else u3 k
            let h' : SepHeap := fun k => if k = p.alloc then a4 p.alloc else h k
            have tw0 : writeArrU64LE h p 5 (0 : I64) v0 = .ok u1 := writeArrU64LE_eq_of_same_alloc hs0 hw0
            have tw1 : writeArrU64LE u1 p 5 (1 : I64) v1 = .ok u2 :=
              writeArrU64LE_eq_of_same_alloc (h2 := u1) (by dsimp only [u1]; simp) hw1
            have tw2 : writeArrU64LE u2 p 5 (2 : I64) v2 = .ok u3 :=
              writeArrU64LE_eq_of_same_alloc (h2 := u2) (by dsimp only [u2]; simp) hw2
            have tw3 : writeArrU64LE u3 p 5 (3 : I64) v3 = .ok u4 :=
              writeArrU64LE_eq_of_same_alloc (h2 := u3) (by dsimp only [u3]; simp) hw3
            have tw4 := writeArrU64LE_eq_of_same_alloc (h2 := u4) (by dsimp only [u4]; simp) hw4
            have htw4' : writeArrU64LE u4 p 5 (4 : I64) v4 = .ok h' := by
              rw [tw4]; congr 1; funext k; by_cases hk : k = p.alloc <;> simp [h', u4, u3, u2, u1, hk]
            have hsame' : h' p.alloc = a4 p.alloc := by
              change (if p.alloc = p.alloc then a4 p.alloc else h p.alloc) = a4 p.alloc; simp
            refine ⟨h', ?_, feAlloc_of_frame hp1' hsame', feAt_of_frame hdst1' hsame', fun k hk => by dsimp only [h']; simp only [hk, ↓reduceIte]⟩
            unfold writeFe5
            rw [tw0, bind_ok_eq, tw1, bind_ok_eq, tw2, bind_ok_eq, tw3, bind_ok_eq, htw4']

private theorem u64Shr_51 (x : U64) : u64Shr x (51 : U64) = .ok (x >>> (51 : U64)) := by
  unfold u64Shr; rw [ite_eq_right (fun h => absurd h (by decide))]

private theorem u64Shl_13 (x : U64) : u64Shl x (13 : U64) = .ok (x <<< (13 : U64)) := by
  unfold u64Shl; rw [ite_eq_right (fun h => absurd h (by decide))]

private theorem fe_carry_opp_concrete (h : SepHeap) (out1 arg1 : Ptr)
    (a0 a1 a2 a3 a4 r0 r1 r2 r3 r4 : U64)
    (hout : feAlloc h out1) (ha : feAt h arg1 a0 a1 a2 a3 a4)
    (hcheck :
      let o0 : U64 := (4503599627370458 : U64) - a0
      let o1 : U64 := (4503599627370494 : U64) - a1
      let o2 : U64 := (4503599627370494 : U64) - a2
      let o3 : U64 := (4503599627370494 : U64) - a3
      let o4 : U64 := (4503599627370494 : U64) - a4
      let x2 : U64 := (o0 >>> (51 : U64)) + o1
      let x3 : U64 := (x2 >>> (51 : U64)) + o2
      let x4 : U64 := (x3 >>> (51 : U64)) + o3
      let x5 : U64 := (x4 >>> (51 : U64)) + o4
      let x6 : U64 := (o0 &&& (2251799813685247 : U64)) + ((x5 >>> (51 : U64)) * (19 : U64))
      let x7 : U64 := u8ToU64 (u64ToU8 (x6 >>> (51 : U64))) + (x2 &&& (2251799813685247 : U64))
      (x6 &&& (2251799813685247 : U64), x7 &&& (2251799813685247 : U64),
       u8ToU64 (u64ToU8 (x7 >>> (51 : U64))) + (x3 &&& (2251799813685247 : U64)),
       x4 &&& (2251799813685247 : U64), x5 &&& (2251799813685247 : U64)) = (r0, r1, r2, r3, r4)) :
    ∃ h', field_fe_carry_opp h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧ feAt h' out1 r0 r1 r2 r3 r4 := by
  let o0 : U64 := (4503599627370458 : U64) - a0
  let o1 : U64 := (4503599627370494 : U64) - a1
  let o2 : U64 := (4503599627370494 : U64) - a2
  let o3 : U64 := (4503599627370494 : U64) - a3
  let o4 : U64 := (4503599627370494 : U64) - a4
  obtain ⟨h1, hw1, hout1, hat1, f1⟩ := writeFe5_exact hout o0 o1 o2 o3 o4
  obtain ⟨h2, hw2, hout2, hat2, f2⟩ := writeFe5_exact hout1 r0 r1 r2 r3 r4
  have hr0 : ((((o0 &&& (2251799813685247 : U64)) + ((((((((o0 >>> (51 : U64)) + o1) >>> (51 : U64)) + o2) >>> (51 : U64)) + o3) >>> (51 : U64)) + o4) >>> (51 : U64) * (19 : U64)) &&& (2251799813685247 : U64)) : U64) = r0 :=
    congrArg Prod.fst hcheck
  have hr1 : ((u8ToU64 (u64ToU8 (((o0 &&& (2251799813685247 : U64)) + ((((((((o0 >>> (51 : U64)) + o1) >>> (51 : U64)) + o2) >>> (51 : U64)) + o3) >>> (51 : U64)) + o4) >>> (51 : U64) * (19 : U64)) >>> (51 : U64))) + (((o0 >>> (51 : U64)) + o1) &&& (2251799813685247 : U64))) &&& (2251799813685247 : U64)) = r1 :=
    congrArg (fun t => t.2.1) hcheck
  have hr2 : (u8ToU64 (u64ToU8 ((u8ToU64 (u64ToU8 (((o0 &&& (2251799813685247 : U64)) + ((((((((o0 >>> (51 : U64)) + o1) >>> (51 : U64)) + o2) >>> (51 : U64)) + o3) >>> (51 : U64)) + o4) >>> (51 : U64) * (19 : U64)) >>> (51 : U64))) + (((o0 >>> (51 : U64)) + o1) &&& (2251799813685247 : U64))) >>> (51 : U64))) + (((((o0 >>> (51 : U64)) + o1) >>> (51 : U64)) + o2) &&& (2251799813685247 : U64))) = r2 :=
    congrArg (fun t => t.2.2.1) hcheck
  have hr3 : (((((((o0 >>> (51 : U64)) + o1) >>> (51 : U64)) + o2) >>> (51 : U64)) + o3) &&& (2251799813685247 : U64)) = r3 :=
    congrArg (fun t => t.2.2.2.1) hcheck
  have hr4 : (((((((((o0 >>> (51 : U64)) + o1) >>> (51 : U64)) + o2) >>> (51 : U64)) + o3) >>> (51 : U64)) + o4) &&& (2251799813685247 : U64)) = r4 :=
    congrArg (fun t => t.2.2.2.2) hcheck
  refine ⟨h2, ?_, hout2, fun k hk => (f2 k hk).trans (f1 k hk), hat2⟩
  unfold field_fe_carry_opp field_fe_opp field_fe_carry field_fe_relax_cast
  unfold writeFe5 at hw1 hw2
  simp only [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2, pure_bind_eq, result_bind_pure', bind_ok_eq]
  rw [hw1, bind_ok_eq]
  simp only [hat1.1, hat1.2.1, hat1.2.2.1, hat1.2.2.2.1, hat1.2.2.2.2, u64Shr_51, bind_ok_eq]
  rw [hr0, hr1, hr2, hr3, hr4]
  exact hw2

private theorem fe_carry_opp_zero_exact (h : SepHeap) (out1 arg1 : Ptr)
    (hout : feAlloc h out1) (ha : feAt h arg1 0 0 0 0 0) :
    ∃ h', field_fe_carry_opp h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1 2251799813685229 2251799813685247 2251799813685247 2251799813685247 2251799813685247 :=
  fe_carry_opp_concrete h out1 arg1 0 0 0 0 0 2251799813685229 2251799813685247 2251799813685247 2251799813685247 2251799813685247
    hout ha (by decide)

private theorem fe_carry_opp_one_exact (h : SepHeap) (out1 arg1 : Ptr)
    (hout : feAlloc h out1) (ha : feAt h arg1 1 0 0 0 0) :
    ∃ h', field_fe_carry_opp h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1 2251799813685228 2251799813685247 2251799813685247 2251799813685247 2251799813685247 :=
  fe_carry_opp_concrete h out1 arg1 1 0 0 0 0 2251799813685228 2251799813685247 2251799813685247 2251799813685247 2251799813685247
    hout ha (by decide)

private theorem step_read {α β : Type} {m : Result α} {a : α} {f : α → Result β}
    (hm : m = .ok a) {r : Result β} (hf : f a = r) : (m >>= f) = r := by
  rw [hm, bind_ok_eq]; exact hf

private theorem step_read2 {α β γ : Type} {m1 : Result α} {a : α} {m2 : Result β} {b : β}
    {f : α → β → Result γ} (h1 : m1 = .ok a) (h2 : m2 = .ok b) {r : Result γ}
    (hf : f a b = r) : (m1 >>= fun x => m2 >>= fun y => f x y) = r := by
  rw [h1, bind_ok_eq, h2, bind_ok_eq]; exact hf

private theorem writeFe5_eq_bind_pure (h : SepHeap) (out1 : Ptr) (r0 r1 r2 r3 r4 : U64) :
    (writeArrU64LE h out1 5 (0 : I64) r0 >>= fun h =>
     writeArrU64LE h out1 5 (1 : I64) r1 >>= fun h =>
     writeArrU64LE h out1 5 (2 : I64) r2 >>= fun h =>
     writeArrU64LE h out1 5 (3 : I64) r3 >>= fun h =>
     writeArrU64LE h out1 5 (4 : I64) r4 >>= fun h => pure h) =
    writeFe5 h out1 r0 r1 r2 r3 r4 := by
  unfold writeFe5; simp only [result_bind_pure']

private theorem fe_carry_square_one_exact (h : SepHeap) (out1 arg1 : Ptr)
    (hout : feAlloc h out1) (ha : feAt h arg1 1 0 0 0 0) :
    ∃ h', field_fe_carry_square h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧ feAt h' out1 1 0 0 0 0 := by
  obtain ⟨h', hw, hout', hat', hfr⟩ := writeFe5_exact hout 1 0 0 0 0
  refine ⟨h', ?_, hout', hfr, hat'⟩
  rcases ha with ⟨a0, a1, a2, a3, a4⟩
  unfold field_fe_carry_square
  apply step_read a4; apply step_read a4; apply step_read a3; apply step_read a3
  apply step_read a2; apply step_read a1; apply step_read a4; apply step_read a3
  apply step_read a3; apply step_read a2; apply step_read a2; apply step_read a2
  apply step_read a2; apply step_read a1; apply step_read a1; apply step_read a1
  apply step_read a1; apply step_read a1; apply step_read a0; apply step_read a0
  apply step_read a0; apply step_read a0; apply step_read a0; apply step_read a0
  apply step_read (a := (0 : U64)) rfl; apply step_read (a := (0 : U64)) rfl
  apply step_read (a := (0 : U64)) rfl; apply step_read (a := (0 : U64)) rfl
  apply step_read (a := (0 : U64)) rfl; apply step_read (a := (0 : U64)) rfl
  apply step_read (a := (0 : U64)) rfl; apply step_read (a := (0 : U64)) rfl
  apply step_read (a := (0 : U64)) rfl; apply step_read (a := (0 : U64)) rfl
  apply step_read (a := (0 : U64)) rfl; apply step_read (a := (0 : U64)) rfl
  exact (writeFe5_eq_bind_pure h out1 1 0 0 0 0).trans hw

private theorem fe_carry_square_pm1_exact (h : SepHeap) (out1 arg1 : Ptr)
    (hout : feAlloc h out1)
    (ha : feAt h arg1 2251799813685228 2251799813685247 2251799813685247 2251799813685247 2251799813685247) :
    ∃ h', field_fe_carry_square h out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1 2251799813685230 2251799813685247 2251799813685247 2251799813685247 2251799813685247 := by
  obtain ⟨h', hw, hout', hat', hfr⟩ := writeFe5_exact hout 2251799813685230 2251799813685247 2251799813685247 2251799813685247 2251799813685247
  refine ⟨h', ?_, hout', hfr, hat'⟩
  rcases ha with ⟨a0, a1, a2, a3, a4⟩
  unfold field_fe_carry_square
  apply step_read a4; apply step_read a4; apply step_read a3; apply step_read a3
  apply step_read a2; apply step_read a1; apply step_read a4; apply step_read a3
  apply step_read a3; apply step_read a2; apply step_read a2; apply step_read a2
  apply step_read a2; apply step_read a1; apply step_read a1; apply step_read a1
  apply step_read a1; apply step_read a1; apply step_read a0; apply step_read a0
  apply step_read a0; apply step_read a0; apply step_read a0; apply step_read a0
  apply step_read (a := (8000 : U64)) rfl; apply step_read (a := (173388585653755904 : U64)) rfl
  apply step_read (a := (8112 : U64)) rfl; apply step_read (a := (132856189007421440 : U64)) rfl
  apply step_read (a := (8130 : U64)) rfl; apply step_read (a := (92323792361086976 : U64)) rfl
  apply step_read (a := (8148 : U64)) rfl; apply step_read (a := (51791395714752512 : U64)) rfl
  apply step_read (a := (8166 : U64)) rfl; apply step_read (a := (11258999068418048 : U64)) rfl
  apply step_read (a := (94 : U64)) rfl; apply step_read (a := (0 : U64)) rfl
  exact (writeFe5_eq_bind_pure h out1 2251799813685230 2251799813685247 2251799813685247 2251799813685247 2251799813685247).trans hw

private theorem fe_carry_pow2k_one_exact (h : SepHeap) (out1 arg1 : Ptr) (k : U64)
    (hk : 0 < k.toNat) (hout : feAlloc h out1) (ha : feAt h arg1 1 0 0 0 0) :
    ∃ h', field_fe_carry_pow2k h out1 arg1 k = .ok h' ∧ feAlloc h' out1 ∧
      (∀ id ≠ out1.alloc, h' id = h id) ∧ feAt h' out1 1 0 0 0 0 := by
  have hloop : ∀ (rem cur : Nat) (h0 : SepHeap), feAlloc h0 out1 → feAt h0 out1 1 0 0 0 0 →
      ∃ h', rangeLoopNatU64 (ρ := SepHeap) cur rem h0 (fun (_ : U64) (hs : SepHeap) => do
        let hs' ← field_fe_carry_square hs out1 (← field_fe_relax_cast hs out1)
        return LoopStep.cont hs') = .ok (.done h') ∧
        feAlloc h' out1 ∧ (∀ id ≠ out1.alloc, h' id = h0 id) ∧ feAt h' out1 1 0 0 0 0 := by
    intro rem
    induction rem with
    | zero => intro cur h0 ho hat; exact ⟨h0, rfl, ho, fun _ _ => rfl, hat⟩
    | succ r ih =>
      intro cur h0 ho hat
      obtain ⟨h1, hsq, ho1, f1, hat1⟩ := fe_carry_square_one_exact h0 out1 out1 ho hat
      obtain ⟨h2, hrest, ho2, f2, hat2⟩ := ih (cur + 1) h1 ho1 hat1
      refine ⟨h2, ?_, ho2, fun id hid => (f2 id hid).trans (f1 id hid), hat2⟩
      unfold rangeLoopNatU64 field_fe_relax_cast
      simp only [pure_bind_eq, hsq, bind_ok_eq]; exact hrest
  obtain ⟨h1, hsq1, ho1, f1, hat1⟩ := fe_carry_square_one_exact h out1 arg1 hout ha
  have hne0 : (k == (0 : U64)) = false := by
    cases hb : (k == (0 : U64))
    · rfl
    · have hk0 : k = (0 : U64) := beq_iff_eq.mp hb; rw [hk0] at hk; exact absurd hk (by decide)
  by_cases h1lt : (1 : U64).toNat < k.toNat
  · obtain ⟨h2, hr, ho2, f2, hat2⟩ := hloop (k.toNat - (1 : U64).toNat) (1 : U64).toNat h1 ho1 hat1
    refine ⟨h2, ?_, ho2, fun id hid => (f2 id hid).trans (f1 id hid), hat2⟩
    unfold field_fe_carry_pow2k rangeLoopU64
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, hsq1, h1lt, hr, bind_ok_eq]; rfl
  · refine ⟨h1, ?_, ho1, f1, hat1⟩
    unfold field_fe_carry_pow2k rangeLoopU64
    simp only [hne0, Bool.false_eq_true, ↓reduceIte, hsq1, h1lt, bind_ok_eq]; rfl

private theorem fe_carry_mul_one_one_exact (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (hout : feAlloc h out1) (ha : feAt h arg1 1 0 0 0 0) (hb : feAt h arg2 1 0 0 0 0) :
    ∃ h', field_fe_carry_mul h out1 arg1 arg2 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧ feAt h' out1 1 0 0 0 0 := by
  obtain ⟨h', hw, hout', hat', hfr⟩ := writeFe5_exact hout 1 0 0 0 0
  refine ⟨h', ?_, hout', hfr, hat'⟩
  rcases ha with ⟨a0, a1, a2, a3, a4⟩; rcases hb with ⟨b0, b1, b2, b3, b4⟩
  unfold field_fe_carry_mul
  apply step_read2 a4 b4; apply step_read2 a4 b3; apply step_read2 a4 b2; apply step_read2 a4 b1
  apply step_read2 a3 b4; apply step_read2 a3 b3; apply step_read2 a3 b2; apply step_read2 a2 b4
  apply step_read2 a2 b3; apply step_read2 a1 b4; apply step_read2 a4 b0; apply step_read2 a3 b1
  apply step_read2 a3 b0; apply step_read2 a2 b2; apply step_read2 a2 b1; apply step_read2 a2 b0
  apply step_read2 a1 b3; apply step_read2 a1 b2; apply step_read2 a1 b1; apply step_read2 a1 b0
  apply step_read2 a0 b4; apply step_read2 a0 b3; apply step_read2 a0 b2; apply step_read2 a0 b1
  apply step_read2 a0 b0
  apply step_read2 (a := (0 : U64)) (b := (0 : U64)) rfl rfl
  apply step_read2 (a := (0 : U64)) (b := (0 : U64)) rfl rfl
  apply step_read2 (a := (0 : U64)) (b := (0 : U64)) rfl rfl
  apply step_read2 (a := (0 : U64)) (b := (0 : U64)) rfl rfl
  apply step_read2 (a := (0 : U64)) (b := (0 : U64)) rfl rfl
  apply step_read (a := (0 : U64)) rfl; apply step_read (a := (0 : U64)) rfl
  exact (writeFe5_eq_bind_pure h out1 1 0 0 0 0).trans hw

private theorem fe_carry_mul_pp1_one_exact (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (hout : feAlloc h out1)
    (ha : feAt h arg1 2251799813685230 2251799813685247 2251799813685247 2251799813685247 2251799813685247)
    (hb : feAt h arg2 1 0 0 0 0) :
    ∃ h', field_fe_carry_mul h out1 arg1 arg2 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1 2251799813685230 2251799813685247 2251799813685247 2251799813685247 2251799813685247 := by
  obtain ⟨h', hw, hout', hat', hfr⟩ := writeFe5_exact hout 2251799813685230 2251799813685247 2251799813685247 2251799813685247 2251799813685247
  refine ⟨h', ?_, hout', hfr, hat'⟩
  rcases ha with ⟨a0, a1, a2, a3, a4⟩; rcases hb with ⟨b0, b1, b2, b3, b4⟩
  unfold field_fe_carry_mul
  apply step_read2 a4 b4; apply step_read2 a4 b3; apply step_read2 a4 b2; apply step_read2 a4 b1
  apply step_read2 a3 b4; apply step_read2 a3 b3; apply step_read2 a3 b2; apply step_read2 a2 b4
  apply step_read2 a2 b3; apply step_read2 a1 b4; apply step_read2 a4 b0; apply step_read2 a3 b1
  apply step_read2 a3 b0; apply step_read2 a2 b2; apply step_read2 a2 b1; apply step_read2 a2 b0
  apply step_read2 a1 b3; apply step_read2 a1 b2; apply step_read2 a1 b1; apply step_read2 a1 b0
  apply step_read2 a0 b4; apply step_read2 a0 b3; apply step_read2 a0 b2; apply step_read2 a0 b1
  apply step_read2 a0 b0
  apply step_read2 (a := (0 : U64)) (b := (0 : U64)) rfl rfl
  apply step_read2 (a := (0 : U64)) (b := (0 : U64)) rfl rfl
  apply step_read2 (a := (0 : U64)) (b := (0 : U64)) rfl rfl
  apply step_read2 (a := (0 : U64)) (b := (0 : U64)) rfl rfl
  apply step_read2 (a := (0 : U64)) (b := (0 : U64)) rfl rfl
  apply step_read (a := (0 : U64)) rfl; apply step_read (a := (0 : U64)) rfl
  exact (writeFe5_eq_bind_pure h out1 2251799813685230 2251799813685247 2251799813685247 2251799813685247 2251799813685247).trans hw

private theorem fe_carry_mul_p_pp1_exact (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (hout : feAlloc h out1)
    (ha : feAt h arg1 2251799813685229 2251799813685247 2251799813685247 2251799813685247 2251799813685247)
    (hb : feAt h arg2 2251799813685230 2251799813685247 2251799813685247 2251799813685247 2251799813685247) :
    ∃ h', field_fe_carry_mul h out1 arg1 arg2 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1 2251799813685229 2251799813685247 2251799813685247 2251799813685247 2251799813685247 := by
  obtain ⟨h', hw, hout', hat', hfr⟩ := writeFe5_exact hout 2251799813685229 2251799813685247 2251799813685247 2251799813685247 2251799813685247
  refine ⟨h', ?_, hout', hfr, hat'⟩
  rcases ha with ⟨a0, a1, a2, a3, a4⟩; rcases hb with ⟨b0, b1, b2, b3, b4⟩
  unfold field_fe_carry_mul
  apply step_read2 a4 b4; apply step_read2 a4 b3; apply step_read2 a4 b2; apply step_read2 a4 b1
  apply step_read2 a3 b4; apply step_read2 a3 b3; apply step_read2 a3 b2; apply step_read2 a2 b4
  apply step_read2 a2 b3; apply step_read2 a1 b4; apply step_read2 a4 b0; apply step_read2 a3 b1
  apply step_read2 a3 b0; apply step_read2 a2 b2; apply step_read2 a2 b1; apply step_read2 a2 b0
  apply step_read2 a1 b3; apply step_read2 a1 b2; apply step_read2 a1 b1; apply step_read2 a1 b0
  apply step_read2 a0 b4; apply step_read2 a0 b3; apply step_read2 a0 b2; apply step_read2 a0 b1
  apply step_read2 a0 b0
  apply step_read2 (a := (8003 : U64)) (b := (173388585653755904 : U64)) rfl rfl
  apply step_read2 (a := (8115 : U64)) (b := (132856189007421440 : U64)) rfl rfl
  apply step_read2 (a := (8133 : U64)) (b := (92323792361086976 : U64)) rfl rfl
  apply step_read2 (a := (8151 : U64)) (b := (51791395714752512 : U64)) rfl rfl
  apply step_read2 (a := (8169 : U64)) (b := (11258999068418048 : U64)) rfl rfl
  apply step_read (a := (94 : U64)) rfl; apply step_read (a := (0 : U64)) rfl
  exact (writeFe5_eq_bind_pure h out1 2251799813685229 2251799813685247 2251799813685247 2251799813685247 2251799813685247).trans hw

private theorem fe_carry_mul_bpX_pp1_exact (h : SepHeap) (out1 arg1 arg2 : Ptr)
    (hout : feAlloc h out1)
    (ha : feAt h arg1 1738742601995546 1146398526822698 2070867633025821 562264141797630 587772402128613)
    (hb : feAt h arg2 2251799813685230 2251799813685247 2251799813685247 2251799813685247 2251799813685247) :
    ∃ h', field_fe_carry_mul h out1 arg1 arg2 = .ok h' ∧ feAlloc h' out1 ∧
      (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1 1738742601995546 1146398526822698 2070867633025821 562264141797630 587772402128613 := by
  obtain ⟨h', hw, hout', hat', hfr⟩ := writeFe5_exact hout 1738742601995546 1146398526822698 2070867633025821 562264141797630 587772402128613
  refine ⟨h', ?_, hout', hfr, hat'⟩
  rcases ha with ⟨a0, a1, a2, a3, a4⟩; rcases hb with ⟨b0, b1, b2, b3, b4⟩
  unfold field_fe_carry_mul
  apply step_read2 a4 b4; apply step_read2 a4 b3; apply step_read2 a4 b2; apply step_read2 a4 b1
  apply step_read2 a3 b4; apply step_read2 a3 b3; apply step_read2 a3 b2; apply step_read2 a2 b4
  apply step_read2 a2 b3; apply step_read2 a1 b4; apply step_read2 a4 b0; apply step_read2 a3 b1
  apply step_read2 a3 b0; apply step_read2 a2 b2; apply step_read2 a2 b1; apply step_read2 a2 b0
  apply step_read2 a1 b3; apply step_read2 a1 b2; apply step_read2 a1 b1; apply step_read2 a1 b0
  apply step_read2 a0 b4; apply step_read2 a0 b3; apply step_read2 a0 b2; apply step_read2 a0 b1
  apply step_read2 a0 b0
  apply step_read2 (a := (3077 : U64)) (b := (84717493973712896 : U64)) rfl rfl
  apply step_read2 (a := (1860 : U64)) (b := (64082320490905600 : U64)) rfl rfl
  apply step_read2 (a := (3898 : U64)) (b := (26806703096438784 : U64)) rfl rfl
  apply step_read2 (a := (3422 : U64)) (b := (16685948544081920 : U64)) rfl rfl
  apply step_read2 (a := (4420 : U64)) (b := (6106045305765888 : U64)) rfl rfl
  apply step_read (a := (51 : U64)) rfl; apply step_read (a := (0 : U64)) rfl
  exact (writeFe5_eq_bind_pure h out1 1738742601995546 1146398526822698 2070867633025821 562264141797630 587772402128613).trans hw

private theorem fe_carry_abs_one_exact (h : SepHeap) (stackBase : AllocId) (out1 arg1 : Ptr)
    (hsf : stackFresh h stackBase 1) (hout : feAlloc h out1) (ha : feAt h arg1 1 0 0 0 0) :
    ∃ h', field_fe_carry_abs h stackBase out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      stackFresh h' stackBase 1 ∧ (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1 2251799813685228 2251799813685247 2251799813685247 2251799813685247 2251799813685247 := by
  have hta : TightBound (1 : U64) 0 0 0 0 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨ctrl, h1, hneg, f1, hctrl_eq⟩ := field_fe_is_negative_spec h stackBase arg1 1 0 0 0 0 hsf ha hta
  have hc1 : ctrl = (1 : I64) := by rw [hctrl_eq]; decide
  rw [hc1] at hneg
  have hne_out : out1.alloc ≠ stackBase + 0 := feAlloc_ne_of_none hout (hsf 0 (by decide))
  have hne_arg : arg1.alloc ≠ stackBase + 0 := feAt_ne_of_none ha (hsf 0 (by decide))
  obtain ⟨h2, ha0, ⟨blk, hl0, hsz0⟩, f2⟩ := allocBlock_spec (h := h1) (id := stackBase + 0) (sz := 40) (by rw [f1]; exact hsf 0 (by decide))
  let tmp : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  have htmpA2 : feAlloc h2 tmp := ⟨rfl, blk, hl0, by omega⟩
  obtain ⟨h3, hopp, htmpA3, f3, htmpAt3⟩ :=
    fe_carry_opp_one_exact h2 tmp arg1 htmpA2 (feAt_of_frame ha ((f2 _ hne_arg).trans (f1 _)))
  obtain ⟨h4, hcs, hout4, f4, hat4⟩ :=
    field_fe_cond_select_spec h3 out1 arg1 tmp (1 : I64) 1 0 0 0 0
      2251799813685228 2251799813685247 2251799813685247 2251799813685247 2251799813685247
      (feAlloc_of_frame hout ((f3 _ hne_out).trans ((f2 _ hne_out).trans (f1 _))))
      (feAt_of_frame ha ((f3 _ hne_arg).trans ((f2 _ hne_arg).trans (f1 _)))) htmpAt3 (Or.inr rfl)
  simp only [show ((1 : I64) == (0 : I64)) = false by decide, Bool.false_eq_true, ↓reduceIte] at hat4
  obtain ⟨h5, hz, ⟨b5, hl5, _⟩, f5⟩ := zeroBytes_spec (p := tmp) (n := 40) rfl (feAlloc_of_frame htmpA3 (f4 _ hne_out.symm)).2
  obtain ⟨h6, hf, hn6, f6⟩ := freeBlock_spec (h := h5) (id := stackBase + 0) ⟨b5, hl5⟩
  refine ⟨h6, ?_, feAlloc_of_frame hout4 ((f6 _ hne_out).trans (f5 _ hne_out)),
    fun j hj => by have : j = 0 := Nat.lt_one_iff.mp hj; rw [this]; exact hn6,
    fun k hk => by
      by_cases hks : k = stackBase + 0
      · rw [hks, hn6, hsf 0 (by decide)]
      · rw [f6 k hks, f5 k hks, f4 k hk, f3 k hks, f2 k hks, f1 k],
    feAt_of_frame hat4 ((f6 _ hne_out).trans (f5 _ hne_out))⟩
  unfold field_fe_carry_abs field_fe_cond_negate
  dsimp only [tmp] at hopp hcs hz
  simp only [Nat.add_zero] at ha0 hopp hcs hz hf
  simp only [Nat.add_zero, hneg, ha0, hopp, hcs, hz, hf, bind_ok_eq]; rfl

private theorem sqrt_ratio_chain_one_exact (h : SepHeap) (wP tmp1 tmp2 tmp3 arg1 : Ptr)
    (hw1 : wP.alloc ≠ tmp1.alloc) (hw2 : wP.alloc ≠ tmp2.alloc) (hw3 : wP.alloc ≠ tmp3.alloc)
    (h12 : tmp1.alloc ≠ tmp2.alloc) (h13 : tmp1.alloc ≠ tmp3.alloc) (h23 : tmp2.alloc ≠ tmp3.alloc)
    (ha1 : arg1.alloc ≠ tmp1.alloc) (ha2 : arg1.alloc ≠ tmp2.alloc) (ha3 : arg1.alloc ≠ tmp3.alloc)
    (hwAlloc : feAlloc h wP) (ht1Alloc : feAlloc h tmp1) (ht2Alloc : feAlloc h tmp2) (ht3Alloc : feAlloc h tmp3)
    (hwAt : feAt h wP 1 0 0 0 0) (huAt : feAt h arg1 1 0 0 0 0) :
    ∃ h', (∀ (α : Type) (k : SepHeap → Result α),
      (do
        let __hupd_680 ← field_fe_carry_pow2k h tmp1 (← field_fe_relax_cast h wP) (1 : U64)
        let __hupd_681 ← field_fe_carry_pow2k __hupd_680 tmp2 (← field_fe_relax_cast __hupd_680 tmp1) (2 : U64)
        let __hupd_682 ← field_fe_carry_mul __hupd_681 tmp2 (← field_fe_relax_cast __hupd_681 wP) (← field_fe_relax_cast __hupd_681 tmp2)
        let __hupd_683 ← field_fe_carry_mul __hupd_682 tmp1 (← field_fe_relax_cast __hupd_682 tmp1) (← field_fe_relax_cast __hupd_682 tmp2)
        let __hupd_684 ← field_fe_carry_pow2k __hupd_683 tmp1 (← field_fe_relax_cast __hupd_683 tmp1) (1 : U64)
        let __hupd_685 ← field_fe_carry_mul __hupd_684 tmp1 (← field_fe_relax_cast __hupd_684 tmp2) (← field_fe_relax_cast __hupd_684 tmp1)
        let __hupd_686 ← field_fe_carry_pow2k __hupd_685 tmp2 (← field_fe_relax_cast __hupd_685 tmp1) (5 : U64)
        let __hupd_687 ← field_fe_carry_mul __hupd_686 tmp1 (← field_fe_relax_cast __hupd_686 tmp2) (← field_fe_relax_cast __hupd_686 tmp1)
        let __hupd_688 ← field_fe_carry_pow2k __hupd_687 tmp2 (← field_fe_relax_cast __hupd_687 tmp1) (10 : U64)
        let __hupd_689 ← field_fe_carry_mul __hupd_688 tmp2 (← field_fe_relax_cast __hupd_688 tmp2) (← field_fe_relax_cast __hupd_688 tmp1)
        let __hupd_690 ← field_fe_carry_pow2k __hupd_689 tmp3 (← field_fe_relax_cast __hupd_689 tmp2) (20 : U64)
        let __hupd_691 ← field_fe_carry_mul __hupd_690 tmp2 (← field_fe_relax_cast __hupd_690 tmp3) (← field_fe_relax_cast __hupd_690 tmp2)
        let __hupd_692 ← field_fe_carry_pow2k __hupd_691 tmp2 (← field_fe_relax_cast __hupd_691 tmp2) (10 : U64)
        let __hupd_693 ← field_fe_carry_mul __hupd_692 tmp1 (← field_fe_relax_cast __hupd_692 tmp2) (← field_fe_relax_cast __hupd_692 tmp1)
        let __hupd_694 ← field_fe_carry_pow2k __hupd_693 tmp2 (← field_fe_relax_cast __hupd_693 tmp1) (50 : U64)
        let __hupd_695 ← field_fe_carry_mul __hupd_694 tmp2 (← field_fe_relax_cast __hupd_694 tmp2) (← field_fe_relax_cast __hupd_694 tmp1)
        let __hupd_696 ← field_fe_carry_pow2k __hupd_695 tmp3 (← field_fe_relax_cast __hupd_695 tmp2) (100 : U64)
        let __hupd_697 ← field_fe_carry_mul __hupd_696 tmp2 (← field_fe_relax_cast __hupd_696 tmp3) (← field_fe_relax_cast __hupd_696 tmp2)
        let __hupd_698 ← field_fe_carry_pow2k __hupd_697 tmp2 (← field_fe_relax_cast __hupd_697 tmp2) (50 : U64)
        let __hupd_699 ← field_fe_carry_mul __hupd_698 tmp1 (← field_fe_relax_cast __hupd_698 tmp2) (← field_fe_relax_cast __hupd_698 tmp1)
        let __hupd_700 ← field_fe_carry_pow2k __hupd_699 tmp1 (← field_fe_relax_cast __hupd_699 tmp1) (2 : U64)
        let __hupd_701 ← field_fe_carry_mul __hupd_700 tmp1 (← field_fe_relax_cast __hupd_700 tmp1) (← field_fe_relax_cast __hupd_700 wP)
        let __hupd_702 ← field_fe_carry_mul __hupd_701 tmp1 (← field_fe_relax_cast __hupd_701 tmp1) arg1
        k __hupd_702) = k h') ∧
      feAlloc h' wP ∧ feAlloc h' tmp1 ∧ feAlloc h' tmp2 ∧ feAlloc h' tmp3 ∧
      (∀ id, id ≠ tmp1.alloc → id ≠ tmp2.alloc → id ≠ tmp3.alloc → h' id = h id) ∧
      feAt h' tmp1 1 0 0 0 0 := by
  obtain ⟨h1, s1, ht1_1, f1, a1⟩ := fe_carry_pow2k_one_exact h tmp1 wP (1 : U64) (by decide) ht1Alloc hwAt
  obtain ⟨h2, s2, ht2_2, f2, a2⟩ := fe_carry_pow2k_one_exact h1 tmp2 tmp1 (2 : U64) (by decide) (feAlloc_of_frame ht2Alloc (f1 _ h12.symm)) a1
  obtain ⟨h3, s3, ht2_3, f3, a3⟩ := fe_carry_mul_one_one_exact h2 tmp2 wP tmp2 ht2_2 (feAt_of_frame hwAt ((f2 _ hw2).trans (f1 _ hw1))) a2
  obtain ⟨h4, s4, ht1_4, f4, a4⟩ := fe_carry_mul_one_one_exact h3 tmp1 tmp1 tmp2 (feAlloc_of_frame ht1_1 ((f3 _ h12).trans (f2 _ h12))) (feAt_of_frame a1 ((f3 _ h12).trans (f2 _ h12))) a3
  obtain ⟨h5, s5, ht1_5, f5, a5⟩ := fe_carry_pow2k_one_exact h4 tmp1 tmp1 (1 : U64) (by decide) ht1_4 a4
  obtain ⟨h6, s6, ht1_6, f6, a6⟩ := fe_carry_mul_one_one_exact h5 tmp1 tmp2 tmp1 ht1_5 (feAt_of_frame a3 ((f5 _ h12.symm).trans (f4 _ h12.symm))) a5
  obtain ⟨h7, s7, ht2_7, f7, a7⟩ := fe_carry_pow2k_one_exact h6 tmp2 tmp1 (5 : U64) (by decide) (feAlloc_of_frame ht2_3 ((f6 _ h12.symm).trans ((f5 _ h12.symm).trans (f4 _ h12.symm)))) a6
  obtain ⟨h8, s8, ht1_8, f8, a8⟩ := fe_carry_mul_one_one_exact h7 tmp1 tmp2 tmp1 (feAlloc_of_frame ht1_6 (f7 _ h12)) a7 (feAt_of_frame a6 (f7 _ h12))
  obtain ⟨h9, s9, ht2_9, f9, a9⟩ := fe_carry_pow2k_one_exact h8 tmp2 tmp1 (10 : U64) (by decide) (feAlloc_of_frame ht2_7 (f8 _ h12.symm)) a8
  obtain ⟨h10, s10, ht2_10, f10, a10⟩ := fe_carry_mul_one_one_exact h9 tmp2 tmp2 tmp1 ht2_9 a9 (feAt_of_frame a8 (f9 _ h12))
  have hfr_0_10 : ∀ id, id ≠ tmp1.alloc → id ≠ tmp2.alloc → h10 id = h id := fun id h1' h2' => by
    rw [f10 id h2', f9 id h2', f8 id h1', f7 id h2', f6 id h1', f5 id h1', f4 id h1', f3 id h2', f2 id h2', f1 id h1']
  obtain ⟨h11, s11, ht3_11, f11, a11⟩ := fe_carry_pow2k_one_exact h10 tmp3 tmp2 (20 : U64) (by decide) (feAlloc_of_frame ht3Alloc (hfr_0_10 _ h13.symm h23.symm)) a10
  obtain ⟨h12', s12, ht2_12, f12, a12⟩ := fe_carry_mul_one_one_exact h11 tmp2 tmp3 tmp2 (feAlloc_of_frame ht2_10 (f11 _ h23)) a11 (feAt_of_frame a10 (f11 _ h23))
  obtain ⟨h13', s13, ht2_13, f13, a13⟩ := fe_carry_pow2k_one_exact h12' tmp2 tmp2 (10 : U64) (by decide) ht2_12 a12
  obtain ⟨h14, s14, ht1_14, f14, a14⟩ := fe_carry_mul_one_one_exact h13' tmp1 tmp2 tmp1
    (feAlloc_of_frame ht1_8 ((f13 _ h12).trans ((f12 _ h12).trans ((f11 _ h13).trans ((f10 _ h12).trans (f9 _ h12)))))) a13
    (feAt_of_frame a8 ((f13 _ h12).trans ((f12 _ h12).trans ((f11 _ h13).trans ((f10 _ h12).trans (f9 _ h12))))))
  obtain ⟨h15, s15, ht2_15, f15, a15⟩ := fe_carry_pow2k_one_exact h14 tmp2 tmp1 (50 : U64) (by decide) (feAlloc_of_frame ht2_13 (f14 _ h12.symm)) a14
  obtain ⟨h16, s16, ht2_16, f16, a16⟩ := fe_carry_mul_one_one_exact h15 tmp2 tmp2 tmp1 ht2_15 a15 (feAt_of_frame a14 (f15 _ h12))
  obtain ⟨h17, s17, ht3_17, f17, a17⟩ := fe_carry_pow2k_one_exact h16 tmp3 tmp2 (100 : U64) (by decide)
    (feAlloc_of_frame ht3_11 ((f16 _ h23.symm).trans ((f15 _ h23.symm).trans ((f14 _ h13.symm).trans ((f13 _ h23.symm).trans (f12 _ h23.symm)))))) a16
  obtain ⟨h18, s18, ht2_18, f18, a18⟩ := fe_carry_mul_one_one_exact h17 tmp2 tmp3 tmp2 (feAlloc_of_frame ht2_16 (f17 _ h23)) a17 (feAt_of_frame a16 (f17 _ h23))
  obtain ⟨h19, s19, ht2_19, f19, a19⟩ := fe_carry_pow2k_one_exact h18 tmp2 tmp2 (50 : U64) (by decide) ht2_18 a18
  obtain ⟨h20, s20, ht1_20, f20, a20⟩ := fe_carry_mul_one_one_exact h19 tmp1 tmp2 tmp1
    (feAlloc_of_frame ht1_14 ((f19 _ h12).trans ((f18 _ h12).trans ((f17 _ h13).trans ((f16 _ h12).trans (f15 _ h12)))))) a19
    (feAt_of_frame a14 ((f19 _ h12).trans ((f18 _ h12).trans ((f17 _ h13).trans ((f16 _ h12).trans (f15 _ h12))))))
  obtain ⟨h21, s21, ht1_21, f21, a21⟩ := fe_carry_pow2k_one_exact h20 tmp1 tmp1 (2 : U64) (by decide) ht1_20 a20
  have hfr_0_21 : ∀ id, id ≠ tmp1.alloc → id ≠ tmp2.alloc → id ≠ tmp3.alloc → h21 id = h id := fun id h1' h2' h3' => by
    rw [f21 id h1', f20 id h1', f19 id h2', f18 id h2', f17 id h3', f16 id h2', f15 id h2',
        f14 id h1', f13 id h2', f12 id h2', f11 id h3', hfr_0_10 id h1' h2']
  obtain ⟨h22, s22, ht1_22, f22, a22⟩ := fe_carry_mul_one_one_exact h21 tmp1 tmp1 wP ht1_21 a21 (feAt_of_frame hwAt (hfr_0_21 _ hw1 hw2 hw3))
  obtain ⟨h23', s23, ht1_23, f23, a23⟩ := fe_carry_mul_one_one_exact h22 tmp1 tmp1 arg1 ht1_22 a22 (feAt_of_frame huAt ((f22 _ ha1).trans (hfr_0_21 _ ha1 ha2 ha3)))
  have hfr_all : ∀ id, id ≠ tmp1.alloc → id ≠ tmp2.alloc → id ≠ tmp3.alloc → h23' id = h id := fun id h1' h2' h3' => by
    rw [f23 id h1', f22 id h1', hfr_0_21 id h1' h2' h3']
  refine ⟨h23', ?_, feAlloc_of_frame hwAlloc (hfr_all _ hw1 hw2 hw3), ht1_23,
    feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht2_19 (f20 _ h12.symm)) (f21 _ h12.symm)) (f22 _ h12.symm)) (f23 _ h12.symm),
    feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame (feAlloc_of_frame ht3_17 (f18 _ h23.symm)) (f19 _ h23.symm)) (f20 _ h13.symm)) (f21 _ h13.symm)) (f22 _ h13.symm)) (f23 _ h13.symm),
    hfr_all, a23⟩
  intro α k; unfold field_fe_relax_cast
  simp only [pure_bind_eq, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13,
    s14, s15, s16, s17, s18, s19, s20, s21, s22, s23, bind_ok_eq]

private theorem fe_carry_sqrt_ratio_m1_one_exact (h : SepHeap) (stackBase : AllocId)
    (out1 arg1 arg2 : Ptr)
    (hsf : stackFresh h stackBase 7) (hout : feAlloc h out1)
    (hu : feAt h arg1 1 0 0 0 0) (hv : feAt h arg2 1 0 0 0 0) :
    ∃ ret h', field_fe_carry_sqrt_ratio_m1 h stackBase out1 arg1 arg2 = .ok (ret, h') ∧
      feAlloc h' out1 ∧ stackFresh h' stackBase 7 ∧ (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1 2251799813685228 2251799813685247 2251799813685247 2251799813685247 2251799813685247 := by
  have hne_out : ∀ j : Nat, j < 7 → out1.alloc ≠ stackBase + j := fun j hj => feAlloc_ne_of_none hout (hsf j hj)
  have hne_u : ∀ j : Nat, j < 7 → arg1.alloc ≠ stackBase + j := fun j hj => feAt_ne_of_none hu (hsf j hj)
  have hne_v : ∀ j : Nat, j < 7 → arg2.alloc ≠ stackBase + j := fun j hj => feAt_ne_of_none hv (hsf j hj)
  have h1TB : TightBound (1 : U64) 0 0 0 0 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have h1LB : LooseBound (1 : U64) 0 0 0 0 := tight_to_loose h1TB
  obtain ⟨h1, hro, hroAlloc, hroAt, fro⟩ := allocConstU64Arr_5_spec
    (1718705420411056 : U64) (234908883556509 : U64) (2233514472574048 : U64)
    (2117202627021982 : U64) (765476049583133 : U64) (hsf 0 (by decide))
  let roP : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  have hroLB : LooseBound (1718705420411056 : U64) (234908883556509 : U64)
      (2233514472574048 : U64) (2117202627021982 : U64) (765476049583133 : U64) :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨h2, haw, ⟨blkw, hlw, hszw⟩, fw⟩ := allocBlock_spec (h := h1) (id := stackBase + 1) (sz := 40)
    (by rw [fro _ (slot_ne (by decide))]; exact hsf 1 (by decide))
  let wP : Ptr := { alloc := stackBase + 1, offset := (0 : I64) }
  obtain ⟨h3, hmw, hwAlloc3, fmw, hwAt3⟩ :=
    fe_carry_mul_one_one_exact h2 wP arg1 arg2 ⟨rfl, blkw, hlw, by omega⟩
      (feAt_of_frame hu ((fw _ (hne_u 1 (by decide))).trans (fro _ (hne_u 0 (by decide)))))
      (feAt_of_frame hv ((fw _ (hne_v 1 (by decide))).trans (fro _ (hne_v 0 (by decide)))))
  have hfr_03 : ∀ k, k ≠ stackBase + 0 → k ≠ stackBase + 1 → h3 k = h k := fun k h0 h1' => by
    rw [fmw k h1', fw k h1', fro k h0]
  obtain ⟨h4, hat1, ⟨blkt1, hlt1, hszt1⟩, ft1⟩ := allocBlock_spec (h := h3) (id := stackBase + 2) (sz := 40)
    (by rw [hfr_03 _ (slot_ne (by decide)) (slot_ne (by decide))]; exact hsf 2 (by decide))
  obtain ⟨h5, hat2, ⟨blkt2, hlt2, hszt2⟩, ft2⟩ := allocBlock_spec (h := h4) (id := stackBase + 3) (sz := 40)
    (by rw [ft1 _ (slot_ne (by decide)), hfr_03 _ (slot_ne (by decide)) (slot_ne (by decide))]; exact hsf 3 (by decide))
  obtain ⟨h6, hat3, ⟨blkt3, hlt3, hszt3⟩, ft3⟩ := allocBlock_spec (h := h5) (id := stackBase + 4) (sz := 40)
    (by rw [ft2 _ (slot_ne (by decide)), ft1 _ (slot_ne (by decide)), hfr_03 _ (slot_ne (by decide)) (slot_ne (by decide))]; exact hsf 4 (by decide))
  let t1P : Ptr := { alloc := stackBase + 2, offset := (0 : I64) }
  let t2P : Ptr := { alloc := stackBase + 3, offset := (0 : I64) }
  let t3P : Ptr := { alloc := stackBase + 4, offset := (0 : I64) }
  have hfr_36 : ∀ k, k ≠ stackBase + 2 → k ≠ stackBase + 3 → k ≠ stackBase + 4 → h6 k = h3 k := fun k h2' h3' h4' => by
    rw [ft3 k h4', ft2 k h3', ft1 k h2']
  obtain ⟨h7, hchain, hwAlloc7, ht1Alloc7, ht2Alloc7, ht3Alloc7, fchain, hrAt7⟩ :=
    sqrt_ratio_chain_one_exact h6 wP t1P t2P t3P arg1
      (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))
      (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))
      (hne_u 2 (by decide)) (hne_u 3 (by decide)) (hne_u 4 (by decide))
      (feAlloc_of_frame hwAlloc3 (hfr_36 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))))
      ⟨rfl, blkt1, by rw [ft3 _ (slot_ne (by decide)), ft2 _ (slot_ne (by decide))]; exact hlt1, by omega⟩
      ⟨rfl, blkt2, by rw [ft3 _ (slot_ne (by decide))]; exact hlt2, by omega⟩
      ⟨rfl, blkt3, hlt3, by omega⟩
      (feAt_of_frame hwAt3 (hfr_36 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))))
      (feAt_of_frame hu ((hfr_36 _ (hne_u 2 (by decide)) (hne_u 3 (by decide)) (hne_u 4 (by decide))).trans (hfr_03 _ (hne_u 0 (by decide)) (hne_u 1 (by decide)))))
  have hfr_07 : ∀ k, (∀ j : Nat, j < 5 → k ≠ stackBase + j) → h7 k = h k := fun k hk => by
    rw [fchain k (hk 2 (by decide)) (hk 3 (by decide)) (hk 4 (by decide)),
        hfr_36 k (hk 2 (by decide)) (hk 3 (by decide)) (hk 4 (by decide)),
        hfr_03 k (hk 0 (by decide)) (hk 1 (by decide))]
  obtain ⟨h8, hab, ⟨blkb, hlb, hszb⟩, fb⟩ := allocBlock_spec (h := h7) (id := stackBase + 5) (sz := 32)
    (by rw [hfr_07 _ (fun j hj => slot_ne (by omega))]; exact hsf 5 (by decide))
  let bP : Ptr := { alloc := stackBase + 5, offset := (0 : I64) }
  obtain ⟨h9, hcsq, ht2Alloc9, fcsq, hcAt9⟩ :=
    fe_carry_square_one_exact h8 t2P t1P (feAlloc_of_frame ht2Alloc7 (fb _ (slot_ne (by decide)))) (feAt_of_frame hrAt7 (fb _ (slot_ne (by decide))))
  obtain ⟨h10, hcmul, ht2Alloc10, fcmul, hcAt10⟩ :=
    fe_carry_mul_one_one_exact h9 t2P t2P arg2 ht2Alloc9 hcAt9
      (feAt_of_frame hv ((fcsq _ (hne_v 3 (by decide))).trans ((fb _ (hne_v 5 (by decide))).trans (hfr_07 _ (fun j hj => hne_v j (by omega))))))
  obtain ⟨h11, htb_b, hbAlloc11, ftb_b, bsB, hbsB11, hbsBVal, _⟩ :=
    field_fe_to_bytes_spec h10 bP t2P 1 0 0 0 0
      ⟨rfl, blkb, by rw [fcmul _ (slot_ne (by decide)), fcsq _ (slot_ne (by decide))]; exact hlb, by omega⟩ hcAt10 h1TB
  have hfr_7_11 : ∀ k, k ≠ stackBase + 3 → k ≠ stackBase + 5 → h11 k = h7 k := fun k h3' h5' => by
    rw [ftb_b k h5', fcmul k h3', fcsq k h3', fb k h5']
  obtain ⟨h12, hcu, ht3Alloc12, fcu, cu0, cu1, cu2, cu3, cu4, hcuAt12, hcuTB12, hcuVal12⟩ :=
    field_fe_carry_spec h11 t3P arg1 1 0 0 0 0 (feAlloc_of_frame ht3Alloc7 (hfr_7_11 _ (slot_ne (by decide)) (slot_ne (by decide))))
      (feAt_of_frame hu ((hfr_7_11 _ (hne_u 3 (by decide)) (hne_u 5 (by decide))).trans (hfr_07 _ (fun j hj => hne_u j (by omega))))) h1LB
  obtain ⟨h13, hnegu, hwAlloc13, fnegu, nu0, nu1, nu2, nu3, nu4, hnuAt13, hnuTB13, hnuVal13⟩ :=
    field_fe_carry_opp_spec h12 wP t3P cu0 cu1 cu2 cu3 cu4 (feAlloc_of_frame hwAlloc7 ((fcu _ (slot_ne (by decide))).trans (hfr_7_11 _ (slot_ne (by decide)) (slot_ne (by decide))))) hcuAt12 hcuTB12
  have hroAt13 := feAt_of_frame hroAt ((fnegu _ (slot_ne (by decide))).trans ((fcu _ (slot_ne (by decide))).trans ((hfr_7_11 _ (slot_ne (by decide)) (slot_ne (by decide))).trans ((fchain _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans ((hfr_36 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans ((fmw _ (slot_ne (by decide))).trans (fw _ (slot_ne (by decide)))))))))
  obtain ⟨h14, hnegui, ht2Alloc14, fnegui, nui0, nui1, nui2, nui3, nui4, hnuiAt14, hnuiTB14, hnuiVal14⟩ :=
    field_fe_carry_mul_spec h13 t2P wP roP nu0 nu1 nu2 nu3 nu4
      1718705420411056 234908883556509 2233514472574048 2117202627021982 765476049583133
      (feAlloc_of_frame ht2Alloc10 ((fnegu _ (slot_ne (by decide))).trans ((fcu _ (slot_ne (by decide))).trans (ftb_b _ (slot_ne (by decide))))))
      hnuAt13 hroAt13 (tight_to_loose hnuTB13) hroLB
  have hfr_11_14 : ∀ k, k ≠ stackBase + 4 → k ≠ stackBase + 1 → k ≠ stackBase + 3 → h14 k = h11 k := fun k h4' h1' h3' => by
    rw [fnegui k h3', fnegu k h1', fcu k h4']
  have hsf14 : stackFresh h14 (stackBase + 6) 1 := fun j hj => by
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj; rw [hj0, Nat.add_zero]
    rw [hfr_11_14 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide)),
        hfr_7_11 _ (slot_ne (by decide)) (slot_ne (by decide)), hfr_07 _ (fun m hm => slot_ne (by omega))]
    exact hsf 6 (by decide)
  have hbAlloc14 := bytes32Alloc_of_frame hbAlloc11 (hfr_11_14 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide)))
  have hbsB14 := bytes32At_of_frame hbsB11 (hfr_11_14 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide)))
  obtain ⟨c_ok, h15, heq1, f15, hc_ok⟩ :=
    field_fe_equal_bytes_spec h14 (stackBase + 6) t3P bP cu0 cu1 cu2 cu3 cu4 bsB hsf14
      (feAt_of_frame hcuAt12 ((fnegui _ (slot_ne (by decide))).trans (fnegu _ (slot_ne (by decide))))) hcuTB12 hbAlloc14 hbsB14
  obtain ⟨c_fl, h16, heq2, f16, hc_fl⟩ :=
    field_fe_equal_bytes_spec h15 (stackBase + 6) wP bP nu0 nu1 nu2 nu3 nu4 bsB (stackFresh_of_frame hsf14 (fun _ _ => f15 _))
      (feAt_of_frame hnuAt13 ((f15 _).trans (fnegui _ (slot_ne (by decide))))) hnuTB13 (bytes32Alloc_of_frame hbAlloc14 (f15 _)) (bytes32At_of_frame hbsB14 (f15 _))
  obtain ⟨c_fli, h17, heq3, f17, hc_fli⟩ :=
    field_fe_equal_bytes_spec h16 (stackBase + 6) t2P bP nui0 nui1 nui2 nui3 nui4 bsB
      (stackFresh_of_frame hsf14 (fun _ _ => (f16 _).trans (f15 _)))
      (feAt_of_frame hnuiAt14 ((f16 _).trans (f15 _))) hnuiTB14
      (bytes32Alloc_of_frame hbAlloc14 ((f16 _).trans (f15 _))) (bytes32At_of_frame hbsB14 ((f16 _).trans (f15 _)))
  have hfr_14_17 : ∀ k, h17 k = h14 k := fun k => by rw [f17 k, f16 k, f15 k]
  -- Show c_fl = 0 and c_fli = 0
  have hb1 : evalBytes32 bsB = 1 := by rw [hbsBVal]; decide
  have hcu1 : eval51 cu0 cu1 cu2 cu3 cu4 % p25519 = 1 := by rw [hcuVal12]; decide
  have hnu_ne : eval51 nu0 nu1 nu2 nu3 nu4 % p25519 ≠ evalBytes32 bsB := by
    intro heq; rw [hb1] at heq
    rw [Nat.add_mod, heq, hcu1] at hnuVal13; exact absurd hnuVal13 (by decide)
  have hnui_ne : eval51 nui0 nui1 nui2 nui3 nui4 % p25519 ≠ evalBytes32 bsB := by
    intro heq; rw [hb1] at heq
    have h1' : (eval51 nu0 nu1 nu2 nu3 nu4 + 1) % p25519 = 0 := by
      rw [Nat.add_mod, show 1 % p25519 = eval51 cu0 cu1 cu2 cu3 cu4 % p25519 by rw [hcu1]; rfl, ← Nat.add_mod]; exact hnuVal13
    have hsm : eval51 (1718705420411056 : U64) 234908883556509 2233514472574048 2117202627021982 765476049583133 = sqrtM1Val := rfl
    rw [hsm] at hnuiVal14
    have hprod : ((eval51 nu0 nu1 nu2 nu3 nu4 + 1) * sqrtM1Val) % p25519 = 0 := by
      rw [Nat.mul_mod, h1', Nat.zero_mul, Nat.zero_mod]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mod, ← hnuiVal14, heq] at hprod
    exact absurd hprod (by decide)
  have hcfl0 : c_fl = (0 : I64) := by rw [hc_fl]; simp only [hnu_ne, ↓reduceIte]
  have hcfli0 : c_fli = (0 : I64) := by rw [hc_fli]; simp only [hnui_ne, ↓reduceIte]
  have hrAt17 := feAt_of_frame hrAt7 ((hfr_14_17 _).trans ((hfr_11_14 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans (hfr_7_11 _ (slot_ne (by decide)) (slot_ne (by decide)))))
  obtain ⟨h18, hrp, ht2Alloc18, frp, rp0, rp1, rp2, rp3, rp4, hrpAt18, _, _⟩ :=
    field_fe_carry_mul_spec h17 t2P t1P roP 1 0 0 0 0
      1718705420411056 234908883556509 2233514472574048 2117202627021982 765476049583133
      (feAlloc_of_frame ht2Alloc14 (hfr_14_17 _)) hrAt17
      (feAt_of_frame hroAt13 ((hfr_14_17 _).trans (fnegui _ (slot_ne (by decide))))) h1LB hroLB
  obtain ⟨h19, hca, ht1Alloc19, fca, hrSelAt19⟩ :=
    field_fe_cond_assign_spec h18 t1P t2P (c_fl ||| c_fli) 1 0 0 0 0 rp0 rp1 rp2 rp3 rp4
      (feAlloc_of_frame ht1Alloc7 ((frp _ (slot_ne (by decide))).trans ((hfr_14_17 _).trans ((hfr_11_14 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans (hfr_7_11 _ (slot_ne (by decide)) (slot_ne (by decide)))))))
      (feAt_of_frame hrAt17 (frp _ (slot_ne (by decide)))) hrpAt18
      (Or.inl (by rw [hcfl0, hcfli0]; rfl))
  have hflag0 : (c_fl ||| c_fli) = (0 : I64) := by rw [hcfl0, hcfli0]; rfl
  rw [hflag0] at hrSelAt19; simp only [beq_self_eq_true, ↓reduceIte] at hrSelAt19
  have hfr_0_19 : ∀ k, (∀ j : Nat, j < 6 → k ≠ stackBase + j) → h19 k = h k := fun k hall => by
    rw [fca k (hall 2 (by decide)), frp k (hall 3 (by decide)), hfr_14_17 k,
        hfr_11_14 k (hall 4 (by decide)) (hall 1 (by decide)) (hall 3 (by decide)),
        hfr_7_11 k (hall 3 (by decide)) (hall 5 (by decide)), hfr_07 k (fun m hm => hall m (by omega))]
  have hsf19 : stackFresh h19 (stackBase + 6) 1 := fun j hj => by
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj; rw [hj0, Nat.add_zero]
    rw [hfr_0_19 _ (fun m hm => slot_ne (by omega))]; exact hsf 6 (by decide)
  obtain ⟨h20, habs, hout20, hsf20, fabs, hoAt20⟩ :=
    fe_carry_abs_one_exact h19 (stackBase + 6) out1 t1P hsf19
      (feAlloc_of_frame hout (hfr_0_19 _ (fun m hm => hne_out m (by omega)))) hrSelAt19
  have hfr_19_20 : ∀ j : Nat, j < 6 → h20 (stackBase + j) = h19 (stackBase + j) := fun j hj => fabs _ (hne_out j (by omega)).symm
  have hwAlloc20 := feAlloc_of_frame hwAlloc13 ((hfr_19_20 1 (by decide)).trans ((fca _ (slot_ne (by decide))).trans ((frp _ (slot_ne (by decide))).trans ((hfr_14_17 _).trans (fnegui _ (slot_ne (by decide)))))))
  have ht1Alloc20 := feAlloc_of_frame ht1Alloc19 (hfr_19_20 2 (by decide))
  have ht2Alloc20 := feAlloc_of_frame ht2Alloc18 ((hfr_19_20 3 (by decide)).trans (fca _ (slot_ne (by decide))))
  have ht3Alloc20 := feAlloc_of_frame ht3Alloc12 ((hfr_19_20 4 (by decide)).trans ((fca _ (slot_ne (by decide))).trans ((frp _ (slot_ne (by decide))).trans ((hfr_14_17 _).trans ((fnegui _ (slot_ne (by decide))).trans (fnegu _ (slot_ne (by decide))))))))
  have hbAlloc20 := bytes32Alloc_of_frame hbAlloc14 ((hfr_19_20 5 (by decide)).trans ((fca _ (slot_ne (by decide))).trans ((frp _ (slot_ne (by decide))).trans (hfr_14_17 _))))
  have hroAlloc20 := feAlloc_of_frame hroAlloc ((hfr_19_20 0 (by decide)).trans ((fca _ (slot_ne (by decide))).trans ((frp _ (slot_ne (by decide))).trans ((hfr_14_17 _).trans ((hfr_11_14 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans ((hfr_7_11 _ (slot_ne (by decide)) (slot_ne (by decide))).trans ((fchain _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans ((hfr_36 _ (slot_ne (by decide)) (slot_ne (by decide)) (slot_ne (by decide))).trans ((fmw _ (slot_ne (by decide))).trans (fw _ (slot_ne (by decide))))))))))))
  obtain ⟨h21, hz1, ⟨bzw, hlzw, _⟩, fz1⟩ := zeroBytes_spec (p := wP) (n := 40) rfl hwAlloc20.2
  obtain ⟨h22, hz2, ⟨bzt1, hlzt1, _⟩, fz2⟩ := zeroBytes_spec (p := t1P) (n := 40) rfl (feAlloc_of_frame ht1Alloc20 (fz1 _ (slot_ne (by decide)))).2
  obtain ⟨h23, hz3, ⟨bzt2, hlzt2, _⟩, fz3⟩ := zeroBytes_spec (p := t2P) (n := 40) rfl (feAlloc_of_frame ht2Alloc20 ((fz2 _ (slot_ne (by decide))).trans (fz1 _ (slot_ne (by decide))))).2
  obtain ⟨h24, hz4, ⟨bzt3, hlzt3, _⟩, fz4⟩ := zeroBytes_spec (p := t3P) (n := 40) rfl (feAlloc_of_frame ht3Alloc20 ((fz3 _ (slot_ne (by decide))).trans ((fz2 _ (slot_ne (by decide))).trans (fz1 _ (slot_ne (by decide)))))).2
  obtain ⟨h25, hz5, ⟨bzb, hlzb, _⟩, fz5⟩ := zeroBytes_spec (p := bP) (n := 32) rfl (bytes32Alloc_of_frame hbAlloc20 ((fz4 _ (slot_ne (by decide))).trans ((fz3 _ (slot_ne (by decide))).trans ((fz2 _ (slot_ne (by decide))).trans (fz1 _ (slot_ne (by decide))))))).2
  obtain ⟨h26, hf5, hn5', ff5⟩ := freeBlock_spec (h := h25) (id := stackBase + 5) ⟨bzb, hlzb⟩
  obtain ⟨h27, hf4, hn4', ff4⟩ := freeBlock_spec (h := h26) (id := stackBase + 4) ⟨bzt3, by rw [ff5 _ (slot_ne (by decide)), fz5 _ (slot_ne (by decide))]; exact hlzt3⟩
  obtain ⟨h28, hf3, hn3', ff3⟩ := freeBlock_spec (h := h27) (id := stackBase + 3) ⟨bzt2, by rw [ff4 _ (slot_ne (by decide)), ff5 _ (slot_ne (by decide)), fz5 _ (slot_ne (by decide)), fz4 _ (slot_ne (by decide))]; exact hlzt2⟩
  obtain ⟨h29, hf2, hn2', ff2⟩ := freeBlock_spec (h := h28) (id := stackBase + 2) ⟨bzt1, by rw [ff3 _ (slot_ne (by decide)), ff4 _ (slot_ne (by decide)), ff5 _ (slot_ne (by decide)), fz5 _ (slot_ne (by decide)), fz4 _ (slot_ne (by decide)), fz3 _ (slot_ne (by decide))]; exact hlzt1⟩
  obtain ⟨h30, hf1, hn1', ff1⟩ := freeBlock_spec (h := h29) (id := stackBase + 1) ⟨bzw, by rw [ff2 _ (slot_ne (by decide)), ff3 _ (slot_ne (by decide)), ff4 _ (slot_ne (by decide)), ff5 _ (slot_ne (by decide)), fz5 _ (slot_ne (by decide)), fz4 _ (slot_ne (by decide)), fz3 _ (slot_ne (by decide)), fz2 _ (slot_ne (by decide))]; exact hlzw⟩
  obtain ⟨h31, hf0, hn0', ff0⟩ := freeBlock_spec (h := h30) (id := stackBase + 0) (let ⟨_, b, hl, _⟩ := hroAlloc20; ⟨b, by rw [ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide)), ff3 _ (slot_ne (by decide)), ff4 _ (slot_ne (by decide)), ff5 _ (slot_ne (by decide)), fz5 _ (slot_ne (by decide)), fz4 _ (slot_ne (by decide)), fz3 _ (slot_ne (by decide)), fz2 _ (slot_ne (by decide)), fz1 _ (slot_ne (by decide))]; exact hl⟩)
  have hfr_20_31 : ∀ k, (∀ j : Nat, j < 6 → k ≠ stackBase + j) → h31 k = h20 k := fun k hall => by
    rw [ff0 k (hall 0 (by decide)), ff1 k (hall 1 (by decide)), ff2 k (hall 2 (by decide)),
        ff3 k (hall 3 (by decide)), ff4 k (hall 4 (by decide)), ff5 k (hall 5 (by decide)),
        fz5 k (hall 5 (by decide)), fz4 k (hall 4 (by decide)), fz3 k (hall 3 (by decide)),
        fz2 k (hall 2 (by decide)), fz1 k (hall 1 (by decide))]
  have hsf31 : stackFresh h31 stackBase 7 := by
    intro j hj
    have hc : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hn0'
    · rw [ff0 _ (slot_ne (by decide))]; exact hn1'
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide))]; exact hn2'
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide))]; exact hn3'
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide)), ff3 _ (slot_ne (by decide))]; exact hn4'
    · rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide)), ff3 _ (slot_ne (by decide)), ff4 _ (slot_ne (by decide))]; exact hn5'
    · rw [hfr_20_31 _ (fun m hm => slot_ne (by omega))]; simpa only [Nat.add_zero] using hsf20 0 (by decide)
  refine ⟨c_ok ||| c_fl, h31, ?_, feAlloc_of_frame hout20 (hfr_20_31 _ (fun m hm => hne_out m (by omega))),
    hsf31, fun k hk => by
      by_cases hslot : ∃ j : Nat, j < 7 ∧ k = stackBase + j
      · rcases hslot with ⟨j, hj, rfl⟩; rw [hsf31 j hj, hsf j hj]
      · have hall : ∀ j : Nat, j < 6 → k ≠ stackBase + j := fun j hj e => hslot ⟨j, by omega, e⟩
        rw [hfr_20_31 k hall, fabs k hk, hfr_0_19 k hall],
    feAt_of_frame hoAt20 (hfr_20_31 _ (fun m hm => hne_out m (by omega)))⟩
  unfold field_fe_carry_sqrt_ratio_m1
  dsimp only [roP, wP, t1P, t2P, t3P, bP] at hmw hchain hcsq hcmul htb_b hcu hnegu hnegui heq1 heq2 heq3 hrp hca habs hz1 hz2 hz3 hz4 hz5
  simp only [hro, haw, hmw, hat1, hat2, hat3, bind_ok_eq]
  rw [hchain]; unfold field_fe_relax_cast
  simp only [pure_bind_eq, bind_ok_eq, hab, hcsq, hcmul, htb_b, hcu, hnegu, hnegui, heq1, heq2, heq3,
    hrp, hca, habs, hz1, hz2, hz3, hz4, hz5, hf5, hf4, hf3, hf2, hf1, hf0]; rfl

private theorem fe_carry_inv_one_exact (h : SepHeap) (stackBase : AllocId) (out1 arg1 : Ptr)
    (hsf : stackFresh h stackBase 9) (hout : feAlloc h out1) (ha : feAt h arg1 1 0 0 0 0) :
    ∃ h', field_fe_carry_inv h stackBase out1 arg1 = .ok h' ∧ feAlloc h' out1 ∧
      stackFresh h' stackBase 9 ∧ (∀ k ≠ out1.alloc, h' k = h k) ∧
      feAt h' out1 2251799813685230 2251799813685247 2251799813685247 2251799813685247 2251799813685247 := by
  have hne_out : ∀ j : Nat, j < 9 → out1.alloc ≠ stackBase + j := fun j hj => feAlloc_ne_of_none hout (hsf j hj)
  have hne_arg : ∀ j : Nat, j < 9 → arg1.alloc ≠ stackBase + j := fun j hj => feAt_ne_of_none ha (hsf j hj)
  obtain ⟨h1, hro, hroA, hroAt, fro⟩ := allocConstU64Arr_5_spec (1 : U64) 0 0 0 0 (hsf 0 (by decide))
  let roP : Ptr := { alloc := stackBase + 0, offset := (0 : I64) }
  obtain ⟨h2, ha1, ⟨blk1, hl1, hsz1⟩, fa1⟩ := allocBlock_spec (h := h1) (id := stackBase + 1) (sz := 40)
    (by rw [fro _ (slot_ne (by decide))]; exact hsf 1 (by decide))
  let tmp1 : Ptr := { alloc := stackBase + 1, offset := (0 : I64) }
  obtain ⟨h3, hsq1, ht1A3, fsq1, ht1At3⟩ :=
    fe_carry_square_one_exact h2 tmp1 arg1 ⟨rfl, blk1, hl1, by omega⟩
      (feAt_of_frame ha ((fa1 _ (hne_arg 1 (by decide))).trans (fro _ (hne_arg 0 (by decide)))))
  have hsf3 : stackFresh h3 (stackBase + 2) 7 := fun j hj => by
    rw [Nat.add_assoc, fsq1 _ (slot_ne (by omega)), fa1 _ (slot_ne (by omega)), fro _ (slot_ne (by omega))]
    exact hsf (2 + j) (by omega)
  obtain ⟨_, h4, hsqrt, ht1A4, hsf4, fsqrt, ht1At4⟩ :=
    fe_carry_sqrt_ratio_m1_one_exact h3 (stackBase + 2) tmp1 roP tmp1 hsf3 ht1A3
      (feAt_of_frame hroAt ((fsq1 _ (slot_ne (by decide))).trans (fa1 _ (slot_ne (by decide))))) ht1At3
  obtain ⟨h5, hsq2, ht1A5, fsq2, ht1At5⟩ := fe_carry_square_pm1_exact h4 tmp1 tmp1 ht1A4 ht1At4
  have hfr_05 : ∀ k, k ≠ stackBase + 0 → k ≠ stackBase + 1 → h5 k = h k := fun k h0 h1' => by
    rw [fsq2 k h1', fsqrt k h1', fsq1 k h1', fa1 k h1', fro k h0]
  obtain ⟨h6, hmul, hout6, fmul, houtAt6⟩ :=
    fe_carry_mul_pp1_one_exact h5 out1 tmp1 arg1
      (feAlloc_of_frame hout (hfr_05 _ (hne_out 0 (by decide)) (hne_out 1 (by decide))))
      ht1At5 (feAt_of_frame ha (hfr_05 _ (hne_arg 0 (by decide)) (hne_arg 1 (by decide))))
  obtain ⟨h7, hz, ⟨bz, hlz, _⟩, fz⟩ := zeroBytes_spec (p := tmp1) (n := 40) rfl
    (feAlloc_of_frame ht1A5 (fmul _ (hne_out 1 (by decide)).symm)).2
  obtain ⟨h8, hf1, hn1, ff1⟩ := freeBlock_spec (h := h7) (id := stackBase + 1) ⟨bz, hlz⟩
  obtain ⟨h9, hf0, hn0, ff0⟩ := freeBlock_spec (h := h8) (id := stackBase + 0)
    (let ⟨_, b, hl, _⟩ := hroA; ⟨b, by rw [ff1 _ (slot_ne (by decide)), fz _ (slot_ne (by decide)), fmul _ (hne_out 0 (by decide)).symm, fsq2 _ (slot_ne (by decide)), fsqrt _ (slot_ne (by decide)), fsq1 _ (slot_ne (by decide)), fa1 _ (slot_ne (by decide))]; exact hl⟩)
  have hfr_69 : ∀ k, k ≠ stackBase + 0 → k ≠ stackBase + 1 → h9 k = h6 k := fun k h0 h1' => by
    rw [ff0 k h0, ff1 k h1', fz k h1']
  have hsf9 : stackFresh h9 stackBase 9 := by
    intro j hj
    match j with
    | 0 => exact hn0
    | 1 => rw [ff0 _ (slot_ne (by decide))]; exact hn1
    | m + 2 =>
      rw [hfr_69 _ (slot_ne (by omega)) (slot_ne (by omega)), fmul _ (hne_out (m + 2) hj).symm,
          fsq2 _ (slot_ne (by omega)), show stackBase + (m + 2) = stackBase + 2 + m by rw [Nat.add_comm m 2, Nat.add_assoc]]
      exact hsf4 m (by omega)
  refine ⟨h9, ?_, feAlloc_of_frame hout6 (hfr_69 _ (hne_out 0 (by decide)) (hne_out 1 (by decide))),
    hsf9, fun k hk => by
      by_cases h0 : k = stackBase + 0
      · rw [h0, hn0, hsf 0 (by decide)]
      · by_cases h1' : k = stackBase + 1
        · rw [h1', ff0 _ (slot_ne (by decide)), hn1, hsf 1 (by decide)]
        · rw [hfr_69 k h0 h1', fmul k hk, hfr_05 k h0 h1'],
    feAt_of_frame houtAt6 (hfr_69 _ (hne_out 0 (by decide)) (hne_out 1 (by decide)))⟩
  unfold field_fe_carry_inv field_fe_relax_cast
  dsimp only [roP, tmp1] at hsq1 hsqrt hsq2 hmul hz
  simp only [hro, ha1, hsq1, hsqrt, hsq2, hmul, hz, hf1, hf0, pure_bind_eq, bind_ok_eq]; rfl

private theorem ge_identity_exact_spec (h : SepHeap) (ge : Group_Element) (hge : geAlloc h ge) :
    ∃ h', ge_identity h ge = .ok h' ∧ geAlloc h' ge ∧
      (∀ k, ¬ geAllocMem ge k → h' k = h k) ∧
      feAt h' ge.x 0 0 0 0 0 ∧ feAt h' ge.y 1 0 0 0 0 ∧
      feAt h' ge.z 1 0 0 0 0 ∧ feAt h' ge.t 0 0 0 0 0 := by
  rcases hge with ⟨hdisj, hx, hy, hz, ht⟩
  obtain ⟨h1, h1e, hx1, f1, hxAt1⟩ := field_fe_zero_spec h ge.x hx
  obtain ⟨h2, h2e, hy2, f2, hyAt2⟩ := field_fe_one_spec h1 ge.y (feAlloc_of_frame hy (f1 _ hdisj.1.symm))
  obtain ⟨h3, h3e, hz3, f3, hzAt3⟩ := field_fe_one_spec h2 ge.z (feAlloc_of_frame hz ((f2 _ hdisj.2.2.2.1.symm).trans (f1 _ hdisj.2.1.symm)))
  obtain ⟨h4, h4e, ht4, f4, htAt4⟩ := field_fe_zero_spec h3 ge.t (feAlloc_of_frame ht ((f3 _ hdisj.2.2.2.2.2.symm).trans ((f2 _ hdisj.2.2.2.2.1.symm).trans (f1 _ hdisj.2.2.1.symm))))
  refine ⟨h4, ?_,
    ⟨hdisj, feAlloc_of_frame hx1 ((f4 _ hdisj.2.2.1).trans ((f3 _ hdisj.2.1).trans (f2 _ hdisj.1))),
     feAlloc_of_frame hy2 ((f4 _ hdisj.2.2.2.2.1).trans (f3 _ hdisj.2.2.2.1)),
     feAlloc_of_frame hz3 (f4 _ hdisj.2.2.2.2.2), ht4⟩,
    fun k hk => by
      have hnx : k ≠ ge.x.alloc := fun e => hk (Or.inl e)
      have hny : k ≠ ge.y.alloc := fun e => hk (Or.inr (Or.inl e))
      have hnz : k ≠ ge.z.alloc := fun e => hk (Or.inr (Or.inr (Or.inl e)))
      have hnt : k ≠ ge.t.alloc := fun e => hk (Or.inr (Or.inr (Or.inr e)))
      rw [f4 k hnt, f3 k hnz, f2 k hny, f1 k hnx],
    feAt_of_frame hxAt1.1 ((f4 _ hdisj.2.2.1).trans ((f3 _ hdisj.2.1).trans (f2 _ hdisj.1))),
    feAt_of_frame hyAt2.1 ((f4 _ hdisj.2.2.2.2.1).trans (f3 _ hdisj.2.2.2.1)),
    feAt_of_frame hzAt3.1 (f4 _ hdisj.2.2.2.2.2), htAt4.1⟩
  unfold ge_identity; simp only [h1e, h2e, h3e, h4e, bind_ok_eq]; rfl

private theorem ge_negate_zero_exact_spec (h : SepHeap) (ge a : Group_Element)
    (hge : geAlloc h ge)
    (hax : feAt h a.x 0 0 0 0 0) (hay : feAt h a.y 1 0 0 0 0)
    (haz : feAt h a.z 1 0 0 0 0) (hat : feAt h a.t 0 0 0 0 0)
    (hrel : ge = a ∨ geDisjointFrom ge (geAllocMem a)) :
    ∃ h', ge_negate h ge a = .ok h' ∧ geAlloc h' ge ∧
      (∀ k, ¬ geAllocMem ge k → h' k = h k) ∧
      feAt h' ge.x 2251799813685229 2251799813685247 2251799813685247 2251799813685247 2251799813685247 ∧
      feAt h' ge.y 1 0 0 0 0 ∧ feAt h' ge.z 1 0 0 0 0 ∧
      feAt h' ge.t 2251799813685229 2251799813685247 2251799813685247 2251799813685247 2251799813685247 := by
  rcases hge with ⟨hdisj, hx, hy, hz, ht⟩
  have hnay_x : a.y.alloc ≠ ge.x.alloc := by rcases hrel with rfl | hd; exact hdisj.1.symm; exact fun e => hd.1 (e ▸ Or.inr (Or.inl rfl))
  have hnaz_x : a.z.alloc ≠ ge.x.alloc := by rcases hrel with rfl | hd; exact hdisj.2.1.symm; exact fun e => hd.1 (e ▸ Or.inr (Or.inr (Or.inl rfl)))
  have hnaz_y : a.z.alloc ≠ ge.y.alloc := by rcases hrel with rfl | hd; exact hdisj.2.2.2.1.symm; exact fun e => hd.2.1 (e ▸ Or.inr (Or.inr (Or.inl rfl)))
  have hnat_x : a.t.alloc ≠ ge.x.alloc := by rcases hrel with rfl | hd; exact hdisj.2.2.1.symm; exact fun e => hd.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  have hnat_y : a.t.alloc ≠ ge.y.alloc := by rcases hrel with rfl | hd; exact hdisj.2.2.2.2.1.symm; exact fun e => hd.2.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  have hnat_z : a.t.alloc ≠ ge.z.alloc := by rcases hrel with rfl | hd; exact hdisj.2.2.2.2.2.symm; exact fun e => hd.2.2.1 (e ▸ Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨h1, h1e, hx1, f1, hxAt1⟩ := fe_carry_opp_zero_exact h ge.x a.x hx hax
  obtain ⟨h2, h2e, hy2, f2, hyAt2⟩ := field_fe_set_spec h1 ge.y a.y 1 0 0 0 0 (feAlloc_of_frame hy (f1 _ hdisj.1.symm)) (feAt_of_frame hay (f1 _ hnay_x))
  obtain ⟨h3, h3e, hz3, f3, hzAt3⟩ := field_fe_set_spec h2 ge.z a.z 1 0 0 0 0 (feAlloc_of_frame hz ((f2 _ hdisj.2.2.2.1.symm).trans (f1 _ hdisj.2.1.symm))) (feAt_of_frame haz ((f2 _ hnaz_y).trans (f1 _ hnaz_x)))
  obtain ⟨h4, h4e, ht4, f4, htAt4⟩ := fe_carry_opp_zero_exact h3 ge.t a.t (feAlloc_of_frame ht ((f3 _ hdisj.2.2.2.2.2.symm).trans ((f2 _ hdisj.2.2.2.2.1.symm).trans (f1 _ hdisj.2.2.1.symm)))) (feAt_of_frame hat ((f3 _ hnat_z).trans ((f2 _ hnat_y).trans (f1 _ hnat_x))))
  refine ⟨h4, ?_,
    ⟨hdisj, feAlloc_of_frame hx1 ((f4 _ hdisj.2.2.1).trans ((f3 _ hdisj.2.1).trans (f2 _ hdisj.1))),
     feAlloc_of_frame hy2 ((f4 _ hdisj.2.2.2.2.1).trans (f3 _ hdisj.2.2.2.1)),
     feAlloc_of_frame hz3 (f4 _ hdisj.2.2.2.2.2), ht4⟩,
    fun k hk => by
      have hnx : k ≠ ge.x.alloc := fun e => hk (Or.inl e)
      have hny : k ≠ ge.y.alloc := fun e => hk (Or.inr (Or.inl e))
      have hnz : k ≠ ge.z.alloc := fun e => hk (Or.inr (Or.inr (Or.inl e)))
      have hnt : k ≠ ge.t.alloc := fun e => hk (Or.inr (Or.inr (Or.inr e)))
      rw [f4 k hnt, f3 k hnz, f2 k hny, f1 k hnx],
    feAt_of_frame hxAt1 ((f4 _ hdisj.2.2.1).trans ((f3 _ hdisj.2.1).trans (f2 _ hdisj.1))),
    feAt_of_frame hyAt2 ((f4 _ hdisj.2.2.2.2.1).trans (f3 _ hdisj.2.2.2.1)),
    feAt_of_frame hzAt3 (f4 _ hdisj.2.2.2.2.2), htAt4⟩
  unfold ge_negate; simp only [h1e, h2e, h3e, h4e, bind_ok_eq]; rfl

private theorem ge_generator_exact_spec (h : SepHeap) (stackBase : AllocId) (ge : Group_Element)
    (hsf : stackFresh h stackBase 4) (hge : geAlloc h ge) :
    ∃ h', ge_generator h stackBase ge = .ok h' ∧ geAlloc h' ge ∧ stackFresh h' stackBase 4 ∧
      (∀ k, ¬ geAllocMem ge k → h' k = h k) ∧
      feAt h' ge.x 1738742601995546 1146398526822698 2070867633025821 562264141797630 587772402128613 ∧
      feAt h' ge.y 1801439850948184 1351079888211148 450359962737049 900719925474099 1801439850948198 ∧
      feAt h' ge.z 1 0 0 0 0 ∧
      feAt h' ge.t 1841354044333475 16398895984059 755974180946558 900171276175154 1821297809914039 := by
  have hne : ∀ j : Nat, j < 4 → ¬ geAllocMem ge (stackBase + j) := fun j hj => geAlloc_ne_of_none hge (hsf j hj)
  rcases hge with ⟨hdisj, hx, hy, hz, ht⟩
  obtain ⟨h1, hr0, ha0, hAt0, f0⟩ := allocConstU64Arr_5_spec (h := h) (id := stackBase + 0)
    1738742601995546 1146398526822698 2070867633025821 562264141797630 587772402128613 (hsf 0 (by decide))
  obtain ⟨h2, hr1, ha1, hAt1, f1⟩ := allocConstU64Arr_5_spec (h := h1) (id := stackBase + 1)
    1801439850948184 1351079888211148 450359962737049 900719925474099 1801439850948198
    (by rw [f0 _ (slot_ne (by decide))]; exact hsf 1 (by decide))
  obtain ⟨h3, hr2, ha2, hAt2, f2⟩ := allocConstU64Arr_5_spec (h := h2) (id := stackBase + 2)
    1 0 0 0 0 (by rw [f1 _ (slot_ne (by decide)), f0 _ (slot_ne (by decide))]; exact hsf 2 (by decide))
  obtain ⟨h4, hr3, ha3, hAt3, f3⟩ := allocConstU64Arr_5_spec (h := h3) (id := stackBase + 3)
    1841354044333475 16398895984059 755974180946558 900171276175154 1821297809914039
    (by rw [f2 _ (slot_ne (by decide)), f1 _ (slot_ne (by decide)), f0 _ (slot_ne (by decide))]; exact hsf 3 (by decide))
  have hfr04 : ∀ k, (∀ j : Nat, j < 4 → k ≠ stackBase + j) → h4 k = h k := fun k hk => by
    rw [f3 k (hk 3 (by decide)), f2 k (hk 2 (by decide)), f1 k (hk 1 (by decide)), f0 k (hk 0 (by decide))]
  have hnx : ∀ j : Nat, j < 4 → ge.x.alloc ≠ stackBase + j := fun j hj e => hne j hj (Or.inl e.symm)
  have hny : ∀ j : Nat, j < 4 → ge.y.alloc ≠ stackBase + j := fun j hj e => hne j hj (Or.inr (Or.inl e.symm))
  have hnz : ∀ j : Nat, j < 4 → ge.z.alloc ≠ stackBase + j := fun j hj e => hne j hj (Or.inr (Or.inr (Or.inl e.symm)))
  have hnt : ∀ j : Nat, j < 4 → ge.t.alloc ≠ stackBase + j := fun j hj e => hne j hj (Or.inr (Or.inr (Or.inr e.symm)))
  obtain ⟨h5, hsx, hx5, fsx, hxAt5⟩ := field_fe_set_spec h4 ge.x { alloc := stackBase + 0, offset := 0 }
    1738742601995546 1146398526822698 2070867633025821 562264141797630 587772402128613
    (feAlloc_of_frame hx (hfr04 _ hnx)) (feAt_of_frame hAt0 ((f3 _ (slot_ne (by decide))).trans ((f2 _ (slot_ne (by decide))).trans (f1 _ (slot_ne (by decide))))))
  obtain ⟨h6, hsy, hy6, fsy, hyAt6⟩ := field_fe_set_spec h5 ge.y { alloc := stackBase + 1, offset := 0 }
    1801439850948184 1351079888211148 450359962737049 900719925474099 1801439850948198
    (feAlloc_of_frame hy ((fsx _ hdisj.1.symm).trans (hfr04 _ hny)))
    (feAt_of_frame hAt1 ((fsx _ (hnx 1 (by decide)).symm).trans ((f3 _ (slot_ne (by decide))).trans (f2 _ (slot_ne (by decide))))))
  obtain ⟨h7, hsz, hz7, fsz, hzAt7⟩ := field_fe_set_spec h6 ge.z { alloc := stackBase + 2, offset := 0 }
    1 0 0 0 0
    (feAlloc_of_frame hz ((fsy _ hdisj.2.2.2.1.symm).trans ((fsx _ hdisj.2.1.symm).trans (hfr04 _ hnz))))
    (feAt_of_frame hAt2 ((fsy _ (hny 2 (by decide)).symm).trans ((fsx _ (hnx 2 (by decide)).symm).trans (f3 _ (slot_ne (by decide))))))
  obtain ⟨h8, hst, ht8, fst, htAt8⟩ := field_fe_set_spec h7 ge.t { alloc := stackBase + 3, offset := 0 }
    1841354044333475 16398895984059 755974180946558 900171276175154 1821297809914039
    (feAlloc_of_frame ht ((fsz _ hdisj.2.2.2.2.2.symm).trans ((fsy _ hdisj.2.2.2.2.1.symm).trans ((fsx _ hdisj.2.2.1.symm).trans (hfr04 _ hnt)))))
    (feAt_of_frame hAt3 ((fsz _ (hnz 3 (by decide)).symm).trans ((fsy _ (hny 3 (by decide)).symm).trans (fsx _ (hnx 3 (by decide)).symm))))
  have hfr48 : ∀ k, ¬ geAllocMem ge k → h8 k = h4 k := fun k hk => by
    rw [fst k (fun e => hk (Or.inr (Or.inr (Or.inr e)))), fsz k (fun e => hk (Or.inr (Or.inr (Or.inl e)))),
        fsy k (fun e => hk (Or.inr (Or.inl e))), fsx k (fun e => hk (Or.inl e))]
  obtain ⟨h9, hf3, hn3, ff3⟩ := freeBlock_spec (h := h8) (id := stackBase + 3)
    (let ⟨_, b, hl, _⟩ := ha3; ⟨b, by rw [hfr48 _ (hne 3 (by decide))]; exact hl⟩)
  obtain ⟨h10, hf2, hn2, ff2⟩ := freeBlock_spec (h := h9) (id := stackBase + 2)
    (let ⟨_, b, hl, _⟩ := ha2; ⟨b, by rw [ff3 _ (slot_ne (by decide)), hfr48 _ (hne 2 (by decide)), f3 _ (slot_ne (by decide))]; exact hl⟩)
  obtain ⟨h11, hf1, hn1, ff1⟩ := freeBlock_spec (h := h10) (id := stackBase + 1)
    (let ⟨_, b, hl, _⟩ := ha1; ⟨b, by rw [ff2 _ (slot_ne (by decide)), ff3 _ (slot_ne (by decide)), hfr48 _ (hne 1 (by decide)), f3 _ (slot_ne (by decide)), f2 _ (slot_ne (by decide))]; exact hl⟩)
  obtain ⟨h12, hf0, hn0, ff0⟩ := freeBlock_spec (h := h11) (id := stackBase + 0)
    (let ⟨_, b, hl, _⟩ := ha0; ⟨b, by rw [ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide)), ff3 _ (slot_ne (by decide)), hfr48 _ (hne 0 (by decide)), f3 _ (slot_ne (by decide)), f2 _ (slot_ne (by decide)), f1 _ (slot_ne (by decide))]; exact hl⟩)
  have hfr812 : ∀ k, (∀ j : Nat, j < 4 → k ≠ stackBase + j) → h12 k = h8 k := fun k hk => by
    rw [ff0 k (hk 0 (by decide)), ff1 k (hk 1 (by decide)), ff2 k (hk 2 (by decide)), ff3 k (hk 3 (by decide))]
  have hsf12 : stackFresh h12 stackBase 4 := by
    intro j hj
    match j with
    | 0 => exact hn0
    | 1 => rw [ff0 _ (slot_ne (by decide))]; exact hn1
    | 2 => rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide))]; exact hn2
    | 3 => rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide))]; exact hn3
  refine ⟨h12, ?_,
    ⟨hdisj, feAlloc_of_frame hx5 ((hfr812 _ hnx).trans ((fst _ hdisj.2.2.1).trans ((fsz _ hdisj.2.1).trans (fsy _ hdisj.1)))),
     feAlloc_of_frame hy6 ((hfr812 _ hny).trans ((fst _ hdisj.2.2.2.2.1).trans (fsz _ hdisj.2.2.2.1))),
     feAlloc_of_frame hz7 ((hfr812 _ hnz).trans (fst _ hdisj.2.2.2.2.2)),
     feAlloc_of_frame ht8 (hfr812 _ hnt)⟩, hsf12,
    fun k hk => by
      by_cases h0 : k = stackBase + 0
      · rw [h0, hn0, hsf 0 (by decide)]
      · by_cases h1' : k = stackBase + 1
        · rw [h1', ff0 _ (slot_ne (by decide)), hn1, hsf 1 (by decide)]
        · by_cases h2' : k = stackBase + 2
          · rw [h2', ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), hn2, hsf 2 (by decide)]
          · by_cases h3' : k = stackBase + 3
            · rw [h3', ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide)), hn3, hsf 3 (by decide)]
            · have hall : ∀ j : Nat, j < 4 → k ≠ stackBase + j := fun j hj => by
                match j with
                | 0 => exact h0
                | 1 => exact h1'
                | 2 => exact h2'
                | 3 => exact h3'
              rw [hfr812 k hall, hfr48 k hk, hfr04 k hall],
    feAt_of_frame hxAt5 ((hfr812 _ hnx).trans ((fst _ hdisj.2.2.1).trans ((fsz _ hdisj.2.1).trans (fsy _ hdisj.1)))),
    feAt_of_frame hyAt6 ((hfr812 _ hny).trans ((fst _ hdisj.2.2.2.2.1).trans (fsz _ hdisj.2.2.2.1))),
    feAt_of_frame hzAt7 ((hfr812 _ hnz).trans (fst _ hdisj.2.2.2.2.2)),
    feAt_of_frame htAt8 (hfr812 _ hnt)⟩
  unfold ge_generator ge_set
  simp only [hr0, hr1, hr2, hr3, hsx, hsy, hsz, hst, hf3, hf2, hf1, hf0, pure_bind_eq, bind_ok_eq]; rfl

private theorem ge_bytes_z1_exact_spec (h : SepHeap) (stackBase : AllocId) (ge : Group_Element) (dst : Ptr)
    (x0 x1 x2 x3 x4 y0 y1 y2 y3 y4 rx0 rx1 rx2 rx3 rx4 : U64)
    (hsf : stackFresh h stackBase 12) (hdst : bytes32Alloc h dst)
    (hx : feAt h ge.x x0 x1 x2 x3 x4) (hy : feAt h ge.y y0 y1 y2 y3 y4)
    (hz : feAt h ge.z 1 0 0 0 0) (hyTB : TightBound y0 y1 y2 y3 y4)
    (hmulx : ∀ (hm : SepHeap) (outP aP bP : Ptr), feAlloc hm outP →
      feAt hm aP x0 x1 x2 x3 x4 →
      feAt hm bP 2251799813685230 2251799813685247 2251799813685247 2251799813685247 2251799813685247 →
      ∃ hm', field_fe_carry_mul hm outP aP bP = .ok hm' ∧ feAlloc hm' outP ∧
        (∀ k ≠ outP.alloc, hm' k = hm k) ∧ feAt hm' outP rx0 rx1 rx2 rx3 rx4) :
    ∃ h', ge_bytes h stackBase ge (dst, (32 : I64)) = .ok h' ∧
      bytes32Alloc h' dst ∧ stackFresh h' stackBase 12 ∧ (∀ k ≠ dst.alloc, h' k = h k) ∧
      ∃ bs : Fin 32 → U8, bytes32At h' dst bs ∧
        evalBytes32 (maskTopBit32 bs) = eval51 y0 y1 y2 y3 y4 % p25519 ∧
        (bs ⟨31, by decide⟩).toNat / 128 = rx0.toNat % 2 := by
  have hne_dst : ∀ j : Nat, j < 12 → dst.alloc ≠ stackBase + j := fun j hj e => by
    rcases hdst with ⟨_, b, hl, _⟩; rw [e, hsf j hj] at hl; cases hl
  have hne_x : ∀ j : Nat, j < 12 → ge.x.alloc ≠ stackBase + j := fun j hj => feAt_ne_of_none hx (hsf j hj)
  have hne_y : ∀ j : Nat, j < 12 → ge.y.alloc ≠ stackBase + j := fun j hj => feAt_ne_of_none hy (hsf j hj)
  have hne_z : ∀ j : Nat, j < 12 → ge.z.alloc ≠ stackBase + j := fun j hj => feAt_ne_of_none hz (hsf j hj)
  obtain ⟨h1, ha0, ⟨bx, hlx, hszx⟩, f0⟩ := allocBlock_spec (h := h) (id := stackBase + 0) (sz := 40) (hsf 0 (by decide))
  obtain ⟨h2, ha1, ⟨by_, hly, hszy⟩, f1⟩ := allocBlock_spec (h := h1) (id := stackBase + 1) (sz := 40) (by rw [f0 _ (slot_ne (by decide))]; exact hsf 1 (by decide))
  obtain ⟨h3, ha2, ⟨bz, hlz, hszz⟩, f2⟩ := allocBlock_spec (h := h2) (id := stackBase + 2) (sz := 40) (by rw [f1 _ (slot_ne (by decide)), f0 _ (slot_ne (by decide))]; exact hsf 2 (by decide))
  let xP : Ptr := { alloc := stackBase + 0, offset := 0 }
  let yP : Ptr := { alloc := stackBase + 1, offset := 0 }
  let zP : Ptr := { alloc := stackBase + 2, offset := 0 }
  have hfr03 : ∀ k, k ≠ stackBase + 0 → k ≠ stackBase + 1 → k ≠ stackBase + 2 → h3 k = h k := fun k h0 h1' h2' => by
    rw [f2 k h2', f1 k h1', f0 k h0]
  have hsf3 : stackFresh h3 (stackBase + 3) 9 := fun j hj => by
    rw [Nat.add_assoc, hfr03 _ (slot_ne (by omega)) (slot_ne (by omega)) (slot_ne (by omega))]
    exact hsf (3 + j) (by omega)
  obtain ⟨h4, hinv, hzP4, hsf4, finv, hzInvAt4⟩ :=
    fe_carry_inv_one_exact h3 (stackBase + 3) zP ge.z hsf3 ⟨rfl, bz, hlz, by omega⟩
      (feAt_of_frame hz (hfr03 _ (hne_z 0 (by decide)) (hne_z 1 (by decide)) (hne_z 2 (by decide))))
  obtain ⟨h5, hmx, hxP5, fmx, hxAt5⟩ :=
    hmulx h4 xP ge.x zP
      ⟨rfl, bx, by rw [finv _ (slot_ne (by decide)), f2 _ (slot_ne (by decide)), f1 _ (slot_ne (by decide))]; exact hlx, by omega⟩
      (feAt_of_frame hx ((finv _ (hne_x 2 (by decide))).trans (hfr03 _ (hne_x 0 (by decide)) (hne_x 1 (by decide)) (hne_x 2 (by decide)))))
      hzInvAt4
  have hpp1LB : LooseBound (2251799813685230 : U64) 2251799813685247 2251799813685247 2251799813685247 2251799813685247 :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨h6, hmy, hyP6, fmy, ry0, ry1, ry2, ry3, ry4, hyAt6, hyTB6, hyVal6⟩ :=
    field_fe_carry_mul_spec h5 yP ge.y zP y0 y1 y2 y3 y4
      2251799813685230 2251799813685247 2251799813685247 2251799813685247 2251799813685247
      ⟨rfl, by_, by rw [fmx _ (slot_ne (by decide)), finv _ (slot_ne (by decide)), f2 _ (slot_ne (by decide))]; exact hly, by omega⟩
      (feAt_of_frame hy ((fmx _ (hne_y 0 (by decide))).trans ((finv _ (hne_y 2 (by decide))).trans (hfr03 _ (hne_y 0 (by decide)) (hne_y 1 (by decide)) (hne_y 2 (by decide))))))
      (feAt_of_frame hzInvAt4 (fmx _ (slot_ne (by decide)))) (tight_to_loose hyTB) hpp1LB
  have hfr06 : ∀ k, k ≠ stackBase + 0 → k ≠ stackBase + 1 → k ≠ stackBase + 2 → h6 k = h k := fun k h0 h1' h2' => by
    rw [fmy k h1', fmx k h0, finv k h2', hfr03 k h0 h1' h2']
  obtain ⟨h7, htb, hdst7, ftb, bsY, hbsY7, hevY, hltY⟩ :=
    field_fe_to_bytes_spec h6 dst yP ry0 ry1 ry2 ry3 ry4
      (bytes32Alloc_of_frame hdst (hfr06 _ (hne_dst 0 (by decide)) (hne_dst 1 (by decide)) (hne_dst 2 (by decide)))) hyAt6 hyTB6
  have hx0_read : readArrU64LE h7 xP 5 (0 : I64) = .ok rx0 := by
    rw [readArrU64LE_of_frame ((ftb _ (hne_dst 0 (by decide)).symm).trans (fmy _ (slot_ne (by decide))))]; exact hxAt5.1
  have hshl : u64Shl (rx0 &&& (1 : U64)) (7 : U64) = .ok ((rx0 &&& (1 : U64)) <<< (7 : U64)) := by
    unfold u64Shl; rw [ite_eq_right (fun hc => absurd hc (by decide))]
  have hbit8_eq : u64ToU8 ((rx0 &&& (1 : U64)) <<< (7 : U64)) = (u64ToU8 (rx0 &&& (1 : U64))) <<< (7 : U8) := by
    have h01 : (rx0 &&& (1 : U64)).toNat = 0 ∨ (rx0 &&& (1 : U64)).toNat = 1 := by
      rw [UInt64.toNat_and, show (1 : U64).toNat = 1 by rfl, Nat.and_one_is_mod]; omega
    rcases h01 with h0 | h1'
    · have : (rx0 &&& (1 : U64)) = (0 : U64) := UInt64.toNat_inj.mp h0; rw [this]; decide
    · have : (rx0 &&& (1 : U64)) = (1 : U64) := UInt64.toNat_inj.mp h1'; rw [this]; decide
  have hbit_or : u64ToU8 (rx0 &&& (1 : U64)) = (0 : U8) ∨ u64ToU8 (rx0 &&& (1 : U64)) = (1 : U8) := by
    have h01 : (rx0 &&& (1 : U64)).toNat = 0 ∨ (rx0 &&& (1 : U64)).toNat = 1 := by
      rw [UInt64.toNat_and, show (1 : U64).toNat = 1 by rfl, Nat.and_one_is_mod]; omega
    rcases h01 with h0 | h1'
    · left; have : (rx0 &&& (1 : U64)) = (0 : U64) := UInt64.toNat_inj.mp h0; rw [this]; decide
    · right; have : (rx0 &&& (1 : U64)) = (1 : U64) := UInt64.toNat_inj.mp h1'; rw [this]; decide
  have hbit_nat : (u64ToU8 (rx0 &&& (1 : U64))).toNat = rx0.toNat % 2 := by
    unfold u64ToU8; rw [UInt64.toNat_toUInt8, UInt64.toNat_and, show (1 : U64).toNat = 1 by rfl, Nat.and_one_is_mod]
    have : rx0.toNat % 2 < 256 := by omega
    exact Nat.mod_eq_of_lt this
  have hhold : readArrByte h7 dst 32 (31 : I64) = .ok (bsY ⟨31, by decide⟩) := hbsY7 ⟨31, by decide⟩
  obtain ⟨h8, hwb, hdst8, hbs8, fwb⟩ :=
    writeArrByte_32_step hdst7 hbsY7 (j := 31) (v := bsY ⟨31, by decide⟩ ||| u64ToU8 ((rx0 &&& (1 : U64)) <<< (7 : U64))) (by decide)
  have hxP8 := feAlloc_of_frame hxP5 ((fwb _ (hne_dst 0 (by decide)).symm).trans ((ftb _ (hne_dst 0 (by decide)).symm).trans (fmy _ (slot_ne (by decide)))))
  have hyP8 := feAlloc_of_frame hyP6 ((fwb _ (hne_dst 1 (by decide)).symm).trans (ftb _ (hne_dst 1 (by decide)).symm))
  have hzP8 := feAlloc_of_frame hzP4 ((fwb _ (hne_dst 2 (by decide)).symm).trans ((ftb _ (hne_dst 2 (by decide)).symm).trans ((fmy _ (slot_ne (by decide))).trans (fmx _ (slot_ne (by decide))))))
  obtain ⟨h9, hzx, ⟨bzx, hlzx, _⟩, fzx⟩ := zeroBytes_spec (p := xP) (n := 40) rfl hxP8.2
  obtain ⟨h10, hzy, ⟨bzy, hlzy, _⟩, fzy⟩ := zeroBytes_spec (p := yP) (n := 40) rfl (feAlloc_of_frame hyP8 (fzx _ (slot_ne (by decide)))).2
  obtain ⟨h11, hzz, ⟨bzz, hlzz, _⟩, fzz⟩ := zeroBytes_spec (p := zP) (n := 40) rfl (feAlloc_of_frame hzP8 ((fzy _ (slot_ne (by decide))).trans (fzx _ (slot_ne (by decide))))).2
  obtain ⟨h12, hf2, hn2, ff2⟩ := freeBlock_spec (h := h11) (id := stackBase + 2) ⟨bzz, hlzz⟩
  obtain ⟨h13, hf1, hn1, ff1⟩ := freeBlock_spec (h := h12) (id := stackBase + 1) ⟨bzy, by rw [ff2 _ (slot_ne (by decide)), fzz _ (slot_ne (by decide))]; exact hlzy⟩
  obtain ⟨h14, hf0, hn0, ff0⟩ := freeBlock_spec (h := h13) (id := stackBase + 0) ⟨bzx, by rw [ff1 _ (slot_ne (by decide)), ff2 _ (slot_ne (by decide)), fzz _ (slot_ne (by decide)), fzy _ (slot_ne (by decide))]; exact hlzx⟩
  have hfr814 : ∀ k, k ≠ stackBase + 0 → k ≠ stackBase + 1 → k ≠ stackBase + 2 → h14 k = h8 k := fun k h0 h1' h2' => by
    rw [ff0 k h0, ff1 k h1', ff2 k h2', fzz k h2', fzy k h1', fzx k h0]
  have hsf14 : stackFresh h14 stackBase 12 := by
    intro j hj
    match j with
    | 0 => exact hn0
    | 1 => rw [ff0 _ (slot_ne (by decide))]; exact hn1
    | 2 => rw [ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide))]; exact hn2
    | m + 3 =>
      rw [hfr814 _ (slot_ne (by omega)) (slot_ne (by omega)) (slot_ne (by omega)),
          fwb _ (hne_dst (m + 3) hj).symm, ftb _ (hne_dst (m + 3) hj).symm,
          fmy _ (slot_ne (by omega)), fmx _ (slot_ne (by omega)),
          show stackBase + (m + 3) = stackBase + 3 + m by rw [Nat.add_comm m 3, Nat.add_assoc]]
      exact hsf4 m (by omega)
  let bsOut : Fin 32 → U8 := fun i => if i.val = 31 then bsY ⟨31, by decide⟩ ||| u64ToU8 ((rx0 &&& (1 : U64)) <<< (7 : U64)) else bsY i
  have hb31lt : (bsY ⟨31, by decide⟩).toNat < 128 := byte31_lt_128_of_evalBytes32_lt_p25519 hltY
  have hpp1_mod : eval51 2251799813685230 2251799813685247 2251799813685247 2251799813685247 2251799813685247 % p25519 = 1 := by decide
  refine ⟨h14, ?_,
    bytes32Alloc_of_frame hdst8 (hfr814 _ (hne_dst 0 (by decide)) (hne_dst 1 (by decide)) (hne_dst 2 (by decide))),
    hsf14, fun k hk => by
      by_cases h0 : k = stackBase + 0
      · rw [h0, hn0, hsf 0 (by decide)]
      · by_cases h1' : k = stackBase + 1
        · rw [h1', ff0 _ (slot_ne (by decide)), hn1, hsf 1 (by decide)]
        · by_cases h2' : k = stackBase + 2
          · rw [h2', ff0 _ (slot_ne (by decide)), ff1 _ (slot_ne (by decide)), hn2, hsf 2 (by decide)]
          · rw [hfr814 k h0 h1' h2', fwb k hk, ftb k hk, hfr06 k h0 h1' h2'],
    bsOut, bytes32At_of_frame hbs8 (hfr814 _ (hne_dst 0 (by decide)) (hne_dst 1 (by decide)) (hne_dst 2 (by decide))), ?_, ?_⟩
  · unfold ge_bytes field_fe_relax_cast
    dsimp only [xP, yP, zP] at hinv hmx hmy htb hx0_read hzx hzy hzz
    have hlt32 : ((32 : I64) < (32 : I64)) = false := by decide
    rw [show Int64.ofInt ((31 : Nat) : Int) = (31 : I64) by decide] at hwb
    simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hlt32,
      ha0, ha1, ha2, hinv, hmx, hmy, htb, hx0_read, hshl, hhold, hwb,
      hzx, hzy, hzz, hf2, hf1, hf0, pure_bind_eq, bind_ok_eq]; rfl
  · have hmask : maskTopBit32 bsOut = bsY := by
      funext i; unfold maskTopBit32; dsimp only [bsOut]
      by_cases hi : i.val = 31
      · simp only [hi, ↓reduceIte]
        have hi' : i = ⟨31, by decide⟩ := Fin.ext hi
        rw [hi', hbit8_eq]; exact u8_or_shl7_and127 hb31lt hbit_or
      · simp only [hi, ↓reduceIte]
    rw [hmask, hevY, hyVal6, Nat.mul_mod, hpp1_mod, Nat.mul_one, Nat.mod_mod]
  · dsimp only [bsOut]; simp only [↓reduceIte]; rw [hbit8_eq, u8_or_shl7_div128 hb31lt hbit_or, hbit_nat]

private def sqPow : Nat → Nat → Nat
  | 0, x => x % p25519
  | n + 1, x => sqPow n (x * x % p25519)

private theorem sqPow_eq : ∀ (n x : Nat), sqPow n x = x ^ (2 ^ n) % p25519
  | 0, x => by simp [sqPow]
  | n + 1, x => by
    unfold sqPow
    rw [sqPow_eq n (x * x % p25519), Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod,
        ← Nat.pow_two, ← Nat.pow_mul, Nat.pow_succ']

private theorem chain_sqPow_eq {b k n a r : Nat}
    (ha : b ^ k % p25519 = a) (hsq : sqPow n a = r) :
    b ^ (k * 2 ^ n) % p25519 = r := by
  rw [Nat.pow_mul, Nat.pow_mod, ha, ← sqPow_eq, hsq]

private theorem chain_mul_eq {b k1 k2 a1 a2 r : Nat}
    (h1 : b ^ k1 % p25519 = a1) (h2 : b ^ k2 % p25519 = a2)
    (hm : (a1 * a2) % p25519 = r) :
    b ^ (k1 + k2) % p25519 = r := by
  rw [Nat.pow_add, Nat.mul_mod, h1, h2, hm]

private theorem bp_pow252_sub3_eq :
    1179684848586721590920948300312732440004175673997929717938460869841702248420 ^ (2 ^ 252 - 3) % p25519 =
      35216333520612461469877458312490462148141065629755217120621407994303620420482 := by
  let b := 1179684848586721590920948300312732440004175673997929717938460869841702248420
  have h1 : b ^ 1 % p25519 = b := by decide
  have h2 : b ^ 2 % p25519 = 20330773642481925070940657602696738164159156153184666994818133880033231731381 := by
    have := chain_sqPow_eq h1 (n := 1) (r := 20330773642481925070940657602696738164159156153184666994818133880033231731381) (by decide)
    rw [show 1 * 2 ^ 1 = 2 by decide] at this; exact this
  have h8 : b ^ 8 % p25519 = 50768525208246641178609409404448749047894179441815986204165940113085878629064 := by
    have := chain_sqPow_eq h2 (n := 2) (r := 50768525208246641178609409404448749047894179441815986204165940113085878629064) (by decide)
    rw [show 2 * 2 ^ 2 = 8 by decide] at this; exact this
  have h9 : b ^ 9 % p25519 = 15750335252817759323343867894478822836859778835933786011302838449539540185593 := by
    have := chain_mul_eq h8 h1 (r := 15750335252817759323343867894478822836859778835933786011302838449539540185593) (by decide)
    rw [show 8 + 1 = 9 by decide] at this; exact this
  have h11 : b ^ 11 % p25519 = 38031020036345967505242909206794075229669235482945186955284045178939432403919 := by
    have := chain_mul_eq h9 h2 (r := 38031020036345967505242909206794075229669235482945186955284045178939432403919) (by decide)
    rw [show 9 + 2 = 11 by decide] at this; exact this
  have h22 : b ^ 22 % p25519 = 29855073882889789131765603259855213925322380927637651939724277713551721459606 := by
    have := chain_sqPow_eq h11 (n := 1) (r := 29855073882889789131765603259855213925322380927637651939724277713551721459606) (by decide)
    rw [show 11 * 2 ^ 1 = 22 by decide] at this; exact this
  have h5 : b ^ (2 ^ 5 - 1) % p25519 = 31181978518916347378851479085537002434385902906593999165895297550864362891987 := by
    have := chain_mul_eq h22 h9 (r := 31181978518916347378851479085537002434385902906593999165895297550864362891987) (by decide)
    rw [show 22 + 9 = 2 ^ 5 - 1 by decide] at this; exact this
  have h10 : b ^ (2 ^ 10 - 1) % p25519 = 31537676146741800913709510178080607571517555966634689941634112338425024772061 := by
    have := chain_mul_eq (chain_sqPow_eq h5 (n := 5) (r := sqPow 5 31181978518916347378851479085537002434385902906593999165895297550864362891987) rfl) h5 (r := 31537676146741800913709510178080607571517555966634689941634112338425024772061) (by decide)
    rw [pow2_sub1_step 5 5] at this; exact this
  have h20 : b ^ (2 ^ 20 - 1) % p25519 = 30785291959417414924501614919888601365121520720972201896402520214562660824265 := by
    have := chain_mul_eq (chain_sqPow_eq h10 (n := 10) (r := sqPow 10 31537676146741800913709510178080607571517555966634689941634112338425024772061) rfl) h10 (r := 30785291959417414924501614919888601365121520720972201896402520214562660824265) (by decide)
    rw [pow2_sub1_step 10 10] at this; exact this
  have h40 : b ^ (2 ^ 40 - 1) % p25519 = 2063047765668662985765491437776308189892059963659619020912049148981390511092 := by
    have := chain_mul_eq (chain_sqPow_eq h20 (n := 20) (r := sqPow 20 30785291959417414924501614919888601365121520720972201896402520214562660824265) rfl) h20 (r := 2063047765668662985765491437776308189892059963659619020912049148981390511092) (by decide)
    rw [pow2_sub1_step 20 20] at this; exact this
  have h50 : b ^ (2 ^ 50 - 1) % p25519 = 13745924914882731777764035333192666438043908754225541693840453874882001919330 := by
    have := chain_mul_eq (chain_sqPow_eq h40 (n := 10) (r := sqPow 10 2063047765668662985765491437776308189892059963659619020912049148981390511092) rfl) h10 (r := 13745924914882731777764035333192666438043908754225541693840453874882001919330) (by decide)
    rw [pow2_sub1_step 40 10] at this; exact this
  have h100 : b ^ (2 ^ 100 - 1) % p25519 = 56070569179458572543050983250037238757725297135821938169882620793559416394682 := by
    have := chain_mul_eq (chain_sqPow_eq h50 (n := 50) (r := sqPow 50 13745924914882731777764035333192666438043908754225541693840453874882001919330) rfl) h50 (r := 56070569179458572543050983250037238757725297135821938169882620793559416394682) (by decide)
    rw [pow2_sub1_step 50 50] at this; exact this
  have h200a := chain_sqPow_eq h100 (n := 50) (r := 46199543565864133089176458629927704245291177435921487008799823156980318163051) (by decide)
  have h200b := chain_sqPow_eq h200a (n := 50) (r := sqPow 50 46199543565864133089176458629927704245291177435921487008799823156980318163051) rfl
  have h200 : b ^ (2 ^ 200 - 1) % p25519 = 34188651724825172437719524830506022101093218495694072272553960704201141916806 := by
    rw [Nat.mul_assoc, ← Nat.pow_add] at h200b
    have := chain_mul_eq h200b h100 (r := 34188651724825172437719524830506022101093218495694072272553960704201141916806) (by decide)
    rw [pow2_sub1_step 100 100] at this; exact this
  have h250 : b ^ (2 ^ 250 - 1) % p25519 = 34668431283781201539350308894822576168832916743236088236003190142358732710159 := by
    have := chain_mul_eq (chain_sqPow_eq h200 (n := 50) (r := sqPow 50 34188651724825172437719524830506022101093218495694072272553960704201141916806) rfl) h50 (r := 34668431283781201539350308894822576168832916743236088236003190142358732710159) (by decide)
    rw [pow2_sub1_step 200 50] at this; exact this
  have hfin := chain_mul_eq (chain_sqPow_eq h250 (n := 2) (r := sqPow 2 34668431283781201539350308894822576168832916743236088236003190142358732710159) rfl) h1
    (r := 35216333520612461469877458312490462148141065629755217120621407994303620420482) (by decide)
  rw [pow250_to_252_sub3] at hfin; exact hfin

private theorem bp_rInit_eq :
    let Y := evalBytes32 (maskTopBit32 rfc8032BasepointBytes)
    let U := modSubP (Y * Y % p25519) 1
    let V := (ed25519D * (Y * Y % p25519) + 1) % p25519
    (U * ((U * V) ^ (2 ^ 252 - 3))) % p25519 = basepointX := by
  dsimp only
  have hY : evalBytes32 (maskTopBit32 rfc8032BasepointBytes) = basepointY := by decide
  have hU : modSubP (basepointY * basepointY % p25519) 1 =
      37053468555941182535542715202780130513046395093004980492626426882532201484767 := by decide
  have hV : (ed25519D * (basepointY * basepointY % p25519) + 1) % p25519 =
      35320460721920060721965471946471712506633951349663716574434581141966314745466 := by decide
  rw [hY, hU, hV, Nat.mul_mod]
  have hUV : (37053468555941182535542715202780130513046395093004980492626426882532201484767 *
      35320460721920060721965471946471712506633951349663716574434581141966314745466) % p25519 =
      1179684848586721590920948300312732440004175673997929717938460869841702248420 := by decide
  rw [Nat.pow_mod, hUV, bp_pow252_sub3_eq]
  decide

private theorem bytes32_eq_of_mask_and_sign {bs1 bs2 : Fin 32 → U8}
    (hmask : evalBytes32 (maskTopBit32 bs1) = evalBytes32 (maskTopBit32 bs2))
    (hsign : (bs1 ⟨31, by decide⟩).toNat / 128 = (bs2 ⟨31, by decide⟩).toNat / 128) :
    ∀ i : Fin 32, bs1 i = bs2 i := by
  have hm := bytes32_eq_of_evalBytes32_eq hmask
  intro i
  by_cases hi : i.val = 31
  · have hi' : i = ⟨31, by decide⟩ := Fin.ext hi
    rw [hi']
    have h31 := hm ⟨31, by decide⟩
    unfold maskTopBit32 at h31; simp only [↓reduceIte] at h31
    have hshr : (bs1 ⟨31, by decide⟩ >>> (7 : U8)) = (bs2 ⟨31, by decide⟩ >>> (7 : U8)) := by
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_shiftRight, UInt8.toNat_shiftRight, show (7 : U8).toNat % 8 = 7 by decide,
          Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact hsign
    rw [← u8_and127_or_shr7 (bs1 ⟨31, by decide⟩), ← u8_and127_or_shr7 (bs2 ⟨31, by decide⟩), h31, hshr]
  · have hmi := hm i; unfold maskTopBit32 at hmi; simp only [hi, ↓reduceIte] at hmi; exact hmi

/-- End-to-end concrete verification of `ge_is_small_order` on the neutral element `O`
    (returns `true`) and on the RFC 8032 prime-order basepoint `B` (returns `false`). -/
theorem ed25519_small_order_vectors_spec (h : SepHeap) (stackBase : AllocId) (ge : Group_Element)
    (hsf : stackFresh h stackBase 21) :
    (geAt h ge extIdentity →
      ∃ h', ge_is_small_order h stackBase ge = .ok (true, h') ∧ (∀ k, h' k = h k)) ∧
    (geAt h ge extBasepoint →
      ∃ h', ge_is_small_order h stackBase ge = .ok (false, h') ∧ (∀ k, h' k = h k)) := by
  constructor
  · intro hId
    obtain ⟨ret, h', hrun, hfr, hiff⟩ := ge_is_small_order_spec h stackBase ge extIdentity hsf hId
    have ht : ret = true := hiff.mpr (by unfold isSmallOrderPt extEq extMul8 extDouble extIdentity; decide)
    rw [ht] at hrun; exact ⟨h', hrun, hfr⟩
  · intro hBp
    obtain ⟨ret, h', hrun, hfr, hiff⟩ := ge_is_small_order_spec h stackBase ge extBasepoint hsf hBp
    have hf : ret = false := by
      cases hret : ret
      · rfl
      · exact False.elim ((by unfold isSmallOrderPt extEq extMul8 extDouble extBasepoint extIdentity; decide : ¬ isSmallOrderPt extBasepoint) (hiff.mp hret))
    rw [hf] at hrun; exact ⟨h', hrun, hfr⟩

/-- End-to-end RFC 8032 §5.1 basepoint round-trip on unmodified official Odin `_edwards25519`:
    `ge_generator` -> `ge_bytes` emits the exact RFC 8032 32-byte encoding `58666666...66`,
    and feeding those bytes back into `ge_set_bytes` returns `true` and recovers a `ValidExtPt`
    congruent to `extBasepoint`. -/
theorem ed25519_rfc8032_basepoint_roundtrip_spec (h : SepHeap) (stackBase : AllocId)
    (gen dec : Group_Element) (dst : Ptr) (P0 : ExtPt)
    (hsf : stackFresh h stackBase 12)
    (hgen : geAlloc h gen) (hdec : geAlloc h dec) (hP0 : geAt h dec P0)
    (hdst : bytes32Alloc h dst)
    (hgen_dec : geDisjointFrom gen (geAllocMem dec))
    (hgen_dst : geDisjointFrom gen (fun k => k = dst.alloc))
    (hdec_dst : geDisjointFrom dec (fun k => k = dst.alloc)) :
    ∃ h1 h2 h3,
      ge_generator h stackBase gen = .ok h1 ∧
      ge_bytes h1 stackBase gen (dst, (32 : I64)) = .ok h2 ∧
      bytes32At h2 dst rfc8032BasepointBytes ∧
      ge_set_bytes h2 stackBase dec (dst, (32 : I64)) = .ok (true, h3) ∧
      ∃ P : ExtPt, geAt h3 dec P ∧ ValidExtPt P ∧
        extModEq P extBasepoint ∧ extEq P extBasepoint := by
  have hsf4 : stackFresh h stackBase 4 := fun j hj => hsf j (by omega)
  obtain ⟨h1, hgen_ok, hgen1, hsf1_4, f1, hx1, hy1, hz1, _⟩ := ge_generator_exact_spec h stackBase gen hsf4 hgen
  have hsf1_12 : stackFresh h1 stackBase 12 := fun j hj => by
    by_cases hj4 : j < 4
    · exact hsf1_4 j hj4
    · rw [f1 _ (geAlloc_ne_of_none hgen (hsf j hj))]; exact hsf j hj
  have hdst1 : bytes32Alloc h1 dst := bytes32Alloc_of_frame hdst (f1 _ (by
    rintro (e | e | e | e)
    · exact hgen_dst.1 e.symm
    · exact hgen_dst.2.1 e.symm
    · exact hgen_dst.2.2.1 e.symm
    · exact hgen_dst.2.2.2 e.symm))
  have hyTB : TightBound (1801439850948184 : U64) 1351079888211148 450359962737049 900719925474099 1801439850948198 :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨h2, hbytes_ok, hdst2, hsf2_12, f2, bs, hbs2, hmask2, hsign2⟩ :=
    ge_bytes_z1_exact_spec h1 stackBase gen dst
      1738742601995546 1146398526822698 2070867633025821 562264141797630 587772402128613
      1801439850948184 1351079888211148 450359962737049 900719925474099 1801439850948198
      1738742601995546 1146398526822698 2070867633025821 562264141797630 587772402128613
      hsf1_12 hdst1 hx1 hy1 hz1 hyTB fe_carry_mul_bpX_pp1_exact
  have hbs_eq : bs = rfc8032BasepointBytes := funext (bytes32_eq_of_mask_and_sign
    (by rw [hmask2]; decide) (by rw [hsign2]; decide))
  rw [hbs_eq] at hbs2
  have hdec_n_gen : ∀ k, geAllocMem dec k → ¬ geAllocMem gen k := fun k hk hgk => by
    rcases hgk with rfl | rfl | rfl | rfl
    · exact hgen_dec.1 hk
    · exact hgen_dec.2.1 hk
    · exact hgen_dec.2.2.1 hk
    · exact hgen_dec.2.2.2 hk
  have hdec_n_dst : ∀ k, geAllocMem dec k → k ≠ dst.alloc := fun k hk e => by
    rcases hk with rfl | rfl | rfl | rfl
    · exact hdec_dst.1 e
    · exact hdec_dst.2.1 e
    · exact hdec_dst.2.2.1 e
    · exact hdec_dst.2.2.2 e
  have hdec2 : geAlloc h2 dec := geAlloc_of_frame hdec (fun k hk => (f2 k (hdec_n_dst k hk)).trans (f1 k (hdec_n_gen k hk)))
  have hP0_2 : geAt h2 dec P0 := geAt_of_frame hP0 (fun k hk => (f2 k (hdec_n_dst k hk)).trans (f1 k (hdec_n_gen k hk)))
  obtain ⟨ret, h3, hset_ok, _, _, _, htrue, _, hiff⟩ :=
    ge_set_bytes_spec h2 stackBase dec dst P0 rfc8032BasepointBytes hsf2_12 hdec2 hP0_2 hdst2 hbs2 hdec_dst
  let Y := evalBytes32 (maskTopBit32 rfc8032BasepointBytes)
  let U := modSubP (Y * Y % p25519) 1
  let V := (ed25519D * (Y * Y % p25519) + 1) % p25519
  have hrInit_bp : (U * ((U * V) ^ (2 ^ 252 - 3))) % p25519 = basepointX := bp_rInit_eq
  have hchk_bp : ((U * ((U * V) ^ (2 ^ 252 - 3)) % p25519) *
      (U * ((U * V) ^ (2 ^ 252 - 3)) % p25519) * V) % p25519 = U % p25519 := by
    rw [hrInit_bp]; decide
  have hret_true : ret = true := hiff.mpr ⟨by decide, Or.inl hchk_bp, fun hu0 => absurd hu0 (by decide)⟩
  rw [hret_true] at hset_ok
  obtain ⟨x, y, henc, P, hP3, hmodP, hvalP, hx_id⟩ := htrue hret_true
  have hx_eq : x = basepointX := by
    have h1' := hx_id (by rw [hchk_bp]; decide) (by rw [hchk_bp]; decide) (by rw [hrInit_bp]; decide) (by decide)
    rw [h1', hrInit_bp]
  have hy_eq : y = basepointY := by rw [← henc.2.2.2.1]; decide
  have hmod_bp : extModEq P extBasepoint := by
    rw [hx_eq, hy_eq] at hmodP
    refine ⟨hmodP.1, hmodP.2.1, hmodP.2.2.1, ?_⟩
    rw [hmodP.2.2.2]; decide
  refine ⟨h1, h2, h3, hgen_ok, hbytes_ok, hbs2, hset_ok, P, hP3, hvalP, hmod_bp, ?_⟩
  exact ⟨by rw [Nat.mul_mod, hmod_bp.1, Nat.mul_mod extBasepoint.X, hmod_bp.2.2.1],
         by rw [Nat.mul_mod, hmod_bp.2.1, Nat.mul_mod extBasepoint.Y, hmod_bp.2.2.1]⟩

/-- Formal machine-checked counterexample to RFC 8032 §5.1.2 canonical encoding in unmodified
    official Odin `core:crypto/_edwards25519/edwards25519.odin:183` (`ge_bytes`):
    Starting from `ge_identity(&id)` -> `ge_negate(&neg, &id)` (which represents the valid neutral
    element `O = (0, 1)`), unmodified official `ge_bytes` writes the non-canonical `-0` encoding
    `010000...0080` (`nonCanonNegZeroBytes`) because it extracts the sign bit directly from the
    unreduced limb `x[0] & 1` (where `x = p25519 ≡ 0 (mod p25519)` is odd) instead of calling
    `field.fe_is_negative(&x)`. Feeding those emitted bytes back into unmodified official
    `ge_set_bytes` returns `false`, proving `ge_bytes` fails to round-trip through `ge_set_bytes`. -/
theorem ed25519_ge_bytes_noncanonical_bug_spec (h : SepHeap) (stackBase : AllocId)
    (id neg dec : Group_Element) (dst : Ptr) (P0 : ExtPt)
    (hsf : stackFresh h stackBase 12)
    (hid : geAlloc h id) (hneg : geAlloc h neg) (hdec : geAlloc h dec) (hP0 : geAt h dec P0)
    (hdst : bytes32Alloc h dst)
    (hid_neg : geDisjointFrom neg (geAllocMem id))
    (hid_dec : geDisjointFrom id (geAllocMem dec))
    (hneg_dec : geDisjointFrom neg (geAllocMem dec))
    (hid_dst : geDisjointFrom id (fun k => k = dst.alloc))
    (hneg_dst : geDisjointFrom neg (fun k => k = dst.alloc))
    (hdec_dst : geDisjointFrom dec (fun k => k = dst.alloc)) :
    ∃ h1 h2 h3 h4,
      ge_identity h id = .ok h1 ∧
      ge_negate h1 neg id = .ok h2 ∧
      (∃ Pneg : ExtPt, geAt h2 neg Pneg ∧ ValidExtPt Pneg ∧ extEq Pneg extIdentity) ∧
      ge_bytes h2 stackBase neg (dst, (32 : I64)) = .ok h3 ∧
      bytes32At h3 dst nonCanonNegZeroBytes ∧
      ge_set_bytes h3 stackBase dec (dst, (32 : I64)) = .ok (false, h4) ∧
      geAt h4 dec P0 := by
  obtain ⟨h1, hid_ok, hid1, f1, hix, hiy, hiz, hit⟩ := ge_identity_exact_spec h id hid
  have hid_n_neg : ∀ k, geAllocMem neg k → ¬ geAllocMem id k := fun k hk hik => by
    rcases hk with rfl | rfl | rfl | rfl
    · exact hid_neg.1 hik
    · exact hid_neg.2.1 hik
    · exact hid_neg.2.2.1 hik
    · exact hid_neg.2.2.2 hik
  have hneg1 : geAlloc h1 neg := geAlloc_of_frame hneg (fun k hk => f1 k (hid_n_neg k hk))
  obtain ⟨h2, hneg_ok, hneg2, f2, hnx, hny, hnz, hnt⟩ :=
    ge_negate_zero_exact_spec h1 neg id hneg1 hix hiy hiz hit (Or.inr hid_neg)
  have hsf2 : stackFresh h2 stackBase 12 := fun j hj => by
    rw [f2 _ (geAlloc_ne_of_none hneg (hsf j hj)), f1 _ (geAlloc_ne_of_none hid (hsf j hj))]
    exact hsf j hj
  have hdst2 : bytes32Alloc h2 dst := bytes32Alloc_of_frame hdst
    ((f2 _ (by rintro (e | e | e | e)
               · exact hneg_dst.1 e.symm
               · exact hneg_dst.2.1 e.symm
               · exact hneg_dst.2.2.1 e.symm
               · exact hneg_dst.2.2.2 e.symm)).trans
     (f1 _ (by rintro (e | e | e | e)
               · exact hid_dst.1 e.symm
               · exact hid_dst.2.1 e.symm
               · exact hid_dst.2.2.1 e.symm
               · exact hid_dst.2.2.2 e.symm)))
  have h1TB : TightBound (1 : U64) 0 0 0 0 := ⟨by decide, by decide, by decide, by decide, by decide⟩
  have hpTB : TightBound (2251799813685229 : U64) 2251799813685247 2251799813685247 2251799813685247 2251799813685247 :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  obtain ⟨h3, hbytes_ok, hdst3, hsf3, f3, bs, hbs3, hmask3, hsign3⟩ :=
    ge_bytes_z1_exact_spec h2 stackBase neg dst
      2251799813685229 2251799813685247 2251799813685247 2251799813685247 2251799813685247
      1 0 0 0 0
      2251799813685229 2251799813685247 2251799813685247 2251799813685247 2251799813685247
      hsf2 hdst2 hnx hny hnz h1TB fe_carry_mul_p_pp1_exact
  have hbs_eq : bs = nonCanonNegZeroBytes := funext (bytes32_eq_of_mask_and_sign
    (by rw [hmask3]; decide) (by rw [hsign3]; decide))
  rw [hbs_eq] at hbs3
  have hdec_n_id : ∀ k, geAllocMem dec k → ¬ geAllocMem id k := fun k hk hik => by
    rcases hik with rfl | rfl | rfl | rfl
    · exact hid_dec.1 hk
    · exact hid_dec.2.1 hk
    · exact hid_dec.2.2.1 hk
    · exact hid_dec.2.2.2 hk
  have hdec_n_neg : ∀ k, geAllocMem dec k → ¬ geAllocMem neg k := fun k hk hnk => by
    rcases hnk with rfl | rfl | rfl | rfl
    · exact hneg_dec.1 hk
    · exact hneg_dec.2.1 hk
    · exact hneg_dec.2.2.1 hk
    · exact hneg_dec.2.2.2 hk
  have hdec_n_dst : ∀ k, geAllocMem dec k → k ≠ dst.alloc := fun k hk e => by
    rcases hk with rfl | rfl | rfl | rfl
    · exact hdec_dst.1 e
    · exact hdec_dst.2.1 e
    · exact hdec_dst.2.2.1 e
    · exact hdec_dst.2.2.2 e
  have hdec3 : geAlloc h3 dec := geAlloc_of_frame hdec (fun k hk => (f3 k (hdec_n_dst k hk)).trans ((f2 k (hdec_n_neg k hk)).trans (f1 k (hdec_n_id k hk))))
  have hP0_3 : geAt h3 dec P0 := geAt_of_frame hP0 (fun k hk => (f3 k (hdec_n_dst k hk)).trans ((f2 k (hdec_n_neg k hk)).trans (f1 k (hdec_n_id k hk))))
  obtain ⟨ret, h4, hset_ok, _, _, _, _, hfalse, hiff⟩ :=
    ge_set_bytes_spec h3 stackBase dec dst P0 nonCanonNegZeroBytes hsf3 hdec3 hP0_3 hdst3 hbs3 hdec_dst
  have hret_false : ret = false := by
    cases hr : ret
    · rfl
    · obtain ⟨_, _, hsign0⟩ := hiff.mp hr
      exact absurd (hsign0 (by decide)) (by decide)
  rw [hret_false] at hset_ok
  let Pneg : ExtPt := { X := p25519, Y := 1, Z := 1, T := p25519 }
  have hp_eval : eval51 2251799813685229 2251799813685247 2251799813685247 2251799813685247 2251799813685247 = p25519 := by decide
  refine ⟨h1, h2, h3, h4, hid_ok, hneg_ok,
    ⟨Pneg, ⟨⟨_, _, _, _, _, hnx, hpTB, hp_eval⟩, ⟨1, 0, 0, 0, 0, hny, h1TB, rfl⟩,
            ⟨1, 0, 0, 0, 0, hnz, h1TB, rfl⟩, ⟨_, _, _, _, _, hnt, hpTB, hp_eval⟩⟩,
     by unfold ValidExtPt; dsimp only [Pneg]; decide,
     by unfold extEq extIdentity; dsimp only [Pneg]; decide⟩,
    hbytes_ok, hbs3, hset_ok, hfalse hret_false⟩

end CryptoVerified.Ed25519Proof
