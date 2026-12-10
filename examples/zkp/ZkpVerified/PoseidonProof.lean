import LeadinTheory.Simp
import ZkpVerified.PoseidonCaptured
import ZkpVerified.PoseidonSpec

namespace ZkpVerified.PoseidonProof

open LeadinTrusted
open ZkpVerified.PoseidonCaptured
open ZkpVerified.PoseidonSpec

private theorem p_eq : P = 2013265921 := rfl

private theorem p_pos : 0 < P := by
  have h := p_eq
  omega

private theorem p_lt32 : P < 2 ^ 32 := by
  have h := p_eq
  omega

private theorem u32_ofNat_toNat_of_lt {s : Nat} (hs : s < 2 ^ 32) :
    (UInt32.ofNat s).toNat = s := by
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hs]

private theorem ofNat_mod_toNat (n : Nat) :
    (UInt32.ofNat (n % P)).toNat = n % P :=
  u32_ofNat_toNat_of_lt (Nat.lt_trans (Nat.mod_lt n p_pos) p_lt32)

private theorem isCanon_ofNat_mod (n : Nat) :
    isCanon (UInt32.ofNat (n % P)) := by
  show (UInt32.ofNat (n % P)).toNat < P
  rw [ofNat_mod_toNat]
  exact Nat.mod_lt n p_pos

private theorem mul_mod_right_eq {x y n : Nat} :
    (x * (y % n)) % n = (x * y) % n := by
  have h := Nat.mul_mod x (y % n) n
  rw [Nat.mod_mod] at h
  rw [Nat.mul_mod x y n]
  exact h

private theorem mul_mod_left_eq {x y n : Nat} :
    ((x % n) * y) % n = (x * y) % n := by
  rw [Nat.mul_comm (x % n) y, Nat.mul_comm x y]
  exact mul_mod_right_eq

private theorem mul_add_mod_distrib (a b c n : Nat) :
    (a * ((b + c) % n)) % n = (((a * b) % n) + ((a * c) % n)) % n := by
  have h1 : (a * ((b + c) % n)) % n = (a * (b + c)) % n := mul_mod_right_eq
  rw [h1, ← Nat.add_mod, Nat.mul_add]

private theorem mod_add_congr {x y x' y' n : Nat}
    (hx : x % n = x' % n) (hy : y % n = y' % n) :
    (x + y) % n = (x' + y') % n := by
  rw [Nat.add_mod x y n, Nat.add_mod x' y' n, hx, hy]

private theorem add_mod_left_eq {m n : Nat} :
    (((m % P) + n) % P) = (m + n) % P :=
  mod_add_congr (Nat.mod_mod m P) rfl

private theorem add_mod_right_eq {m n : Nat} :
    ((m + (n % P)) % P) = (m + n) % P :=
  mod_add_congr rfl (Nat.mod_mod n P)

private theorem bb_add_eq {a b : U32} (ha : isCanon a) (hb : isCanon b) :
    bb_add a b = .ok (UInt32.ofNat ((a.toNat + b.toNat) % P)) := by
  have haN : a.toNat < 2013265921 := ha
  have hbN : b.toNat < 2013265921 := hb
  have hPlit : ((2013265921 : U64).toNat) = 2013265921 := rfl
  unfold bb_add u32ToU64 u64ToU32
  simp only [LeadinTheory.result_pure_eq, p_eq]
  by_cases hge : UInt32.toUInt64 a + UInt32.toUInt64 b ≥ (2013265921 : U64)
  · simp only [hge, ↓reduceIte]
    apply congrArg Result.ok
    apply UInt32.toNat_inj.mp
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_sub, UInt64.toNat_add,
      UInt32.toNat_toUInt64, UInt32.toNat_ofNat', hPlit]
    have hgeN : a.toNat + b.toNat ≥ 2013265921 := by
      have h := hge
      rw [ge_iff_le] at h ⊢
      have h2 := UInt64.le_iff_toNat_le.mp h
      simp only [UInt64.toNat_add, UInt32.toNat_toUInt64] at h2
      have hlt : (a.toNat + b.toNat) % 2 ^ 64 = a.toNat + b.toNat :=
        Nat.mod_eq_of_lt (by omega)
      rw [hlt] at h2
      exact h2
    omega
  · simp only [hge, ↓reduceIte]
    apply congrArg Result.ok
    apply UInt32.toNat_inj.mp
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_add, UInt32.toNat_toUInt64,
      UInt32.toNat_ofNat']
    have hltN : ¬ (a.toNat + b.toNat ≥ 2013265921) := by
      intro hle
      apply hge
      rw [ge_iff_le] at hle ⊢
      apply UInt64.le_iff_toNat_le.mpr
      simp only [UInt64.toNat_add, UInt32.toNat_toUInt64,
        Nat.mod_eq_of_lt (show a.toNat + b.toNat < 2 ^ 64 by omega)]
      exact hle
    omega

private theorem bb_sub_eq {a b : U32} (ha : isCanon a) (hb : isCanon b) :
    bb_sub a b = .ok (UInt32.ofNat ((a.toNat + P - b.toNat) % P)) := by
  have haN : a.toNat < 2013265921 := ha
  have hbN : b.toNat < 2013265921 := hb
  have hPlit : ((2013265921 : U64).toNat) = 2013265921 := rfl
  unfold bb_sub u32ToU64 u64ToU32
  simp only [LeadinTheory.result_pure_eq, p_eq]
  by_cases hge : a ≥ b
  · simp only [hge, ↓reduceIte]
    apply congrArg Result.ok
    apply UInt32.toNat_inj.mp
    have hle : b ≤ a := hge
    simp only [UInt32.toNat_sub_of_le a b hle, UInt32.toNat_ofNat']
    have hgeN : b.toNat ≤ a.toNat := UInt32.le_iff_toNat_le.mp hle
    omega
  · simp only [hge, ↓reduceIte]
    apply congrArg Result.ok
    apply UInt32.toNat_inj.mp
    simp only [UInt64.toNat_toUInt32, UInt64.toNat_sub, UInt64.toNat_add,
      UInt32.toNat_toUInt64, UInt32.toNat_ofNat', hPlit]
    have hltN : ¬ b.toNat ≤ a.toNat := by
      intro hle
      apply hge
      exact UInt32.le_iff_toNat_le.mpr hle
    omega

private theorem bb_mul_eq {a b : U32} (ha : isCanon a) (hb : isCanon b) :
    bb_mul a b = .ok (UInt32.ofNat ((a.toNat * b.toNat) % P)) := by
  have haN : a.toNat < 2013265921 := ha
  have hbN : b.toNat < 2013265921 := hb
  have hPlit : ((2013265921 : U64).toNat) = 2013265921 := rfl
  have hprod : a.toNat * b.toNat < 2 ^ 64 := by
    have hb' : b.toNat ≤ 2013265920 := by omega
    have ha' : a.toNat ≤ 2013265920 := by omega
    have h1 : a.toNat * b.toNat ≤ a.toNat * 2013265920 :=
      Nat.mul_le_mul_left _ hb'
    have h2 : a.toNat * 2013265920 ≤ 2013265920 * 2013265920 :=
      Nat.mul_le_mul_right _ ha'
    have h3 : (2013265920 : Nat) * 2013265920 < 2 ^ 64 := by decide
    omega
  unfold bb_mul u32ToU64 u64ToU32 u64Rem
  simp only [LeadinTheory.result_pure_eq, p_eq]
  have hne : ((2013265921 : U64) == 0) = false := by decide
  simp only [hne, Bool.false_eq_true, ↓reduceIte, LeadinTheory.result_bind_ok]
  apply congrArg Result.ok
  apply UInt32.toNat_inj.mp
  simp only [UInt64.toNat_toUInt32, UInt64.toNat_mod, UInt64.toNat_mul,
    UInt32.toNat_toUInt64, UInt32.toNat_ofNat', hPlit, Nat.mod_eq_of_lt hprod]

private theorem fixedGetI64_zero (s : Vector U32 4) :
    fixedGetI64 s (0 : I64) = .ok s[0] := by
  unfold fixedGetI64
  simp

private theorem fixedGetI64_one (s : Vector U32 4) :
    fixedGetI64 s (1 : I64) = .ok s[1] := by
  unfold fixedGetI64
  simp

private theorem fixedGetI64_two (s : Vector U32 4) :
    fixedGetI64 s (2 : I64) = .ok s[2] := by
  unfold fixedGetI64
  simp

private theorem fixedGetI64_three (s : Vector U32 4) :
    fixedGetI64 s (3 : I64) = .ok s[3] := by
  unfold fixedGetI64
  simp

theorem bb_add_exact_and_canon (a b : U32) (ha : isCanon a) (hb : isCanon b) :
    ∃ r, bb_add a b = .ok r ∧ isCanon r ∧
      r.toNat = (a.toNat + b.toNat) % P :=
  ⟨UInt32.ofNat ((a.toNat + b.toNat) % P), bb_add_eq ha hb,
    isCanon_ofNat_mod _, ofNat_mod_toNat _⟩

theorem bb_sub_exact_and_canon (a b : U32) (ha : isCanon a) (hb : isCanon b) :
    ∃ r, bb_sub a b = .ok r ∧ isCanon r ∧
      (r.toNat + b.toNat) % P = a.toNat := by
  have haN : a.toNat < 2013265921 := ha
  have hbN : b.toNat < 2013265921 := hb
  refine ⟨UInt32.ofNat ((a.toNat + P - b.toNat) % P), bb_sub_eq ha hb,
    isCanon_ofNat_mod _, ?_⟩
  rw [ofNat_mod_toNat]
  simp only [p_eq]
  omega

theorem bb_mul_exact_and_canon (a b : U32) (ha : isCanon a) (hb : isCanon b) :
    ∃ r, bb_mul a b = .ok r ∧ isCanon r ∧
      r.toNat = (a.toNat * b.toNat) % P :=
  ⟨UInt32.ofNat ((a.toNat * b.toNat) % P), bb_mul_eq ha hb,
    isCanon_ofNat_mod _, ofNat_mod_toNat _⟩

theorem bb_add_comm_and_cancel (a b : U32) (ha : isCanon a) (hb : isCanon b) :
    bb_add a b = bb_add b a ∧
      (do let s ← bb_add a b; bb_sub s b) = .ok a := by
  have haN : a.toNat < 2013265921 := ha
  have hbN : b.toNat < 2013265921 := hb
  constructor
  · rw [bb_add_eq ha hb, bb_add_eq hb ha, Nat.add_comm a.toNat b.toNat]
  · have e2 := bb_sub_eq (a := UInt32.ofNat ((a.toNat + b.toNat) % P)) (b := b)
      (isCanon_ofNat_mod _) hb
    simp only [bb_add_eq ha hb, LeadinTheory.result_bind_ok, e2]
    apply congrArg Result.ok
    apply UInt32.toNat_inj.mp
    simp only [ofNat_mod_toNat]
    rw [p_eq]
    omega

theorem bb_mul_comm_and_distrib (a b c : U32)
    (ha : isCanon a) (hb : isCanon b) (hc : isCanon c) :
    bb_mul a b = bb_mul b a ∧
      (do let s ← bb_add b c; bb_mul a s) =
        (do let ab ← bb_mul a b; let ac ← bb_mul a c; bb_add ab ac) := by
  constructor
  · rw [bb_mul_eq ha hb, bb_mul_eq hb ha, Nat.mul_comm a.toNat b.toNat]
  · have ebc := bb_add_eq hb hc
    have eas := bb_mul_eq ha (a := a)
      (b := UInt32.ofNat ((b.toNat + c.toNat) % P)) (isCanon_ofNat_mod _)
    have eab := bb_mul_eq ha hb
    have eac := bb_mul_eq ha hc
    have eadd := bb_add_eq
      (a := UInt32.ofNat ((a.toNat * b.toNat) % P))
      (b := UInt32.ofNat ((a.toNat * c.toNat) % P))
      (isCanon_ofNat_mod _) (isCanon_ofNat_mod _)
    simp only [ebc, eas, eab, eac, eadd, LeadinTheory.result_bind_ok,
      ofNat_mod_toNat]
    apply congrArg Result.ok
    apply congrArg UInt32.ofNat
    exact mul_add_mod_distrib a.toNat b.toNat c.toNat P

private theorem bb_sbox7_eq {x : U32} (hx : isCanon x) :
    bb_sbox7 x = .ok (UInt32.ofNat ((x.toNat ^ 7) % P)) := by
  have e2 : bb_mul x x = .ok (UInt32.ofNat ((x.toNat * x.toNat) % P)) :=
    bb_mul_eq hx hx
  have e3 : bb_mul (UInt32.ofNat ((x.toNat * x.toNat) % P)) x =
      .ok (UInt32.ofNat ((x.toNat * x.toNat * x.toNat) % P)) := by
    have h := @bb_mul_eq (UInt32.ofNat ((x.toNat * x.toNat) % P)) x
      (isCanon_ofNat_mod _) hx
    rw [h]
    apply congrArg Result.ok
    apply congrArg UInt32.ofNat
    simp only [ofNat_mod_toNat]
    exact mul_mod_left_eq
  have e6 : bb_mul (UInt32.ofNat ((x.toNat * x.toNat * x.toNat) % P))
        (UInt32.ofNat ((x.toNat * x.toNat * x.toNat) % P)) =
      .ok (UInt32.ofNat (((x.toNat * x.toNat * x.toNat) *
        (x.toNat * x.toNat * x.toNat)) % P)) := by
    have h := @bb_mul_eq (UInt32.ofNat ((x.toNat * x.toNat * x.toNat) % P))
      (UInt32.ofNat ((x.toNat * x.toNat * x.toNat) % P))
      (isCanon_ofNat_mod _) (isCanon_ofNat_mod _)
    rw [h]
    apply congrArg Result.ok
    apply congrArg UInt32.ofNat
    simp only [ofNat_mod_toNat]
    exact (Nat.mul_mod _ _ _).symm
  have e7 : bb_mul (UInt32.ofNat (((x.toNat * x.toNat * x.toNat) *
        (x.toNat * x.toNat * x.toNat)) % P)) x =
      .ok (UInt32.ofNat ((x.toNat ^ 7) % P)) := by
    have h := @bb_mul_eq (UInt32.ofNat (((x.toNat * x.toNat * x.toNat) *
      (x.toNat * x.toNat * x.toNat)) % P)) x (isCanon_ofNat_mod _) hx
    rw [h]
    apply congrArg Result.ok
    apply congrArg UInt32.ofNat
    simp only [ofNat_mod_toNat]
    rw [mul_mod_left_eq]
    apply congrArg (· % P)
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ,
      Nat.pow_succ, Nat.pow_one]
    simp only [Nat.mul_assoc]
  unfold bb_sbox7
  simp only [LeadinTheory.result_bind_ok, e2, e3, e6, e7]

theorem bb_sbox7_exact_and_canon (x : U32) (hx : isCanon x) :
    ∃ r, bb_sbox7 x = .ok r ∧ isCanon r ∧ r.toNat = (x.toNat ^ 7) % P :=
  ⟨UInt32.ofNat ((x.toNat ^ 7) % P), bb_sbox7_eq hx,
    isCanon_ofNat_mod _, ofNat_mod_toNat _⟩

private theorem mds4_eq_ex {s : Vector U32 4} (hs : isCanon4 s) :
    ∃ y, poseidon_mds4 s = .ok y ∧ isCanon4 y ∧
      y[0].toNat = (2 * s[0].toNat + 3 * s[1].toNat + s[2].toNat + s[3].toNat) % P ∧
      y[1].toNat = (s[0].toNat + 2 * s[1].toNat + 3 * s[2].toNat + s[3].toNat) % P ∧
      y[2].toNat = (s[0].toNat + s[1].toNat + 2 * s[2].toNat + 3 * s[3].toNat) % P ∧
      y[3].toNat = (3 * s[0].toNat + s[1].toNat + s[2].toNat + 2 * s[3].toNat) % P := by
  obtain ⟨h0, h1, h2, h3⟩ := hs
  refine ⟨#v[
    UInt32.ofNat ((2 * s[0].toNat + 3 * s[1].toNat + s[2].toNat + s[3].toNat) % P),
    UInt32.ofNat ((s[0].toNat + 2 * s[1].toNat + 3 * s[2].toNat + s[3].toNat) % P),
    UInt32.ofNat ((s[0].toNat + s[1].toNat + 2 * s[2].toNat + 3 * s[3].toNat) % P),
    UInt32.ofNat ((3 * s[0].toNat + s[1].toNat + s[2].toNat + 2 * s[3].toNat) % P)],
    ?_, ⟨isCanon_ofNat_mod _, isCanon_ofNat_mod _, isCanon_ofNat_mod _,
      isCanon_ofNat_mod _⟩,
    ofNat_mod_toNat _, ofNat_mod_toNat _, ofNat_mod_toNat _, ofNat_mod_toNat _⟩
  unfold poseidon_mds4
  simp only [fixedGetI64_zero, fixedGetI64_one, fixedGetI64_two,
    fixedGetI64_three, LeadinTheory.result_bind_ok,
    LeadinTheory.result_pure_eq, bb_add_eq, h0, h1, h2, h3,
    isCanon_ofNat_mod, ofNat_mod_toNat, add_mod_left_eq,
    add_mod_right_eq]
  apply congrArg Result.ok
  apply Vector.ext
  intro i hi
  cases i with
  | zero =>
    show UInt32.ofNat _ = UInt32.ofNat _
    apply congrArg UInt32.ofNat
    apply congrArg (· % P)
    omega
  | succ i =>
    cases i with
    | zero =>
      show UInt32.ofNat _ = UInt32.ofNat _
      apply congrArg UInt32.ofNat
      apply congrArg (· % P)
      omega
    | succ i =>
      cases i with
      | zero =>
        show UInt32.ofNat _ = UInt32.ofNat _
        apply congrArg UInt32.ofNat
        apply congrArg (· % P)
        omega
      | succ i =>
        cases i with
        | zero =>
          show UInt32.ofNat _ = UInt32.ofNat _
          apply congrArg UInt32.ofNat
          apply congrArg (· % P)
          omega
        | succ i =>
          exfalso
          omega

private theorem mdsInv_component0 {a b c d y0 y1 y2 y3 : Nat}
    (ha : a < P) (_hb : b < P) (_hc : c < P) (_hd : d < P)
    (hy0 : y0 = (2 * a + 3 * b + c + d) % P)
    (hy1 : y1 = (a + 2 * b + 3 * c + d) % P)
    (hy2 : y2 = (a + b + 2 * c + 3 * d) % P)
    (hy3 : y3 = (3 * a + b + c + 2 * d) % P) :
    (mdsInvC0 * y0 + mdsInvC1 * y1 + mdsInvC2 * y2 + mdsInvC3 * y3) % P = a := by
  have haN : a < 2013265921 := ha
  have hmul0 : (mdsInvC0 * y0) % P = (mdsInvC0 * (2 * a + 3 * b + c + d)) % P := by
    rw [hy0]
    exact mul_mod_right_eq
  have hmul1 : (mdsInvC1 * y1) % P = (mdsInvC1 * (a + 2 * b + 3 * c + d)) % P := by
    rw [hy1]
    exact mul_mod_right_eq
  have hmul2 : (mdsInvC2 * y2) % P = (mdsInvC2 * (a + b + 2 * c + 3 * d)) % P := by
    rw [hy2]
    exact mul_mod_right_eq
  have hmul3 : (mdsInvC3 * y3) % P = (mdsInvC3 * (3 * a + b + c + 2 * d)) % P := by
    rw [hy3]
    exact mul_mod_right_eq
  have step : (mdsInvC0 * y0 + mdsInvC1 * y1 + mdsInvC2 * y2 + mdsInvC3 * y3) % P =
      (mdsInvC0 * (2 * a + 3 * b + c + d) + mdsInvC1 * (a + 2 * b + 3 * c + d) +
        mdsInvC2 * (a + b + 2 * c + 3 * d) + mdsInvC3 * (3 * a + b + c + 2 * d)) % P :=
    mod_add_congr (mod_add_congr (mod_add_congr hmul0 hmul1) hmul2) hmul3
  have hexp : mdsInvC0 * (2 * a + 3 * b + c + d) +
        mdsInvC1 * (a + 2 * b + 3 * c + d) + mdsInvC2 * (a + b + 2 * c + 3 * d) +
        mdsInvC3 * (3 * a + b + c + 2 * d) =
      (3 * P + 1) * a + (2 * P) * b + (2 * P) * c + (3 * P) * d := by
    unfold mdsInvC0 mdsInvC1 mdsInvC2 mdsInvC3
    rw [p_eq]
    omega
  rw [step, hexp, p_eq]
  omega

private theorem mdsInv_component1 {a b c d y0 y1 y2 y3 : Nat}
    (_ha : a < P) (hb : b < P) (_hc : c < P) (_hd : d < P)
    (hy0 : y0 = (2 * a + 3 * b + c + d) % P)
    (hy1 : y1 = (a + 2 * b + 3 * c + d) % P)
    (hy2 : y2 = (a + b + 2 * c + 3 * d) % P)
    (hy3 : y3 = (3 * a + b + c + 2 * d) % P) :
    (mdsInvC3 * y0 + mdsInvC0 * y1 + mdsInvC1 * y2 + mdsInvC2 * y3) % P = b := by
  have hbN : b < 2013265921 := hb
  have hmul0 : (mdsInvC3 * y0) % P = (mdsInvC3 * (2 * a + 3 * b + c + d)) % P := by
    rw [hy0]
    exact mul_mod_right_eq
  have hmul1 : (mdsInvC0 * y1) % P = (mdsInvC0 * (a + 2 * b + 3 * c + d)) % P := by
    rw [hy1]
    exact mul_mod_right_eq
  have hmul2 : (mdsInvC1 * y2) % P = (mdsInvC1 * (a + b + 2 * c + 3 * d)) % P := by
    rw [hy2]
    exact mul_mod_right_eq
  have hmul3 : (mdsInvC2 * y3) % P = (mdsInvC2 * (3 * a + b + c + 2 * d)) % P := by
    rw [hy3]
    exact mul_mod_right_eq
  have step : (mdsInvC3 * y0 + mdsInvC0 * y1 + mdsInvC1 * y2 + mdsInvC2 * y3) % P =
      (mdsInvC3 * (2 * a + 3 * b + c + d) + mdsInvC0 * (a + 2 * b + 3 * c + d) +
        mdsInvC1 * (a + b + 2 * c + 3 * d) + mdsInvC2 * (3 * a + b + c + 2 * d)) % P :=
    mod_add_congr (mod_add_congr (mod_add_congr hmul0 hmul1) hmul2) hmul3
  have hexp : mdsInvC3 * (2 * a + 3 * b + c + d) +
        mdsInvC0 * (a + 2 * b + 3 * c + d) + mdsInvC1 * (a + b + 2 * c + 3 * d) +
        mdsInvC2 * (3 * a + b + c + 2 * d) =
      (3 * P) * a + (3 * P + 1) * b + (2 * P) * c + (2 * P) * d := by
    unfold mdsInvC0 mdsInvC1 mdsInvC2 mdsInvC3
    rw [p_eq]
    omega
  rw [step, hexp, p_eq]
  omega

private theorem mdsInv_component2 {a b c d y0 y1 y2 y3 : Nat}
    (_ha : a < P) (_hb : b < P) (hc : c < P) (_hd : d < P)
    (hy0 : y0 = (2 * a + 3 * b + c + d) % P)
    (hy1 : y1 = (a + 2 * b + 3 * c + d) % P)
    (hy2 : y2 = (a + b + 2 * c + 3 * d) % P)
    (hy3 : y3 = (3 * a + b + c + 2 * d) % P) :
    (mdsInvC2 * y0 + mdsInvC3 * y1 + mdsInvC0 * y2 + mdsInvC1 * y3) % P = c := by
  have hcN : c < 2013265921 := hc
  have hmul0 : (mdsInvC2 * y0) % P = (mdsInvC2 * (2 * a + 3 * b + c + d)) % P := by
    rw [hy0]
    exact mul_mod_right_eq
  have hmul1 : (mdsInvC3 * y1) % P = (mdsInvC3 * (a + 2 * b + 3 * c + d)) % P := by
    rw [hy1]
    exact mul_mod_right_eq
  have hmul2 : (mdsInvC0 * y2) % P = (mdsInvC0 * (a + b + 2 * c + 3 * d)) % P := by
    rw [hy2]
    exact mul_mod_right_eq
  have hmul3 : (mdsInvC1 * y3) % P = (mdsInvC1 * (3 * a + b + c + 2 * d)) % P := by
    rw [hy3]
    exact mul_mod_right_eq
  have step : (mdsInvC2 * y0 + mdsInvC3 * y1 + mdsInvC0 * y2 + mdsInvC1 * y3) % P =
      (mdsInvC2 * (2 * a + 3 * b + c + d) + mdsInvC3 * (a + 2 * b + 3 * c + d) +
        mdsInvC0 * (a + b + 2 * c + 3 * d) + mdsInvC1 * (3 * a + b + c + 2 * d)) % P :=
    mod_add_congr (mod_add_congr (mod_add_congr hmul0 hmul1) hmul2) hmul3
  have hexp : mdsInvC2 * (2 * a + 3 * b + c + d) +
        mdsInvC3 * (a + 2 * b + 3 * c + d) + mdsInvC0 * (a + b + 2 * c + 3 * d) +
        mdsInvC1 * (3 * a + b + c + 2 * d) =
      (2 * P) * a + (3 * P) * b + (3 * P + 1) * c + (2 * P) * d := by
    unfold mdsInvC0 mdsInvC1 mdsInvC2 mdsInvC3
    rw [p_eq]
    omega
  rw [step, hexp, p_eq]
  omega

private theorem mdsInv_component3 {a b c d y0 y1 y2 y3 : Nat}
    (_ha : a < P) (_hb : b < P) (_hc : c < P) (hd : d < P)
    (hy0 : y0 = (2 * a + 3 * b + c + d) % P)
    (hy1 : y1 = (a + 2 * b + 3 * c + d) % P)
    (hy2 : y2 = (a + b + 2 * c + 3 * d) % P)
    (hy3 : y3 = (3 * a + b + c + 2 * d) % P) :
    (mdsInvC1 * y0 + mdsInvC2 * y1 + mdsInvC3 * y2 + mdsInvC0 * y3) % P = d := by
  have hdN : d < 2013265921 := hd
  have hmul0 : (mdsInvC1 * y0) % P = (mdsInvC1 * (2 * a + 3 * b + c + d)) % P := by
    rw [hy0]
    exact mul_mod_right_eq
  have hmul1 : (mdsInvC2 * y1) % P = (mdsInvC2 * (a + 2 * b + 3 * c + d)) % P := by
    rw [hy1]
    exact mul_mod_right_eq
  have hmul2 : (mdsInvC3 * y2) % P = (mdsInvC3 * (a + b + 2 * c + 3 * d)) % P := by
    rw [hy2]
    exact mul_mod_right_eq
  have hmul3 : (mdsInvC0 * y3) % P = (mdsInvC0 * (3 * a + b + c + 2 * d)) % P := by
    rw [hy3]
    exact mul_mod_right_eq
  have step : (mdsInvC1 * y0 + mdsInvC2 * y1 + mdsInvC3 * y2 + mdsInvC0 * y3) % P =
      (mdsInvC1 * (2 * a + 3 * b + c + d) + mdsInvC2 * (a + 2 * b + 3 * c + d) +
        mdsInvC3 * (a + b + 2 * c + 3 * d) + mdsInvC0 * (3 * a + b + c + 2 * d)) % P :=
    mod_add_congr (mod_add_congr (mod_add_congr hmul0 hmul1) hmul2) hmul3
  have hexp : mdsInvC1 * (2 * a + 3 * b + c + d) +
        mdsInvC2 * (a + 2 * b + 3 * c + d) + mdsInvC3 * (a + b + 2 * c + 3 * d) +
        mdsInvC0 * (3 * a + b + c + 2 * d) =
      (2 * P) * a + (2 * P) * b + (3 * P) * c + (3 * P + 1) * d := by
    unfold mdsInvC0 mdsInvC1 mdsInvC2 mdsInvC3
    rw [p_eq]
    omega
  rw [step, hexp, p_eq]
  omega

theorem poseidon_mds4_invertible (s : Vector U32 4) (hs : isCanon4 s) :
    ∃ y, poseidon_mds4 s = .ok y ∧ isCanon4 y ∧ mds4Inv y = s := by
  obtain ⟨y, hm, hyCanon, hy0, hy1, hy2, hy3⟩ := mds4_eq_ex hs
  obtain ⟨h0, h1, h2, h3⟩ := hs
  refine ⟨y, hm, hyCanon, ?_⟩
  have ha : s[0].toNat < P := h0
  have hb : s[1].toNat < P := h1
  have hc : s[2].toNat < P := h2
  have hd : s[3].toNat < P := h3
  apply Vector.ext
  intro i hi
  cases i with
  | zero =>
    show UInt32.ofNat ((mdsInvC0 * y[0].toNat + mdsInvC1 * y[1].toNat +
      mdsInvC2 * y[2].toNat + mdsInvC3 * y[3].toNat) % P) = s[0]
    apply UInt32.toNat_inj.mp
    simp only [ofNat_mod_toNat]
    exact mdsInv_component0 ha hb hc hd hy0 hy1 hy2 hy3
  | succ i =>
    cases i with
    | zero =>
      show UInt32.ofNat ((mdsInvC3 * y[0].toNat + mdsInvC0 * y[1].toNat +
        mdsInvC1 * y[2].toNat + mdsInvC2 * y[3].toNat) % P) = s[1]
      apply UInt32.toNat_inj.mp
      simp only [ofNat_mod_toNat]
      exact mdsInv_component1 ha hb hc hd hy0 hy1 hy2 hy3
    | succ i =>
      cases i with
      | zero =>
        show UInt32.ofNat ((mdsInvC2 * y[0].toNat + mdsInvC3 * y[1].toNat +
          mdsInvC0 * y[2].toNat + mdsInvC1 * y[3].toNat) % P) = s[2]
        apply UInt32.toNat_inj.mp
        simp only [ofNat_mod_toNat]
        exact mdsInv_component2 ha hb hc hd hy0 hy1 hy2 hy3
      | succ i =>
        cases i with
        | zero =>
          show UInt32.ofNat ((mdsInvC1 * y[0].toNat + mdsInvC2 * y[1].toNat +
            mdsInvC3 * y[2].toNat + mdsInvC0 * y[3].toNat) % P) = s[3]
          apply UInt32.toNat_inj.mp
          simp only [ofNat_mod_toNat]
          exact mdsInv_component3 ha hb hc hd hy0 hy1 hy2 hy3
        | succ i =>
          exfalso
          omega

theorem poseidon_round4_no_ub_and_canon (s rc : Vector U32 4)
    (hs : isCanon4 s) (hrc : isCanon4 rc) :
    ∃ y, poseidon_round4 s rc = .ok y ∧ isCanon4 y := by
  obtain ⟨hs0, hs1, hs2, hs3⟩ := hs
  obtain ⟨hr0, hr1, hr2, hr3⟩ := hrc
  have haCanon : isCanon4 (#v[
      UInt32.ofNat (((s[0].toNat + rc[0].toNat) % P) ^ 7 % P),
      UInt32.ofNat (((s[1].toNat + rc[1].toNat) % P) ^ 7 % P),
      UInt32.ofNat (((s[2].toNat + rc[2].toNat) % P) ^ 7 % P),
      UInt32.ofNat (((s[3].toNat + rc[3].toNat) % P) ^ 7 % P)] : Vector U32 4) :=
    ⟨isCanon_ofNat_mod _, isCanon_ofNat_mod _, isCanon_ofNat_mod _,
      isCanon_ofNat_mod _⟩
  obtain ⟨y, hm, hyCanon, -, -, -, -⟩ := mds4_eq_ex haCanon
  refine ⟨y, ?_, hyCanon⟩
  have eadd0 := bb_add_eq hs0 hr0
  have eadd1 := bb_add_eq hs1 hr1
  have eadd2 := bb_add_eq hs2 hr2
  have eadd3 := bb_add_eq hs3 hr3
  have esbox0 : bb_sbox7 (UInt32.ofNat ((s[0].toNat + rc[0].toNat) % P)) =
      .ok (UInt32.ofNat (((s[0].toNat + rc[0].toNat) % P) ^ 7 % P)) := by
    have h := @bb_sbox7_eq (UInt32.ofNat ((s[0].toNat + rc[0].toNat) % P))
      (isCanon_ofNat_mod _)
    simpa only [ofNat_mod_toNat] using h
  have esbox1 : bb_sbox7 (UInt32.ofNat ((s[1].toNat + rc[1].toNat) % P)) =
      .ok (UInt32.ofNat (((s[1].toNat + rc[1].toNat) % P) ^ 7 % P)) := by
    have h := @bb_sbox7_eq (UInt32.ofNat ((s[1].toNat + rc[1].toNat) % P))
      (isCanon_ofNat_mod _)
    simpa only [ofNat_mod_toNat] using h
  have esbox2 : bb_sbox7 (UInt32.ofNat ((s[2].toNat + rc[2].toNat) % P)) =
      .ok (UInt32.ofNat (((s[2].toNat + rc[2].toNat) % P) ^ 7 % P)) := by
    have h := @bb_sbox7_eq (UInt32.ofNat ((s[2].toNat + rc[2].toNat) % P))
      (isCanon_ofNat_mod _)
    simpa only [ofNat_mod_toNat] using h
  have esbox3 : bb_sbox7 (UInt32.ofNat ((s[3].toNat + rc[3].toNat) % P)) =
      .ok (UInt32.ofNat (((s[3].toNat + rc[3].toNat) % P) ^ 7 % P)) := by
    have h := @bb_sbox7_eq (UInt32.ofNat ((s[3].toNat + rc[3].toNat) % P))
      (isCanon_ofNat_mod _)
    simpa only [ofNat_mod_toNat] using h
  unfold poseidon_round4
  simp only [fixedGetI64_zero, fixedGetI64_one, fixedGetI64_two,
    fixedGetI64_three, LeadinTheory.result_bind_ok, eadd0, eadd1, eadd2, eadd3,
    esbox0, esbox1, esbox2, esbox3, hm]

end ZkpVerified.PoseidonProof
