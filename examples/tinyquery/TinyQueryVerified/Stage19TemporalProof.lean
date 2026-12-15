import TinyQueryVerified.Stage19TemporalCaptured
import TinyQueryVerified.Stage19TemporalSpec
import LeadinTheory

namespace TinyQueryVerified.Stage19TemporalProof

open LeadinTrusted
open TinyQueryVerified.Stage19TemporalCaptured
open TinyQueryVerified.Stage19TemporalSpec

/-! ## Small arithmetic and slice helpers -/

private theorem int64_toInt_ofInt_nat {n : Nat} (h : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  unfold i64MaxInt at h
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem int64_add_one_toInt {x : I64} (hlo : -1 ≤ x.toInt) (hhi : x.toInt < i64MaxInt) :
    (x + (1 : I64)).toInt = x.toInt + 1 := by
  unfold i64MaxInt at hhi
  have h1 : (1 : I64).toInt = 1 := rfl
  have hmod : (Int64.ofInt (x.toInt + 1)).toInt = x.toInt + 1 :=
    Int64.toInt_ofInt_of_le (by omega) (by omega)
  rw [Int64.toInt_add, h1]
  rw [Int64.toInt_ofInt] at hmod
  exact hmod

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

private theorem array_ext_get {α : Type} {a b : Array α}
    (hsz : a.size = b.size)
    (hget : ∀ i (ha : i < a.size) (hb : i < b.size), a[i]'ha = b[i]'hb) :
    a = b := by
  apply Array.ext
  · exact hsz
  · intro i ha hb
    exact hget i ha hb

private theorem extract_size_of_le {α : Type} (s : Array α) (lo hi : Nat) (hhi : hi ≤ s.size) :
    (s.extract lo hi).size = hi - lo := by
  simp [Array.size_extract]
  omega

private theorem extract_get_of_lt {α : Type} (s : Array α) (lo hi i : Nat)
    (h : i < (s.extract lo hi).size) :
    (s.extract lo hi)[i]'h = s[lo + i]'(by simp [Array.size_extract] at h; omega) := by
  exact Array.getElem_extract h

private theorem result_bind_ok {α β : Type} (a : α) (f : α → Result β) :
    (Result.ok a >>= f) = f a := rfl

private theorem result_pure_eq {α : Type} (a : α) :
    (pure a : Result α) = Result.ok a := rfl

/-! ## 1. `is_digit` and `is_digits` -/

theorem is_digit_spec (b : U8) :
    is_digit b = .ok (isAsciiDigit b) := by
  rfl

private def isDigitsBody (s : OdinString) : I64 → Unit → Result (LoopStep Unit OdinBool) :=
  fun (i : I64) (__bst_2 : Unit) => do
    if (!((← is_digit ((← sliceGet (s) (i)))))) then do
      return LoopStep.ret (false)
    return LoopStep.cont ()

private theorem rangeLoopNat_is_digits (s : OdinString) (cur : Nat) (rem : Nat)
    (hbound : cur + rem = s.size) (hmax : (s.size : Int) ≤ i64MaxInt) :
    rangeLoopNat (cur : Int) rem () (isDigitsBody s) =
      if ∀ j (hj : j < s.size), cur ≤ j → isAsciiDigit (s[j]'hj) = true then
        .ok (.done ())
      else
        .ok (.ret false) := by
  induction rem generalizing cur with
  | zero =>
    unfold rangeLoopNat
    have hall : ∀ j (hj : j < s.size), cur ≤ j → isAsciiDigit (s[j]'hj) = true := by
      intro j hj hle; omega
    rw [if_pos hall]
  | succ k ih =>
    unfold rangeLoopNat
    have hcur_lt : cur < s.size := by omega
    have hcur_le : (cur : Int) ≤ i64MaxInt := by omega
    have hto : (Int64.ofInt (cur : Int)).toInt = (cur : Int) := int64_toInt_ofInt_nat hcur_le
    have hstep : isDigitsBody s (Int64.ofInt (cur : Int)) () =
        if isAsciiDigit (s[cur]'hcur_lt) then .ok (.cont ()) else .ok (.ret false) := by
      unfold isDigitsBody
      rw [sliceGet_of_lt hto hcur_lt, result_bind_ok, is_digit_spec, result_bind_ok]
      cases isAsciiDigit (s[cur]'hcur_lt) <;> rfl
    rw [hstep]
    cases hd : isAsciiDigit (s[cur]'hcur_lt)
    · have hnot : ¬(∀ j (hj : j < s.size), cur ≤ j → isAsciiDigit (s[j]'hj) = true) := by
        intro hall
        have := hall cur hcur_lt (Nat.le_refl cur)
        rw [hd] at this
        exact Bool.false_ne_true this
      rw [if_neg hnot]
      rfl
    · simp only [↓reduceIte, result_bind_ok]
      have hcast : (cur : Int) + 1 = ((cur + 1 : Nat) : Int) := by omega
      rw [hcast, ih (cur + 1) (by omega)]
      by_cases hall1 : ∀ j (hj : j < s.size), cur + 1 ≤ j → isAsciiDigit (s[j]'hj) = true
      · have hall0 : ∀ j (hj : j < s.size), cur ≤ j → isAsciiDigit (s[j]'hj) = true := by
          intro j hj hle
          by_cases heq : j = cur
          · subst heq; exact hd
          · exact hall1 j hj (by omega)
        rw [if_pos hall1, if_pos hall0]
      · have hnot0 : ¬(∀ j (hj : j < s.size), cur ≤ j → isAsciiDigit (s[j]'hj) = true) := by
          intro hall0
          exact hall1 (fun j hj hle => hall0 j hj (by omega))
        rw [if_neg hall1, if_neg hnot0]

theorem is_digits_spec (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    ∃ b : Bool, is_digits s = .ok b ∧ (b = true ↔ allAsciiDigits s) := by
  have hrew : is_digits s = (do
      match ← rangeLoop (0 : I64) (Int64.ofInt (s.size : Int)) () (isDigitsBody s) with
      | .ret __lret_3 => return __lret_3
      | .done _ => pure ()
      return true) := by
    unfold is_digits isDigitsBody
    rw [sliceLen_of_size_le hmax]
    rfl
  rw [hrew]
  unfold rangeLoop
  have h0 : (0 : I64).toInt = 0 := rfl
  have hsz : (Int64.ofInt (s.size : Int)).toInt = (s.size : Int) := int64_toInt_ofInt_nat hmax
  by_cases hpos : s.size = 0
  · have hlt : ¬((0 : I64).toInt < (Int64.ofInt (s.size : Int)).toInt) := by omega
    rw [if_neg hlt]
    refine ⟨true, rfl, ?_⟩
    constructor
    · intro _ i hi; omega
    · intro _; rfl
  · have hlt : (0 : I64).toInt < (Int64.ofInt (s.size : Int)).toInt := by omega
    rw [if_pos hlt]
    have hrem : ((Int64.ofInt (s.size : Int)).toInt - (0 : I64).toInt).toNat = s.size := by omega
    rw [hrem, h0]
    have hloop := rangeLoopNat_is_digits s 0 s.size (by omega) hmax
    have h0eq : (0 : Int) = ((0 : Nat) : Int) := rfl
    rw [h0eq, hloop]
    by_cases hall : ∀ j (hj : j < s.size), 0 ≤ j → isAsciiDigit (s[j]'hj) = true
    · rw [if_pos hall]
      refine ⟨true, rfl, ?_⟩
      constructor
      · intro _ j hj; exact hall j hj (Nat.zero_le j)
      · intro _; rfl
    · rw [if_neg hall]
      refine ⟨false, rfl, ?_⟩
      constructor
      · intro hf; cases hf
      · intro ha; exfalso; exact hall (fun j hj _ => ha j hj)

private theorem is_digits_fixed4 (s : OdinString) (h4 : s.size = 4) :
    is_digits s = .ok (isAsciiDigit (s[0]'(by omega)) && isAsciiDigit (s[1]'(by omega)) &&
      isAsciiDigit (s[2]'(by omega)) && isAsciiDigit (s[3]'(by omega))) := by
  have hmax : (s.size : Int) ≤ i64MaxInt := by unfold i64MaxInt; omega
  obtain ⟨b, hb, hiff⟩ := is_digits_spec s hmax
  rw [hb]
  congr 1
  cases hb0 : b
  · symm
    cases hd0 : isAsciiDigit (s[0]'(by omega)) <;>
    cases hd1 : isAsciiDigit (s[1]'(by omega)) <;>
    cases hd2 : isAsciiDigit (s[2]'(by omega)) <;>
    cases hd3 : isAsciiDigit (s[3]'(by omega)) <;> simp
    exfalso
    have ha : allAsciiDigits s := by
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> assumption
    have := hiff.mpr ha
    rw [hb0] at this; cases this
  · have ha := hiff.mp hb0
    simp [ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), ha 3 (by omega)]

private theorem is_digits_fixed2 (s : OdinString) (h2 : s.size = 2) :
    is_digits s = .ok (isAsciiDigit (s[0]'(by omega)) && isAsciiDigit (s[1]'(by omega))) := by
  have hmax : (s.size : Int) ≤ i64MaxInt := by unfold i64MaxInt; omega
  obtain ⟨b, hb, hiff⟩ := is_digits_spec s hmax
  rw [hb]
  congr 1
  cases hb0 : b
  · symm
    cases hd0 : isAsciiDigit (s[0]'(by omega)) <;>
    cases hd1 : isAsciiDigit (s[1]'(by omega)) <;> simp
    exfalso
    have ha : allAsciiDigits s := by
      intro i hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> assumption
    have := hiff.mpr ha
    rw [hb0] at this; cases this
  · have ha := hiff.mp hb0
    simp [ha 0 (by omega), ha 1 (by omega)]

/-! ## 2. `is_date` and `is_time` -/

theorem is_date_eq_bool (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    is_date s = .ok (isDateBool s) := by
  unfold is_date isDateBool
  rw [sliceLen_of_size_le hmax, result_bind_ok]
  by_cases h10 : s.size = 10
  · have heq10 : (Int64.ofInt (s.size : Int) == (10 : I64)) = true := by rw [h10]; rfl
    rw [if_pos heq10, dif_pos h10]
    have hsub1 : sliceSub s (0 : I64) (4 : I64) = .ok (s.extract 0 4) :=
      sliceSub_of_le (by decide) (by decide) (by change 4 ≤ s.size; omega)
    have hsub2 : sliceSub s (5 : I64) (7 : I64) = .ok (s.extract 5 7) :=
      sliceSub_of_le (by decide) (by decide) (by change 7 ≤ s.size; omega)
    have hsub3 : sliceSub s (8 : I64) (10 : I64) = .ok (s.extract 8 10) :=
      sliceSub_of_le (by decide) (by decide) (by change 10 ≤ s.size; omega)
    have hget4 : sliceGet s (4 : I64) = .ok (s[4]'(by omega)) :=
      sliceGet_of_lt (by decide) (by omega)
    have hget7 : sliceGet s (7 : I64) = .ok (s[7]'(by omega)) :=
      sliceGet_of_lt (by decide) (by omega)
    have hd1 : is_digits (s.extract 0 4) = .ok (
        isAsciiDigit (s[0]'(by omega)) && isAsciiDigit (s[1]'(by omega)) &&
        isAsciiDigit (s[2]'(by omega)) && isAsciiDigit (s[3]'(by omega))) := by
      have := is_digits_fixed4 (s.extract 0 4) (extract_size_of_le s 0 4 (by omega))
      simpa [extract_get_of_lt] using this
    have hd2 : is_digits (s.extract 5 7) = .ok (
        isAsciiDigit (s[5]'(by omega)) && isAsciiDigit (s[6]'(by omega))) := by
      have := is_digits_fixed2 (s.extract 5 7) (extract_size_of_le s 5 7 (by omega))
      simpa [extract_get_of_lt] using this
    have hd3 : is_digits (s.extract 8 10) = .ok (
        isAsciiDigit (s[8]'(by omega)) && isAsciiDigit (s[9]'(by omega))) := by
      have := is_digits_fixed2 (s.extract 8 10) (extract_size_of_le s 8 10 (by omega))
      simpa [extract_get_of_lt] using this
    rw [hsub1]
    dsimp only [Bind.bind, Pure.pure]
    rw [hd1]
    dsimp only [Bind.bind, Pure.pure]
    cases isAsciiDigit (s[0]'(by omega)) <;>
    cases isAsciiDigit (s[1]'(by omega)) <;>
    cases isAsciiDigit (s[2]'(by omega)) <;>
    cases isAsciiDigit (s[3]'(by omega)) <;>
    simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
    rw [hget4]
    dsimp only [Bind.bind, Pure.pure]
    cases (s[4]'(by omega) == (45 : U8)) <;>
    simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
    rw [hsub2]
    dsimp only [Bind.bind, Pure.pure]
    rw [hd2]
    dsimp only [Bind.bind, Pure.pure]
    cases isAsciiDigit (s[5]'(by omega)) <;>
    cases isAsciiDigit (s[6]'(by omega)) <;>
    simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
    rw [hget7]
    dsimp only [Bind.bind, Pure.pure]
    cases (s[7]'(by omega) == (45 : U8)) <;>
    simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
    rw [hsub3]
    dsimp only [Bind.bind, Pure.pure]
    rw [hd3]
  · have hne10 : (Int64.ofInt (s.size : Int) == (10 : I64)) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have hto := congrArg Int64.toInt h
      rw [int64_toInt_ofInt_nat hmax] at hto
      have h10' : (10 : I64).toInt = 10 := rfl
      omega
    rw [if_neg (by simp [hne10]), dif_neg h10]
    rfl

theorem isDateBool_iff_spec (s : OdinString) :
    isDateBool s = true ↔ isDateSpec s := by
  unfold isDateBool isDateSpec
  by_cases h10 : s.size = 10
  · rw [dif_pos h10]
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro h
      exact ⟨h10, h.1.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.2,
        h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    · rintro ⟨_, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
  · rw [dif_neg h10]
    constructor
    · intro hf; cases hf
    · rintro ⟨h, _⟩; exact absurd h h10

theorem is_date_spec (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    ∃ b : Bool, is_date s = .ok b ∧ (b = true ↔ isDateSpec s) :=
  ⟨isDateBool s, is_date_eq_bool s hmax, isDateBool_iff_spec s⟩

theorem is_time_eq_bool (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    is_time s = .ok (isTimeBool s) := by
  unfold is_time isTimeBool
  rw [sliceLen_of_size_le hmax, result_bind_ok]
  by_cases h8 : s.size = 8
  · have heq8 : (Int64.ofInt (s.size : Int) == (8 : I64)) = true := by rw [h8]; rfl
    rw [if_pos heq8, dif_pos h8]
    have hsub1 : sliceSub s (0 : I64) (2 : I64) = .ok (s.extract 0 2) :=
      sliceSub_of_le (by decide) (by decide) (by change 2 ≤ s.size; omega)
    have hsub2 : sliceSub s (3 : I64) (5 : I64) = .ok (s.extract 3 5) :=
      sliceSub_of_le (by decide) (by decide) (by change 5 ≤ s.size; omega)
    have hsub3 : sliceSub s (6 : I64) (8 : I64) = .ok (s.extract 6 8) :=
      sliceSub_of_le (by decide) (by decide) (by change 8 ≤ s.size; omega)
    have hget2 : sliceGet s (2 : I64) = .ok (s[2]'(by omega)) :=
      sliceGet_of_lt (by decide) (by omega)
    have hget5 : sliceGet s (5 : I64) = .ok (s[5]'(by omega)) :=
      sliceGet_of_lt (by decide) (by omega)
    have hd1 : is_digits (s.extract 0 2) = .ok (
        isAsciiDigit (s[0]'(by omega)) && isAsciiDigit (s[1]'(by omega))) := by
      have := is_digits_fixed2 (s.extract 0 2) (extract_size_of_le s 0 2 (by omega))
      simpa [extract_get_of_lt] using this
    have hd2 : is_digits (s.extract 3 5) = .ok (
        isAsciiDigit (s[3]'(by omega)) && isAsciiDigit (s[4]'(by omega))) := by
      have := is_digits_fixed2 (s.extract 3 5) (extract_size_of_le s 3 5 (by omega))
      simpa [extract_get_of_lt] using this
    have hd3 : is_digits (s.extract 6 8) = .ok (
        isAsciiDigit (s[6]'(by omega)) && isAsciiDigit (s[7]'(by omega))) := by
      have := is_digits_fixed2 (s.extract 6 8) (extract_size_of_le s 6 8 (by omega))
      simpa [extract_get_of_lt] using this
    rw [hsub1]
    dsimp only [Bind.bind, Pure.pure]
    rw [hd1]
    dsimp only [Bind.bind, Pure.pure]
    cases isAsciiDigit (s[0]'(by omega)) <;>
    cases isAsciiDigit (s[1]'(by omega)) <;>
    simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
    rw [hget2]
    dsimp only [Bind.bind, Pure.pure]
    cases (s[2]'(by omega) == (58 : U8)) <;>
    simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
    rw [hsub2]
    dsimp only [Bind.bind, Pure.pure]
    rw [hd2]
    dsimp only [Bind.bind, Pure.pure]
    cases isAsciiDigit (s[3]'(by omega)) <;>
    cases isAsciiDigit (s[4]'(by omega)) <;>
    simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
    rw [hget5]
    dsimp only [Bind.bind, Pure.pure]
    cases (s[5]'(by omega) == (58 : U8)) <;>
    simp only [Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
    rw [hsub3]
    dsimp only [Bind.bind, Pure.pure]
    rw [hd3]
  · have hne8 : (Int64.ofInt (s.size : Int) == (8 : I64)) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have hto := congrArg Int64.toInt h
      rw [int64_toInt_ofInt_nat hmax] at hto
      have h8' : (8 : I64).toInt = 8 := rfl
      omega
    rw [if_neg (by simp [hne8]), dif_neg h8]
    rfl

theorem isTimeBool_iff_spec (s : OdinString) :
    isTimeBool s = true ↔ isTimeSpec s := by
  unfold isTimeBool isTimeSpec
  by_cases h8 : s.size = 8
  · rw [dif_pos h8]
    simp only [Bool.and_eq_true, beq_iff_eq]
    constructor
    · intro h
      exact ⟨h8, h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2, h.1.1.1.1.1.2, h.1.1.1.1.2,
        h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    · rintro ⟨_, h0, h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  · rw [dif_neg h8]
    constructor
    · intro hf; cases hf
    · rintro ⟨h, _⟩; exact absurd h h8

theorem is_time_spec (s : OdinString) (hmax : (s.size : Int) ≤ i64MaxInt) :
    ∃ b : Bool, is_time s = .ok b ∧ (b = true ↔ isTimeSpec s) :=
  ⟨isTimeBool s, is_time_eq_bool s hmax, isTimeBool_iff_spec s⟩

/-! ## 3. `is_zero_offset` -/

private theorem arr_eq_singleton {α : Type} (a : Array α) (x : α)
    (h1 : a.size = 1) (h0 : a[0]'(by omega) = x) : a = #[x] := by
  apply array_ext_get
  · simpa using h1
  · intro i ha hb
    have hi : i = 0 := by simp at hb; omega
    subst hi; exact h0

private theorem arr_eq_3 {α : Type} (a : Array α) (x0 x1 x2 : α)
    (hsz : a.size = 3)
    (h0 : a[0]'(by omega) = x0) (h1 : a[1]'(by omega) = x1) (h2 : a[2]'(by omega) = x2) :
    a = #[x0, x1, x2] := by
  apply array_ext_get
  · simpa using hsz
  · intro i ha hb
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hb; omega
    rcases hi with rfl | rfl | rfl <;> assumption

private theorem arr_eq_5 {α : Type} (a : Array α) (x0 x1 x2 x3 x4 : α)
    (hsz : a.size = 5)
    (h0 : a[0]'(by omega) = x0) (h1 : a[1]'(by omega) = x1) (h2 : a[2]'(by omega) = x2)
    (h3 : a[3]'(by omega) = x3) (h4 : a[4]'(by omega) = x4) :
    a = #[x0, x1, x2, x3, x4] := by
  apply array_ext_get
  · simpa using hsz
  · intro i ha hb
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by simp at hb; omega
    rcases hi with rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem arr_eq_6 {α : Type} (a : Array α) (x0 x1 x2 x3 x4 x5 : α)
    (hsz : a.size = 6)
    (h0 : a[0]'(by omega) = x0) (h1 : a[1]'(by omega) = x1) (h2 : a[2]'(by omega) = x2)
    (h3 : a[3]'(by omega) = x3) (h4 : a[4]'(by omega) = x4) (h5 : a[5]'(by omega) = x5) :
    a = #[x0, x1, x2, x3, x4, x5] := by
  apply array_ext_get
  · simpa using hsz
  · intro i ha hb
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp at hb; omega
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem extract_get_eq {α : Type} {a b : Array α} {lo hi k : Nat}
    (heq : a.extract lo hi = b) (hk : k < b.size) (hhi : hi ≤ a.size) :
    a[lo + k]'(by
      have := congrArg Array.size heq
      rw [extract_size_of_le a lo hi hhi] at this
      omega) = b[k]'hk := by
  have hk' : k < (a.extract lo hi).size := by rw [heq]; exact hk
  have h1 : (a.extract lo hi)[k]'hk' = a[lo + k]'(by
      have := congrArg Array.size heq
      rw [extract_size_of_le a lo hi hhi] at this
      omega) := extract_get_of_lt a lo hi k hk'
  rw [← h1]
  subst heq
  rfl

theorem isZeroOffsetBool_iff_spec (tail : OdinString) :
    isZeroOffsetBool tail = true ↔ isZeroOffsetSpec tail := by
  unfold isZeroOffsetBool isZeroOffsetSpec
  simp [Bool.or_eq_true, beq_iff_eq, or_assoc]

theorem is_zero_offset_eq_bool (tail : OdinString) (hmax : (tail.size : Int) ≤ i64MaxInt) :
    is_zero_offset tail = .ok (isZeroOffsetBool tail) := by
  unfold is_zero_offset
  rw [sliceLen_of_size_le hmax]
  dsimp only [Bind.bind, Pure.pure]
  by_cases h0 : tail.size = 0
  · have hnil : tail = #[] := by
      apply array_ext_get; simpa using h0; intro i ha _; omega
    subst hnil
    rfl
  · have hne0 : (Int64.ofInt (tail.size : Int) == (0 : I64)) = false := by
      rw [beq_eq_false_iff_ne]
      intro h
      have hto := congrArg Int64.toInt h
      rw [int64_toInt_ofInt_nat hmax] at hto
      have hz : (0 : I64).toInt = 0 := rfl
      omega
    rw [if_neg (by simp [hne0])]
    have hget0 : sliceGet tail (0 : I64) = .ok (tail[0]'(by omega)) :=
      sliceGet_of_lt (by decide) (by omega)
    rw [hget0]
    dsimp only [Bind.bind, Pure.pure]
    by_cases hZ : (tail[0]'(by omega) == (90 : U8) || tail[0]'(by omega) == (122 : U8)) = true
    · rw [if_pos hZ]
      congr 1
      by_cases h1 : tail.size = 1
      · have heq1 : (Int64.ofInt (tail.size : Int) == (1 : I64)) = true := by rw [h1]; rfl
        rw [heq1]
        symm
        rw [isZeroOffsetBool_iff_spec]
        simp only [Bool.or_eq_true, beq_iff_eq] at hZ
        rcases hZ with h90 | h122
        · right; left; exact arr_eq_singleton tail (90 : U8) h1 h90
        · right; right; left; exact arr_eq_singleton tail (122 : U8) h1 h122
      · have hne1 : (Int64.ofInt (tail.size : Int) == (1 : I64)) = false := by
          rw [beq_eq_false_iff_ne]
          intro h
          have hto := congrArg Int64.toInt h
          rw [int64_toInt_ofInt_nat hmax] at hto
          have h1' : (1 : I64).toInt = 1 := rfl
          omega
        rw [hne1]
        symm
        rw [Bool.eq_false_iff]
        intro hspec
        have hs := (isZeroOffsetBool_iff_spec tail).mp hspec
        simp only [Bool.or_eq_true, beq_iff_eq] at hZ
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    · rw [if_neg hZ]
      by_cases hPM : (tail[0]'(by omega) == (43 : U8) || tail[0]'(by omega) == (45 : U8)) = true
      · rw [if_pos hPM]
        have hsub : sliceSub tail (1 : I64) (Int64.ofInt (tail.size : Int)) =
            .ok (tail.extract 1 tail.size) := by
          have := sliceSub_of_le (s := tail) (lo := (1 : I64)) (hi := Int64.ofInt (tail.size : Int))
            (by decide)
            (by rw [int64_toInt_ofInt_nat hmax]; have h1' : (1 : I64).toInt = 1 := rfl; omega)
            (by rw [int64_toInt_ofInt_nat hmax]; omega)
          simpa [int64_toInt_ofInt_nat hmax] using this
        rw [hsub]
        dsimp only [Bind.bind, Pure.pure]
        have hrest_sz : (tail.extract 1 tail.size).size = tail.size - 1 :=
          extract_size_of_le tail 1 tail.size (Nat.le_refl _)
        have hrest_max : ((tail.extract 1 tail.size).size : Int) ≤ i64MaxInt := by omega
        rw [sliceLen_of_size_le hrest_max]
        dsimp only [Bind.bind, Pure.pure]
        simp only [Bool.or_eq_true, beq_iff_eq] at hPM
        by_cases h3 : tail.size = 3
        · have heq2 : (Int64.ofInt ((tail.extract 1 tail.size).size : Int) == (2 : I64)) = true := by
            rw [hrest_sz, h3]; rfl
          rw [heq2]; simp only [↓reduceIte, Pure.pure]
          congr 1
          cases hreq : (tail.extract 1 tail.size == (#[(48 : U8), (48 : U8)] : OdinString))
          · symm
            rw [Bool.eq_false_iff]
            intro hspec
            have hs := (isZeroOffsetBool_iff_spec tail).mp hspec
            rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
          · symm
            rw [isZeroOffsetBool_iff_spec]
            have hreq' : tail.extract 1 tail.size = #[(48 : U8), (48 : U8)] := beq_iff_eq.mp hreq
            have hb1 : tail[1]'(by omega) = (48 : U8) :=
              extract_get_eq hreq' (k := 0) (by decide) (Nat.le_refl _)
            have hb2 : tail[2]'(by omega) = (48 : U8) :=
              extract_get_eq hreq' (k := 1) (by decide) (Nat.le_refl _)
            rcases hPM with h43 | h45
            · right; right; right; left; exact arr_eq_3 tail 43 48 48 h3 h43 hb1 hb2
            · right; right; right; right; left; exact arr_eq_3 tail 45 48 48 h3 h45 hb1 hb2
        · have hne2 : (Int64.ofInt ((tail.extract 1 tail.size).size : Int) == (2 : I64)) = false := by
            rw [beq_eq_false_iff_ne]
            intro h
            have hto := congrArg Int64.toInt h
            rw [int64_toInt_ofInt_nat hrest_max] at hto
            have h2' : (2 : I64).toInt = 2 := rfl
            omega
          rw [hne2]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : tail.size = 5
          · have heq4 : (Int64.ofInt ((tail.extract 1 tail.size).size : Int) == (4 : I64)) = true := by
              rw [hrest_sz, h5]; rfl
            rw [heq4]; simp only [↓reduceIte, Pure.pure]
            congr 1
            cases hreq : (tail.extract 1 tail.size == (#[(48 : U8), (48 : U8), (48 : U8), (48 : U8)] : OdinString))
            · symm
              rw [Bool.eq_false_iff]
              intro hspec
              have hs := (isZeroOffsetBool_iff_spec tail).mp hspec
              rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
            · symm
              rw [isZeroOffsetBool_iff_spec]
              have hreq' : tail.extract 1 tail.size = #[(48 : U8), (48 : U8), (48 : U8), (48 : U8)] :=
                beq_iff_eq.mp hreq
              have hb1 : tail[1]'(by omega) = (48 : U8) :=
                extract_get_eq hreq' (k := 0) (by decide) (Nat.le_refl _)
              have hb2 : tail[2]'(by omega) = (48 : U8) :=
                extract_get_eq hreq' (k := 1) (by decide) (Nat.le_refl _)
              have hb3 : tail[3]'(by omega) = (48 : U8) :=
                extract_get_eq hreq' (k := 2) (by decide) (Nat.le_refl _)
              have hb4 : tail[4]'(by omega) = (48 : U8) :=
                extract_get_eq hreq' (k := 3) (by decide) (Nat.le_refl _)
              rcases hPM with h43 | h45
              · right; right; right; right; right; left
                exact arr_eq_5 tail 43 48 48 48 48 h5 h43 hb1 hb2 hb3 hb4
              · right; right; right; right; right; right; left
                exact arr_eq_5 tail 45 48 48 48 48 h5 h45 hb1 hb2 hb3 hb4
          · have hne4 : (Int64.ofInt ((tail.extract 1 tail.size).size : Int) == (4 : I64)) = false := by
              rw [beq_eq_false_iff_ne]
              intro h
              have hto := congrArg Int64.toInt h
              rw [int64_toInt_ofInt_nat hrest_max] at hto
              have h4' : (4 : I64).toInt = 4 := rfl
              omega
            rw [hne4]; simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : tail.size = 6
            · have heq5 : (Int64.ofInt ((tail.extract 1 tail.size).size : Int) == (5 : I64)) = true := by
                rw [hrest_sz, h6]; rfl
              rw [heq5]; simp only [↓reduceIte]
              have hsubA : sliceSub (tail.extract 1 tail.size) (0 : I64) (2 : I64) = .ok ((tail.extract 1 tail.size).extract 0 2) :=
                sliceSub_of_le (by decide) (by decide) (by change 2 ≤ (tail.extract 1 tail.size).size; omega)
              have hsubB : sliceSub (tail.extract 1 tail.size) (3 : I64) (5 : I64) = .ok ((tail.extract 1 tail.size).extract 3 5) :=
                sliceSub_of_le (by decide) (by decide) (by change 5 ≤ (tail.extract 1 tail.size).size; omega)
              have hget2 : sliceGet (tail.extract 1 tail.size) (2 : I64) = .ok ((tail.extract 1 tail.size)[2]'(by omega)) :=
                sliceGet_of_lt (by decide) (by omega)
              rw [hsubA]
              dsimp only [Bind.bind, Pure.pure]
              by_cases hc1 : ((tail.extract 1 tail.size).extract 0 2 == (#[(48 : U8), (48 : U8)] : OdinString)) = true
              · rw [hc1]; simp only [↓reduceIte]
                rw [hget2]
                dsimp only [Bind.bind, Pure.pure]
                by_cases hc2 : ((tail.extract 1 tail.size)[2]'(by omega) == (58 : U8)) = true
                · rw [hc2]; simp only [↓reduceIte]
                  rw [hsubB]
                  dsimp only [Bind.bind, Pure.pure]
                  congr 1
                  cases hc3 : ((tail.extract 1 tail.size).extract 3 5 == (#[(48 : U8), (48 : U8)] : OdinString))
                  · symm
                    rw [Bool.eq_false_iff]
                    intro hspec
                    have hs := (isZeroOffsetBool_iff_spec tail).mp hspec
                    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                      simp_all
                  · symm
                    rw [isZeroOffsetBool_iff_spec]
                    let rest := tail.extract 1 tail.size
                    have hrsz : rest.size = 5 := by dsimp only [rest]; omega
                    have heqA : rest.extract 0 2 = #[(48 : U8), (48 : U8)] := beq_iff_eq.mp hc1
                    have heqB : rest.extract 3 5 = #[(48 : U8), (48 : U8)] := beq_iff_eq.mp hc3
                    have hr0 : rest[0]'(by omega) = (48 : U8) :=
                      extract_get_eq heqA (k := 0) (by decide) (by omega)
                    have hr1 : rest[1]'(by omega) = (48 : U8) :=
                      extract_get_eq heqA (k := 1) (by decide) (by omega)
                    have hr2 : rest[2]'(by omega) = (58 : U8) := beq_iff_eq.mp hc2
                    have hr3 : rest[3]'(by omega) = (48 : U8) :=
                      extract_get_eq heqB (k := 0) (by decide) (by omega)
                    have hr4 : rest[4]'(by omega) = (48 : U8) :=
                      extract_get_eq heqB (k := 1) (by decide) (by omega)
                    have ht1 : tail[1]'(by omega) = (48 : U8) := by
                      simpa [rest, extract_get_of_lt] using hr0
                    have ht2 : tail[2]'(by omega) = (48 : U8) := by
                      simpa [rest, extract_get_of_lt] using hr1
                    have ht3 : tail[3]'(by omega) = (58 : U8) := by
                      simpa [rest, extract_get_of_lt] using hr2
                    have ht4 : tail[4]'(by omega) = (48 : U8) := by
                      simpa [rest, extract_get_of_lt] using hr3
                    have ht5 : tail[5]'(by omega) = (48 : U8) := by
                      simpa [rest, extract_get_of_lt] using hr4
                    rcases hPM with h43 | h45
                    · right; right; right; right; right; right; right; left
                      exact arr_eq_6 tail 43 48 48 58 48 48 h6 h43 ht1 ht2 ht3 ht4 ht5
                    · right; right; right; right; right; right; right; right
                      exact arr_eq_6 tail 45 48 48 58 48 48 h6 h45 ht1 ht2 ht3 ht4 ht5
                · simp only [hc2, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
                  congr 1; symm
                  rw [Bool.eq_false_iff]
                  intro hspec
                  have hs := (isZeroOffsetBool_iff_spec tail).mp hspec
                  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                    simp_all
              · simp only [hc1, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
                congr 1; symm
                rw [Bool.eq_false_iff]
                intro hspec
                have hs := (isZeroOffsetBool_iff_spec tail).mp hspec
                rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  simp_all
            · have hne5 : (Int64.ofInt ((tail.extract 1 tail.size).size : Int) == (5 : I64)) = false := by
                rw [beq_eq_false_iff_ne]
                intro h
                have hto := congrArg Int64.toInt h
                rw [int64_toInt_ofInt_nat hrest_max] at hto
                have h5' : (5 : I64).toInt = 5 := rfl
                omega
              rw [hne5]; simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
              congr 1; symm
              rw [Bool.eq_false_iff]
              intro hspec
              have hs := (isZeroOffsetBool_iff_spec tail).mp hspec
              rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
      · simp only [hPM, Bool.false_eq_true, ↓reduceIte, Bind.bind, Pure.pure]
        congr 1; symm
        rw [Bool.eq_false_iff]
        intro hspec
        have hs := (isZeroOffsetBool_iff_spec tail).mp hspec
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem is_zero_offset_spec (tail : OdinString) (hmax : (tail.size : Int) ≤ i64MaxInt) :
    ∃ b : Bool, is_zero_offset tail = .ok b ∧ (b = true ↔ isZeroOffsetSpec tail) :=
  ⟨isZeroOffsetBool tail, is_zero_offset_eq_bool tail hmax, isZeroOffsetBool_iff_spec tail⟩

/-! ## 4. `normalize_timestamp` exact equivalence, preservation, and idempotence -/

private theorem scanDigitsAux_bound (s : OdinString) (j rem : Nat) (h : j + rem ≤ s.size) :
    j ≤ scanDigitsAux s j rem ∧ scanDigitsAux s j rem ≤ j + rem := by
  induction rem generalizing j with
  | zero => simp [scanDigitsAux]
  | succ k ih =>
    unfold scanDigitsAux
    have hlt : j < s.size := by omega
    rw [dif_pos hlt]
    cases isAsciiDigit (s[j]'hlt)
    · simp
    · simp only [↓reduceIte]
      have ⟨h1, h2⟩ := ih (j + 1) (by omega)
      omega

private def fracScanCond (text : OdinString) : (I64 × I64) → Result Bool :=
  fun (__cst_10 : (I64 × I64)) => do
    let (__cst_10_frac_end, __cst_10_j) := __cst_10
    let _frac_end : I64 := __cst_10_frac_end
    let j : I64 := __cst_10_j
    pure ((← (if (j < (← sliceLen (text))) then (do pure ((← is_digit ((← sliceGet (text) (j)))))) else pure false)))

private def fracScanBody : (I64 × I64) → Result (LoopStep (I64 × I64) OdinString) :=
  fun (__bst_11 : (I64 × I64)) => do
    let (__bst_11_frac_end, __bst_11_j) := __bst_11
    let mut frac_end : I64 := __bst_11_frac_end
    let mut j : I64 := __bst_11_j
    let __asgn_12 : I64 := (1 : I64)
    let __upd_13 : I64 := (j + __asgn_12)
    j := __upd_13
    return LoopStep.cont (frac_end, j)

private theorem whileLoop_scanDigits (text : OdinString) (fuel : Nat) (fe j : Nat)
    (hmax : (text.size : Int) < i64MaxInt)
    (hj : j ≤ text.size) (hfe : (fe : Int) ≤ i64MaxInt)
    (hfuel : text.size - j + 1 ≤ fuel) :
    whileLoop fuel (fracScanCond text) fracScanBody
      (Int64.ofInt (fe : Int), Int64.ofInt (j : Int)) =
      .ok (.done (Int64.ofInt (fe : Int), Int64.ofInt ((scanDigitsAux text j (text.size - j) : Nat) : Int))) := by
  induction fuel generalizing j with
  | zero => omega
  | succ f' ih =>
    unfold whileLoop
    have hmax' : (text.size : Int) ≤ i64MaxInt := by omega
    have hj_to : (Int64.ofInt (j : Int)).toInt = (j : Int) := int64_toInt_ofInt_nat (by omega)
    have hsz_to : (Int64.ofInt (text.size : Int)).toInt = (text.size : Int) := int64_toInt_ofInt_nat hmax'
    have hcond : fracScanCond text (Int64.ofInt (fe : Int), Int64.ofInt (j : Int)) =
        .ok (if h : j < text.size then isAsciiDigit (text[j]'h) else false) := by
      unfold fracScanCond
      dsimp only
      rw [sliceLen_of_size_le hmax']
      dsimp only [Bind.bind, Pure.pure]
      by_cases hlt : j < text.size
      · have hlt_i64 : Int64.ofInt (j : Int) < Int64.ofInt (text.size : Int) := by
          rw [Int64.lt_iff_toInt_lt, hj_to, hsz_to]; omega
        rw [if_pos hlt_i64, dif_pos hlt, sliceGet_of_lt hj_to hlt]
        dsimp only [Bind.bind, Pure.pure]
        rw [is_digit_spec]
      · have hge : ¬(Int64.ofInt (j : Int) < Int64.ofInt (text.size : Int)) := by
          rw [Int64.lt_iff_toInt_lt, hj_to, hsz_to]; omega
        rw [if_neg hge, dif_neg hlt]
    rw [hcond]
    dsimp only [Bind.bind, Pure.pure]
    by_cases hlt : j < text.size
    · rw [dif_pos hlt]
      have hrem : text.size - j = (text.size - (j + 1)) + 1 := by omega
      cases hd : isAsciiDigit (text[j]'hlt)
      · simp only [Bool.not_false, ↓reduceIte]
        rw [hrem]; unfold scanDigitsAux; simp [hlt, hd]
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hbody : fracScanBody (Int64.ofInt (fe : Int), Int64.ofInt (j : Int)) =
            .ok (.cont (Int64.ofInt (fe : Int), Int64.ofInt ((j + 1 : Nat) : Int))) := by
          unfold fracScanBody
          dsimp only [Pure.pure]
          have hadd : Int64.ofInt (j : Int) + (1 : I64) = Int64.ofInt ((j + 1 : Nat) : Int) := by
            apply Int64.toInt_inj.mp
            rw [int64_add_one_toInt (by rw [hj_to]; omega) (by rw [hj_to]; omega), hj_to,
              int64_toInt_ofInt_nat (by omega)]
            omega
          rw [hadd]
        rw [hbody]
        dsimp only [Bind.bind, Pure.pure]
        rw [ih (j + 1) (by omega) (by omega)]
        conv => rhs; rw [hrem]; unfold scanDigitsAux
        simp [hlt, hd]
    · rw [dif_neg hlt]
      simp only [Bool.not_false, ↓reduceIte]
      have hrem0 : text.size - j = 0 := by omega
      rw [hrem0]
      rfl

private theorem trimRight_zeros_eq (s : OdinString) (n : Nat) :
    odinStringTrimRightAux s (#[(48 : U8)] : OdinString) n = stripTrailingZerosAux s n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold odinStringTrimRightAux stripTrailingZerosAux
    by_cases hlt : k < s.size
    · rw [dif_pos hlt, dif_pos hlt]
      have hcont : (#[(48 : U8)] : OdinString).contains (s[k]'hlt) = (s[k]'hlt == (48 : U8)) := by
        cases h : (s[k]'hlt == (48 : U8))
        · rw [Bool.eq_false_iff]
          intro hc
          have hmem := Array.contains_iff_mem.mp hc
          simp at hmem
          rw [hmem] at h; cases h
        · have heq : s[k]'hlt = (48 : U8) := beq_iff_eq.mp h
          rw [heq]
          exact Array.contains_iff_mem.mpr (by simp)
      rw [hcont]
      cases (s[k]'hlt == (48 : U8))
      · rfl
      · exact ih
    · rw [dif_neg hlt, dif_neg hlt]

private theorem odinStringTrimRight_zeros (s : OdinString) :
    odinStringTrimRight s (#[(48 : U8)] : OdinString) = .ok (stripTrailingZeros s) := by
  unfold odinStringTrimRight stripTrailingZeros
  have hnot : (#[(48 : U8)] : OdinString).any (fun b => decide (b ≥ (128 : U8))) = false := by
    rw [Bool.eq_false_iff]
    intro ha
    obtain ⟨i, hi, hge⟩ := Array.any_iff_exists.mp ha
    have hsz1 : (#[(48 : U8)] : OdinString).size = 1 := rfl
    have hi0 : i = 0 := by omega
    subst hi0
    have h48 : ¬((48 : U8) ≥ (128 : U8)) := by decide
    exact h48 (of_decide_eq_true hge.2.2)
  rw [if_neg (by simp [hnot]), trimRight_zeros_eq]

private theorem stripTrailingZerosAux_size_le (s : OdinString) (n : Nat) (hn : n ≤ s.size) :
    (stripTrailingZerosAux s n).size ≤ n := by
  induction n with
  | zero => simp [stripTrailingZerosAux]
  | succ k ih =>
    unfold stripTrailingZerosAux
    have hk : k < s.size := by omega
    rw [dif_pos hk]
    cases (s[k]'hk == (48 : U8))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [extract_size_of_le s 0 (k + 1) hn]; omega
    · simp only [↓reduceIte]; have := ih (by omega); omega

private theorem stripTrailingZerosAux_get (s : OdinString) (n : Nat) (hn : n ≤ s.size) :
    ∀ i (hi : i < (stripTrailingZerosAux s n).size),
      (stripTrailingZerosAux s n)[i]'hi = s[i]'(by have := stripTrailingZerosAux_size_le s n hn; omega) := by
  induction n with
  | zero => intro i hi; simp [stripTrailingZerosAux] at hi
  | succ k ih =>
    intro i hi
    unfold stripTrailingZerosAux at hi ⊢
    have hk : k < s.size := by omega
    simp only [hk, ↓reduceDIte] at hi ⊢
    by_cases hz : (s[k]'hk == (48 : U8)) = true
    · simp only [hz, ↓reduceIte] at hi ⊢
      exact ih (by omega) i hi
    · simp only [hz, ↓reduceIte] at hi ⊢
      simpa using extract_get_of_lt s 0 (k + 1) i hi

private theorem stripTrailingZerosAux_last_ne (s : OdinString) (n : Nat) (hn : n ≤ s.size) :
    ∀ hpos : 0 < (stripTrailingZerosAux s n).size,
      (stripTrailingZerosAux s n)[(stripTrailingZerosAux s n).size - 1]'(by omega) ≠ (48 : U8) := by
  induction n with
  | zero => intro hpos; simp [stripTrailingZerosAux] at hpos
  | succ k ih =>
    intro hpos
    unfold stripTrailingZerosAux at hpos ⊢
    have hk : k < s.size := by omega
    simp only [hk, ↓reduceDIte] at hpos ⊢
    by_cases hz : (s[k]'hk == (48 : U8)) = true
    · simp only [hz, ↓reduceIte] at hpos ⊢
      exact ih (by omega) hpos
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hpos ⊢
      have hsz : (s.extract 0 (k + 1)).size = k + 1 := extract_size_of_le s 0 (k + 1) hn
      have heq : (s.extract 0 (k + 1))[(s.extract 0 (k + 1)).size - 1]'(by omega) = s[k]'hk := by
        have := extract_get_of_lt s 0 (k + 1) ((s.extract 0 (k + 1)).size - 1) (by omega)
        simpa [hsz] using this
      rw [heq]
      exact beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hz)

private theorem odinStringBuilderMakeLenCap_zero (text : OdinString)
    (hmax : (text.size : Int) < i64MaxInt) :
    odinStringBuilderMakeLenCap (0 : I64) (Int64.ofInt (text.size : Int) + (1 : I64)) =
      .ok (#[] : OdinString) := by
  unfold odinStringBuilderMakeLenCap
  have hmax' : (text.size : Int) ≤ i64MaxInt := by omega
  have hsz_to : (Int64.ofInt (text.size : Int)).toInt = (text.size : Int) := int64_toInt_ofInt_nat hmax'
  have hadd : (Int64.ofInt (text.size : Int) + (1 : I64)).toInt = (text.size : Int) + 1 := by
    rw [int64_add_one_toInt (by rw [hsz_to]; omega) (by rw [hsz_to]; omega), hsz_to]
  have hz : (0 : I64).toInt = 0 := rfl
  have hcond : ¬((((0 : I64).toInt < 0) || ((Int64.ofInt (text.size : Int) + (1 : I64)).toInt < 0)) ||
      ((0 : I64).toInt > (Int64.ofInt (text.size : Int) + (1 : I64)).toInt)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  rw [if_neg hcond]
  rfl

/-- Shared tail of `normalize_timestamp` once `text.size ≥ 19`, `is_date`, separator, and `is_time` succeed. -/
private theorem normalize_timestamp_tail (fuel : Nat) (text : OdinString)
    (hmax : (text.size : Int) < i64MaxInt) (hfuel : text.size + 1 ≤ fuel)
    (h19 : ¬(text.size < 19)) :
    (do
      let mut frac_end : I64 := (19 : I64)
      if (← (if ((← sliceLen text) > (19 : I64)) then (do pure (((← sliceGet text (19 : I64)) == (46 : U8)))) else pure false)) then do
        let mut j : I64 := (20 : I64)
        match ← whileLoop fuel (fracScanCond text) fracScanBody (frac_end, j) with
        | .ret __lret_14 => return __lret_14
        | .done __ldone_15 => do
          frac_end := __ldone_15.1
          j := __ldone_15.2
        if (j == (20 : I64)) then do
          return text
        frac_end := j
      if (← (if (frac_end < (← sliceLen text)) then (do pure ((!((← is_zero_offset ((← sliceSub text frac_end (← sliceLen text)))))))) else pure false)) then do
        return text
      let mut b : OdinString := (← odinStringBuilderMakeLenCap (0 : I64) ((← sliceLen text) + (1 : I64)))
      b := b ++ (← sliceSub text (0 : I64) (10 : I64))
      b := b.push (84 : U8)
      b := b ++ (← sliceSub text (11 : I64) (19 : I64))
      if (frac_end > (19 : I64)) then do
        let frac : OdinString := (← odinStringTrimRight (← sliceSub text (20 : I64) frac_end) (#[(48 : U8)] : OdinString))
        if ((← sliceLen frac) > (0 : I64)) then do
          b := b.push (46 : U8)
          b := b ++ frac
      b := b.push (90 : U8)
      return b) =
    .ok (let p := parseFracEnd text
      if !p.1 then text
      else if p.2 < text.size && !isZeroOffsetBool (text.extract p.2 text.size) then text
      else
        let base := ((#[] : OdinString) ++ text.extract 0 10).push (84 : U8) ++ text.extract 11 19
        let withFrac :=
          if p.2 > 19 then
            let frac := stripTrailingZeros (text.extract 20 p.2)
            if frac.size > 0 then (base.push (46 : U8)) ++ frac else base
          else base
        withFrac.push (90 : U8)) := by
  have hmax' : (text.size : Int) ≤ i64MaxInt := by omega
  have hsz_to : (Int64.ofInt (text.size : Int)).toInt = (text.size : Int) := int64_toInt_ofInt_nat hmax'
  have h19_to : (19 : I64).toInt = 19 := rfl
  have hsubD : sliceSub text (0 : I64) (10 : I64) = .ok (text.extract 0 10) :=
    sliceSub_of_le (by decide) (by decide) (by change 10 ≤ text.size; omega)
  have hsubT : sliceSub text (11 : I64) (19 : I64) = .ok (text.extract 11 19) :=
    sliceSub_of_le (by decide) (by decide) (by change 19 ≤ text.size; omega)
  have hbmk := odinStringBuilderMakeLenCap_zero text hmax
  have hbuild : ∀ (fe : Nat) (hfe_ge : 19 ≤ fe) (hfe_le : fe ≤ text.size),
      (do
        if (← (if (Int64.ofInt (fe : Int) < (← sliceLen text)) then (do pure ((!((← is_zero_offset ((← sliceSub text (Int64.ofInt (fe : Int)) (← sliceLen text)))))))) else pure false)) then do
          return text
        let mut b : OdinString := (← odinStringBuilderMakeLenCap (0 : I64) ((← sliceLen text) + (1 : I64)))
        b := b ++ (← sliceSub text (0 : I64) (10 : I64))
        b := b.push (84 : U8)
        b := b ++ (← sliceSub text (11 : I64) (19 : I64))
        if (Int64.ofInt (fe : Int) > (19 : I64)) then do
          let frac : OdinString := (← odinStringTrimRight (← sliceSub text (20 : I64) (Int64.ofInt (fe : Int))) (#[(48 : U8)] : OdinString))
          if ((← sliceLen frac) > (0 : I64)) then do
            b := b.push (46 : U8)
            b := b ++ frac
        b := b.push (90 : U8)
        return b) =
      .ok (if fe < text.size && !isZeroOffsetBool (text.extract fe text.size) then text
        else
          let base := ((#[] : OdinString) ++ text.extract 0 10).push (84 : U8) ++ text.extract 11 19
          let withFrac :=
            if fe > 19 then
              let frac := stripTrailingZeros (text.extract 20 fe)
              if frac.size > 0 then (base.push (46 : U8)) ++ frac else base
            else base
          withFrac.push (90 : U8)) := by
    intro fe hfe_ge hfe_le
    have hfe_max : (fe : Int) ≤ i64MaxInt := by omega
    have hfe_to : (Int64.ofInt (fe : Int)).toInt = (fe : Int) := int64_toInt_ofInt_nat hfe_max
    rw [sliceLen_of_size_le hmax']
    dsimp only [Bind.bind, Pure.pure]
    have htail_step :
        (if Int64.ofInt (fe : Int) < Int64.ofInt (text.size : Int) then
          (sliceSub text (Int64.ofInt (fe : Int)) (Int64.ofInt (text.size : Int)) >>= fun x =>
            is_zero_offset x >>= fun y => pure (!y))
        else pure false) =
        .ok (decide (fe < text.size) && !isZeroOffsetBool (text.extract fe text.size)) := by
      by_cases hlt : fe < text.size
      · have hlt_i : Int64.ofInt (fe : Int) < Int64.ofInt (text.size : Int) := by
          rw [Int64.lt_iff_toInt_lt, hfe_to, hsz_to]; omega
        rw [if_pos hlt_i, decide_eq_true hlt, Bool.true_and]
        have hsubTail : sliceSub text (Int64.ofInt (fe : Int)) (Int64.ofInt (text.size : Int)) =
            .ok (text.extract fe text.size) := by
          have := sliceSub_of_le (s := text) (lo := Int64.ofInt (fe : Int)) (hi := Int64.ofInt (text.size : Int))
            (by rw [hfe_to]; omega) (by rw [hfe_to, hsz_to]; omega) (by rw [hsz_to]; omega)
          simpa [hfe_to, hsz_to] using this
        rw [hsubTail]
        dsimp only [Bind.bind, Pure.pure]
        have htailMax : ((text.extract fe text.size).size : Int) ≤ i64MaxInt := by
          rw [extract_size_of_le text fe text.size (Nat.le_refl _)]; omega
        rw [is_zero_offset_eq_bool (text.extract fe text.size) htailMax]
      · have hlt_i : ¬(Int64.ofInt (fe : Int) < Int64.ofInt (text.size : Int)) := by
          rw [Int64.lt_iff_toInt_lt, hfe_to, hsz_to]; omega
        rw [if_neg hlt_i, decide_eq_false hlt, Bool.false_and]
        rfl
    dsimp only [Bind.bind, Pure.pure] at htail_step
    rw [htail_step]
    dsimp only
    cases (decide (fe < text.size) && !isZeroOffsetBool (text.extract fe text.size))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hbmk]
      dsimp only [Bind.bind, Pure.pure]
      rw [hsubD]
      dsimp only [Bind.bind, Pure.pure]
      rw [hsubT]
      dsimp only [Bind.bind, Pure.pure]
      by_cases hfegt : fe > 19
      · have hfegt_i : Int64.ofInt (fe : Int) > (19 : I64) := by
          change (19 : I64) < Int64.ofInt (fe : Int)
          rw [Int64.lt_iff_toInt_lt, hfe_to, h19_to]; omega
        rw [if_pos hfegt_i, if_pos hfegt]
        have hsubF : sliceSub text (20 : I64) (Int64.ofInt (fe : Int)) =
            .ok (text.extract 20 fe) := by
          have := sliceSub_of_le (s := text) (lo := (20 : I64)) (hi := Int64.ofInt (fe : Int))
            (by decide) (by rw [hfe_to]; have h20' : (20 : I64).toInt = 20 := rfl; omega)
            (by rw [hfe_to]; omega)
          simpa [hfe_to] using this
        rw [hsubF]
        dsimp only [Bind.bind, Pure.pure]
        rw [odinStringTrimRight_zeros]
        dsimp only [Bind.bind, Pure.pure]
        let frac := stripTrailingZeros (text.extract 20 fe)
        have hfrac_le : frac.size ≤ fe - 20 := by
          unfold frac stripTrailingZeros
          have h := stripTrailingZerosAux_size_le (text.extract 20 fe) (text.extract 20 fe).size (Nat.le_refl _)
          have hsz := extract_size_of_le text 20 fe hfe_le
          omega
        have hfrac_max : (frac.size : Int) ≤ i64MaxInt := by omega
        rw [sliceLen_of_size_le hfrac_max]
        dsimp only [Bind.bind, Pure.pure]
        have hf_to : (Int64.ofInt (frac.size : Int)).toInt = (frac.size : Int) :=
          int64_toInt_ofInt_nat hfrac_max
        by_cases hfpos : frac.size > 0
        · have hfpos_i : Int64.ofInt (frac.size : Int) > (0 : I64) := by
            change (0 : I64) < Int64.ofInt (frac.size : Int)
            rw [Int64.lt_iff_toInt_lt, hf_to]; have hz : (0 : I64).toInt = 0 := rfl; omega
          rw [if_pos hfpos_i, if_pos hfpos]
        · have hfpos_i : ¬(Int64.ofInt (frac.size : Int) > (0 : I64)) := by
            change ¬((0 : I64) < Int64.ofInt (frac.size : Int))
            rw [Int64.lt_iff_toInt_lt, hf_to]; have hz : (0 : I64).toInt = 0 := rfl; omega
          rw [if_neg hfpos_i, if_neg hfpos]
      · have hfegt_i : ¬(Int64.ofInt (fe : Int) > (19 : I64)) := by
          change ¬((19 : I64) < Int64.ofInt (fe : Int))
          rw [Int64.lt_iff_toInt_lt, hfe_to, h19_to]; omega
        rw [if_neg hfegt_i, if_neg hfegt]
    · simp only [↓reduceIte]
  unfold parseFracEnd
  rw [sliceLen_of_size_le hmax']
  dsimp only [Bind.bind, Pure.pure]
  by_cases hgt19 : 19 < text.size
  · have hgt19_i : Int64.ofInt (text.size : Int) > (19 : I64) := by
      change (19 : I64) < Int64.ofInt (text.size : Int)
      rw [Int64.lt_iff_toInt_lt, hsz_to, h19_to]; omega
    rw [if_pos hgt19_i, dif_pos hgt19, sliceGet_of_lt (by decide) hgt19]
    dsimp only [Bind.bind, Pure.pure]
    cases hdot : (text[19]'hgt19 == (46 : U8))
    · simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte]
      have hb := hbuild 19 (Nat.le_refl 19) (by omega)
      rw [sliceLen_of_size_le hmax'] at hb
      dsimp only [Bind.bind, Pure.pure] at hb
      exact hb
    · simp only [↓reduceIte]
      have hw := whileLoop_scanDigits text fuel 19 20 hmax (by omega) (by unfold i64MaxInt; omega) (by omega)
      have h19eq : (19 : I64) = Int64.ofInt ((19 : Nat) : Int) := rfl
      have h20eq : (20 : I64) = Int64.ofInt ((20 : Nat) : Int) := rfl
      rw [h19eq, h20eq, hw]
      dsimp only [Bind.bind, Pure.pure]
      let j := scanDigitsAux text 20 (text.size - 20)
      have hj_b := scanDigitsAux_bound text 20 (text.size - 20) (by omega)
      have hj_max : (j : Int) ≤ i64MaxInt := by omega
      have hj_to : (Int64.ofInt (j : Int)).toInt = (j : Int) := int64_toInt_ofInt_nat hj_max
      have hj_def : scanDigitsFrom text 20 = j := rfl
      rw [hj_def]
      have h20eq' : Int64.ofInt ((20 : Nat) : Int) = (20 : I64) := rfl
      rw [h20eq']
      by_cases hj20 : j = 20
      · have hj20_i : (Int64.ofInt (j : Int) == (20 : I64)) = true := by rw [hj20]; rfl
        have hj20_b : (j == 20) = true := by rw [hj20]; rfl
        simp only [j] at hj20_i hj20_b ⊢
        rw [hj20_i, hj20_b]; rfl
      · have hj20_i : (Int64.ofInt (j : Int) == (20 : I64)) = false := by
          rw [beq_eq_false_iff_ne]
          intro h
          have hto := congrArg Int64.toInt h
          rw [hj_to] at hto
          have h20' : (20 : I64).toInt = 20 := rfl
          omega
        have hj20_b : (j == 20) = false := beq_eq_false_iff_ne.mpr hj20
        simp only [j] at hj20_i hj20_b ⊢
        rw [hj20_i, hj20_b]
        simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte, Bind.bind, Pure.pure]
        have hb := hbuild j (by omega) (by omega)
        rw [sliceLen_of_size_le hmax'] at hb
        dsimp only [j, Bind.bind, Pure.pure] at hb
        exact hb
  · have hgt19_i : ¬(Int64.ofInt (text.size : Int) > (19 : I64)) := by
      change ¬((19 : I64) < Int64.ofInt (text.size : Int))
      rw [Int64.lt_iff_toInt_lt, hsz_to, h19_to]; omega
    rw [if_neg hgt19_i, dif_neg hgt19]
    simp only [Bool.false_eq_true, Bool.not_true, ↓reduceIte, Bind.bind, Pure.pure]
    have hb := hbuild 19 (Nat.le_refl 19) (by omega)
    rw [sliceLen_of_size_le hmax'] at hb
    dsimp only [Bind.bind, Pure.pure] at hb
    exact hb

theorem normalize_timestamp_spec (fuel : Nat) (text : OdinString)
    (hmax : (text.size : Int) < i64MaxInt) (hfuel : text.size + 1 ≤ fuel) :
    normalize_timestamp fuel text = .ok (normalizeTimestampSpec text) := by
  unfold normalize_timestamp normalizeTimestampSpec
  have hmax' : (text.size : Int) ≤ i64MaxInt := by omega
  rw [sliceLen_of_size_le hmax']
  dsimp only [Bind.bind, Pure.pure]
  have hsz_to : (Int64.ofInt (text.size : Int)).toInt = (text.size : Int) := int64_toInt_ofInt_nat hmax'
  have h19_to : (19 : I64).toInt = 19 := rfl
  by_cases h19 : text.size < 19
  · have hlt19 : Int64.ofInt (text.size : Int) < (19 : I64) := by
      rw [Int64.lt_iff_toInt_lt, hsz_to, h19_to]; omega
    rw [if_pos hlt19, dif_pos h19]
  · have hge19 : ¬(Int64.ofInt (text.size : Int) < (19 : I64)) := by
      rw [Int64.lt_iff_toInt_lt, hsz_to, h19_to]; omega
    rw [if_neg hge19, dif_neg h19]
    have hsubD : sliceSub text (0 : I64) (10 : I64) = .ok (text.extract 0 10) :=
      sliceSub_of_le (by decide) (by decide) (by change 10 ≤ text.size; omega)
    rw [hsubD]
    dsimp only [Bind.bind, Pure.pure]
    have hDmax : ((text.extract 0 10).size : Int) ≤ i64MaxInt := by
      rw [extract_size_of_le text 0 10 (by omega)]; unfold i64MaxInt; omega
    rw [is_date_eq_bool (text.extract 0 10) hDmax]
    dsimp only [Bind.bind, Pure.pure]
    cases hd : isDateBool (text.extract 0 10)
    · simp only [Bool.not_false, ↓reduceIte]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hget10 : sliceGet text (10 : I64) = .ok (text[10]'(by omega)) :=
        sliceGet_of_lt (by decide) (by omega)
      rw [hget10]
      dsimp only [Bind.bind, Pure.pure]
      have hsubT : sliceSub text (11 : I64) (19 : I64) = .ok (text.extract 11 19) :=
        sliceSub_of_le (by decide) (by decide) (by change 19 ≤ text.size; omega)
      have hTmax : ((text.extract 11 19).size : Int) ≤ i64MaxInt := by
        rw [extract_size_of_le text 11 19 (by omega)]; unfold i64MaxInt; omega
      cases h32 : (text[10]'(by omega) != (32 : U8))
      · simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte]
        rw [hsubT]; dsimp only [Bind.bind, Pure.pure]
        rw [is_time_eq_bool (text.extract 11 19) hTmax]; dsimp only [Bind.bind, Pure.pure]
        cases ht : isTimeBool (text.extract 11 19)
        · simp only [Bool.not_false, ↓reduceIte]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have ht_eq := normalize_timestamp_tail fuel text hmax hfuel h19
          unfold fracScanCond fracScanBody at ht_eq
          rw [sliceLen_of_size_le hmax', hsubD, hsubT] at ht_eq
          dsimp only [Bind.bind, Pure.pure] at ht_eq
          exact ht_eq
      · simp only [Bool.true_and, ↓reduceIte]
        cases h84 : (text[10]'(by omega) != (84 : U8))
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hsubT]; dsimp only [Bind.bind, Pure.pure]
          rw [is_time_eq_bool (text.extract 11 19) hTmax]; dsimp only [Bind.bind, Pure.pure]
          cases ht : isTimeBool (text.extract 11 19)
          · simp only [Bool.not_false, ↓reduceIte]
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have ht_eq := normalize_timestamp_tail fuel text hmax hfuel h19
            unfold fracScanCond fracScanBody at ht_eq
            rw [sliceLen_of_size_le hmax', hsubD, hsubT] at ht_eq
            dsimp only [Bind.bind, Pure.pure] at ht_eq
            exact ht_eq
        · simp only [↓reduceIte]

private theorem normalizeTimestampSpec_preserves (text : OdinString)
    (hnot : ¬ isRecognizedTimestamp text) :
    normalizeTimestampSpec text = text := by
  unfold isRecognizedTimestamp isRecognizedTimestampBool at hnot
  unfold normalizeTimestampSpec
  by_cases h19 : text.size < 19
  · rw [dif_pos h19]
  · rw [dif_neg h19] at hnot ⊢
    cases hd : isDateBool (text.extract 0 10)
    · simp
    · simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
      cases hsep : (text[10]'(by omega) != (32 : U8) && text[10]'(by omega) != (84 : U8))
      · simp only [hsep, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
        cases ht : isTimeBool (text.extract 11 19)
        · simp
        · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
          cases hp1 : (parseFracEnd text).1
          · simp
          · simp only [hp1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hnot ⊢
            cases htail : (decide ((parseFracEnd text).2 < text.size) &&
                !isZeroOffsetBool (text.extract (parseFracEnd text).2 text.size))
            · simp [htail] at hnot
            · simp
      · simp

theorem normalize_timestamp_preserves_non_matching (fuel : Nat) (text : OdinString)
    (hmax : (text.size : Int) < i64MaxInt) (hfuel : text.size + 1 ≤ fuel)
    (hnot : ¬ isRecognizedTimestamp text) :
    normalize_timestamp fuel text = .ok text := by
  rw [normalize_timestamp_spec fuel text hmax hfuel, normalizeTimestampSpec_preserves text hnot]

/-! ## Canonical shape & idempotence -/

private theorem scanDigitsAux_all_digits (s : OdinString) (j rem : Nat) (h : j + rem ≤ s.size) :
    ∀ k (hk : k < s.size), j ≤ k → k < scanDigitsAux s j rem → isAsciiDigit (s[k]'hk) = true := by
  induction rem generalizing j with
  | zero => intro k _ h1 h2; unfold scanDigitsAux at h2; omega
  | succ r ih =>
    intro k hk h1 h2
    unfold scanDigitsAux at h2
    have hlt : j < s.size := by omega
    rw [dif_pos hlt] at h2
    cases hd : isAsciiDigit (s[j]'hlt)
    · rw [hd, if_neg (by decide)] at h2; omega
    · rw [hd, if_pos rfl] at h2
      by_cases heq : k = j
      · subst heq; exact hd
      · exact ih (j + 1) (by omega) k hk (by omega) h2

private theorem stripTrailingZeros_idemp_of_last_ne (s : OdinString)
    (hlast : ∀ hpos : 0 < s.size, s[s.size - 1]'(by omega) ≠ (48 : U8)) :
    stripTrailingZeros s = s := by
  unfold stripTrailingZeros
  cases hsz : s.size with
  | zero =>
    apply array_ext_get
    · simp [stripTrailingZerosAux, hsz]
    · intro i ha _; simp [stripTrailingZerosAux] at ha
  | succ k =>
    unfold stripTrailingZerosAux
    have hk : k < s.size := by omega
    rw [dif_pos hk]
    have hne : s[k]'hk ≠ (48 : U8) := by
      have := hlast (by omega)
      simpa [hsz] using this
    have hbeq : (s[k]'hk == (48 : U8)) = false := beq_eq_false_iff_ne.mpr hne
    rw [hbeq, if_neg (by decide)]
    apply array_ext_get
    · rw [extract_size_of_le s 0 (k + 1) (by omega)]; omega
    · intro i ha hb
      simpa using extract_get_of_lt s 0 (k + 1) i ha

private theorem scanDigitsAux_exact_run (s : OdinString) (j k rem : Nat)
    (hrem : k < rem) (hjk : j + k < s.size)
    (hdigs : ∀ t (ht : t < k), isAsciiDigit (s[j + t]'(by omega)) = true)
    (hstop : isAsciiDigit (s[j + k]'hjk) = false) :
    scanDigitsAux s j rem = j + k := by
  induction k generalizing j rem with
  | zero =>
    cases rem with
    | zero => omega
    | succ r =>
      unfold scanDigitsAux
      have hlt : j < s.size := by omega
      rw [dif_pos hlt]
      have hst : isAsciiDigit (s[j]'hlt) = false := by simpa using hstop
      rw [hst, if_neg (by decide)]; simp
  | succ m ih =>
    cases rem with
    | zero => omega
    | succ r =>
      unfold scanDigitsAux
      have hlt : j < s.size := by omega
      have hd0 : isAsciiDigit (s[j]'hlt) = true := hdigs 0 (by omega)
      rw [dif_pos hlt, hd0, if_pos rfl]
      have hrec := ih (j + 1) r (by omega) (by omega)
        (fun t ht => by
          have := hdigs (t + 1) (by omega)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hstop)
      omega

private theorem parseFracEnd_le_size (text : OdinString) (h19 : 19 ≤ text.size) :
    (parseFracEnd text).2 ≤ text.size := by
  unfold parseFracEnd
  by_cases hgt : 19 < text.size
  · rw [dif_pos hgt]
    cases (text[19]'hgt == (46 : U8))
    · simp; omega
    · simp only [↓reduceIte]
      cases (scanDigitsFrom text 20 == 20)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hb := scanDigitsAux_bound text 20 (text.size - 20) (by omega)
        change scanDigitsAux text 20 (text.size - 20) ≤ text.size
        omega
      · simp; omega
  · rw [dif_neg hgt]; omega

private theorem parseFracEnd_gt19_eq (text : OdinString) (hgt : (parseFracEnd text).2 > 19) :
    19 < text.size ∧ (parseFracEnd text).2 = scanDigitsFrom text 20 ∧ (parseFracEnd text).2 ≤ text.size := by
  unfold parseFracEnd at hgt ⊢
  by_cases h19 : 19 < text.size
  · rw [dif_pos h19] at hgt ⊢
    cases hdot : (text[19]'h19 == (46 : U8))
    · rw [hdot] at hgt; simp at hgt
    · rw [hdot] at hgt
      simp only [↓reduceIte] at hgt ⊢
      cases hj20 : (scanDigitsFrom text 20 == 20)
      · simp only [hj20, Bool.false_eq_true, ↓reduceIte] at hgt ⊢
        have hb := scanDigitsAux_bound text 20 (text.size - 20) (by omega)
        exact ⟨h19, trivial, by change scanDigitsAux text 20 (text.size - 20) ≤ text.size; omega⟩
      · rw [hj20] at hgt; simp at hgt
  · rw [dif_neg h19] at hgt; simp at hgt

theorem normalize_timestamp_canonical_shape (fuel : Nat) (text out : OdinString)
    (hmax : (text.size : Int) < i64MaxInt) (hfuel : text.size + 1 ≤ fuel)
    (hrec : isRecognizedTimestamp text)
    (hout : normalize_timestamp fuel text = .ok out) :
    20 ≤ out.size ∧
      (∀ h10 : 10 < out.size, out[10]'h10 = (84 : U8)) ∧
      (∀ hlast : out.size - 1 < out.size, out[out.size - 1]'hlast = (90 : U8)) ∧
      isDateSpec (out.extract 0 10) ∧
      isTimeSpec (out.extract 11 19) := by
  rw [normalize_timestamp_spec fuel text hmax hfuel] at hout
  have hEq := Result.ok.inj hout
  subst hEq
  unfold isRecognizedTimestamp isRecognizedTimestampBool at hrec
  unfold normalizeTimestampSpec
  by_cases h19 : text.size < 19
  · rw [dif_pos h19] at hrec; cases hrec
  · rw [dif_neg h19] at hrec ⊢
    cases hd : isDateBool (text.extract 0 10)
    · rw [hd] at hrec; simp at hrec
    · simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
      by_cases hsep : (text[10]'(by omega) != (32 : U8) && text[10]'(by omega) != (84 : U8)) = true
      · simp only [hsep, ↓reduceIte] at hrec; cases hrec
      · have hsepF := Bool.eq_false_iff.mpr hsep
        simp only [hsepF, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
        by_cases ht : isTimeBool (text.extract 11 19) = true
        · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
          by_cases hp1 : (parseFracEnd text).1 = true
          · simp only [hp1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
            by_cases htail : (decide ((parseFracEnd text).2 < text.size) &&
                !isZeroOffsetBool (text.extract (parseFracEnd text).2 text.size)) = true
            · simp only [htail, ↓reduceIte] at hrec; cases hrec
            · have htailF := Bool.eq_false_iff.mpr htail
              simp only [htailF, Bool.false_eq_true, ↓reduceIte]
              let base := ((#[] : OdinString) ++ text.extract 0 10).push (84 : U8) ++ text.extract 11 19
              have hbase_sz : base.size = 19 := by
                simp [base, extract_size_of_le text 0 10 (by omega), extract_size_of_le text 11 19 (by omega)]
              have hbase_d : base.extract 0 10 = text.extract 0 10 := by
                apply array_ext_get
                · rw [extract_size_of_le base 0 10 (by omega), extract_size_of_le text 0 10 (by omega)]
                · intro i ha hb
                  rw [extract_get_of_lt]
                  have hi10 : i < 10 := by rw [extract_size_of_le base 0 10 (by omega)] at ha; omega
                  simp [base, Array.getElem_append, Array.getElem_push, extract_size_of_le text 0 10 (by omega), hi10]
                  omega
              have hbase_10 : base[10]'(by omega) = (84 : U8) := by
                simp [base, Array.getElem_push, extract_size_of_le text 0 10 (by omega)]
              have hbase_t : base.extract 11 19 = text.extract 11 19 := by
                apply array_ext_get
                · rw [extract_size_of_le base 11 19 (by omega), extract_size_of_le text 11 19 (by omega)]
                · intro i ha hb
                  rw [extract_get_of_lt]
                  have hi8 : i < 8 := by rw [extract_size_of_le base 11 19 (by omega)] at ha; omega
                  simp [base, extract_size_of_le text 0 10 (by omega)]
              let withFrac := if (parseFracEnd text).2 > 19 then
                  let frac := stripTrailingZeros (text.extract 20 (parseFracEnd text).2)
                  if frac.size > 0 then (base.push (46 : U8)) ++ frac else base
                else base
              have hwf_ge : 19 ≤ withFrac.size := by
                dsimp only [withFrac]
                by_cases hpg : (parseFracEnd text).2 > 19
                · rw [if_pos hpg]
                  by_cases hfg : (stripTrailingZeros (text.extract 20 (parseFracEnd text).2)).size > 0
                  · rw [if_pos hfg]; simp [hbase_sz]; omega
                  · rw [if_neg hfg]; omega
                · rw [if_neg hpg]; omega
              have hwf_prefix : ∀ i (hi : i < 19), withFrac[i]'(by omega) = base[i]'(by omega) := by
                intro i hi
                dsimp only [withFrac]
                by_cases hpg : (parseFracEnd text).2 > 19
                · simp only [hpg, ↓reduceIte]
                  by_cases hfg : (stripTrailingZeros (text.extract 20 (parseFracEnd text).2)).size > 0
                  · simp only [hfg, ↓reduceIte]; simp [Array.getElem_append, Array.getElem_push, hbase_sz, hi]; omega
                  · simp only [hfg, ↓reduceIte]
                · simp only [hpg, ↓reduceIte]
              have h20 : 20 ≤ (withFrac.push (90 : U8)).size := by simp; omega
              change 20 ≤ (withFrac.push (90 : U8)).size ∧
                (∀ h10 : 10 < (withFrac.push (90 : U8)).size, (withFrac.push (90 : U8))[10]'h10 = (84 : U8)) ∧
                (∀ hlast : (withFrac.push (90 : U8)).size - 1 < (withFrac.push (90 : U8)).size,
                  (withFrac.push (90 : U8))[(withFrac.push (90 : U8)).size - 1]'hlast = (90 : U8)) ∧
                isDateSpec ((withFrac.push (90 : U8)).extract 0 10) ∧
                isTimeSpec ((withFrac.push (90 : U8)).extract 11 19)
              refine ⟨h20, ?_, ?_, ?_, ?_⟩
              · intro _; rw [Array.getElem_push_lt (by omega), hwf_prefix 10 (by omega), hbase_10]
              · intro _; simp [Array.getElem_push]
              · have heq : (withFrac.push (90 : U8)).extract 0 10 = text.extract 0 10 := by
                  rw [← hbase_d]
                  apply array_ext_get
                  · rw [extract_size_of_le _ 0 10 (by omega), extract_size_of_le _ 0 10 (by omega)]
                  · intro i ha hb
                    have hi10 : i < 10 := by rw [extract_size_of_le _ 0 10 (by omega)] at ha; omega
                    rw [extract_get_of_lt, extract_get_of_lt, Array.getElem_push_lt (by omega), hwf_prefix (0 + i) (by omega)]
                rw [heq]; exact (isDateBool_iff_spec _).mp hd
              · have heq : (withFrac.push (90 : U8)).extract 11 19 = text.extract 11 19 := by
                  rw [← hbase_t]
                  apply array_ext_get
                  · rw [extract_size_of_le _ 11 19 (by omega), extract_size_of_le _ 11 19 (by omega)]
                  · intro i ha hb
                    have hi8 : i < 8 := by rw [extract_size_of_le _ 11 19 (by omega)] at ha; omega
                    rw [extract_get_of_lt, extract_get_of_lt, Array.getElem_push_lt (by omega), hwf_prefix (11 + i) (by omega)]
                rw [heq]; exact (isTimeBool_iff_spec _).mp ht
          · simp only [Bool.eq_false_iff.mpr hp1, Bool.not_false, ↓reduceIte] at hrec; cases hrec
        · simp only [Bool.eq_false_iff.mpr ht, Bool.not_false, ↓reduceIte] at hrec; cases hrec

theorem normalizeTimestampSpec_idempotent (text : OdinString) :
    normalizeTimestampSpec (normalizeTimestampSpec text) = normalizeTimestampSpec text := by
  by_cases hrec : isRecognizedTimestamp text
  · unfold isRecognizedTimestamp isRecognizedTimestampBool at hrec
    unfold normalizeTimestampSpec
    by_cases h19 : text.size < 19
    · rw [dif_pos h19] at hrec; cases hrec
    · rw [dif_neg h19] at hrec ⊢
      cases hd : isDateBool (text.extract 0 10)
      · rw [hd] at hrec; simp at hrec
      · simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
        by_cases hsep : (text[10]'(by omega) != (32 : U8) && text[10]'(by omega) != (84 : U8)) = true
        · simp only [hsep, ↓reduceIte] at hrec; cases hrec
        · have hsepF := Bool.eq_false_iff.mpr hsep
          simp only [hsepF, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
          by_cases ht : isTimeBool (text.extract 11 19) = true
          · simp only [ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
            by_cases hp1 : (parseFracEnd text).1 = true
            · simp only [hp1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrec ⊢
              by_cases htail : (decide ((parseFracEnd text).2 < text.size) &&
                  !isZeroOffsetBool (text.extract (parseFracEnd text).2 text.size)) = true
              · simp only [htail, ↓reduceIte] at hrec; cases hrec
              · have htailF := Bool.eq_false_iff.mpr htail
                simp only [htailF, Bool.false_eq_true, ↓reduceIte]
                let base := ((#[] : OdinString) ++ text.extract 0 10).push (84 : U8) ++ text.extract 11 19
                have hbase_sz : base.size = 19 := by
                  simp [base, extract_size_of_le text 0 10 (by omega), extract_size_of_le text 11 19 (by omega)]
                have hbase_d : base.extract 0 10 = text.extract 0 10 := by
                  apply array_ext_get
                  · rw [extract_size_of_le base 0 10 (by omega), extract_size_of_le text 0 10 (by omega)]
                  · intro i ha hb
                    rw [extract_get_of_lt]
                    have hi10 : i < 10 := by rw [extract_size_of_le base 0 10 (by omega)] at ha; omega
                    simp [base, Array.getElem_append, Array.getElem_push, extract_size_of_le text 0 10 (by omega), hi10]
                    omega
                have hbase_10 : base[10]'(by omega) = (84 : U8) := by
                  simp [base, Array.getElem_push, extract_size_of_le text 0 10 (by omega)]
                have hbase_t : base.extract 11 19 = text.extract 11 19 := by
                  apply array_ext_get
                  · rw [extract_size_of_le base 11 19 (by omega), extract_size_of_le text 11 19 (by omega)]
                  · intro i ha hb
                    rw [extract_get_of_lt]
                    have hi8 : i < 8 := by rw [extract_size_of_le base 11 19 (by omega)] at ha; omega
                    simp [base, extract_size_of_le text 0 10 (by omega)]
                have hno_frac : normalizeTimestampSpec (base.push (90 : U8)) = base.push (90 : U8) := by
                  unfold normalizeTimestampSpec
                  have hsz20 : (base.push (90 : U8)).size = 20 := by simp [hbase_sz]
                  have hnot19 : ¬((base.push (90 : U8)).size < 19) := by omega
                  rw [dif_neg hnot19]
                  have hd' : (base.push (90 : U8)).extract 0 10 = text.extract 0 10 := by
                    rw [← hbase_d]
                    apply array_ext_get
                    · rw [extract_size_of_le _ 0 10 (by omega), extract_size_of_le _ 0 10 (by omega)]
                    · intro i ha hb
                      have hi10 : i < 10 := by rw [extract_size_of_le _ 0 10 (by omega)] at ha; omega
                      rw [extract_get_of_lt, extract_get_of_lt, Array.getElem_push_lt (by omega)]
                  have h10' : (base.push (90 : U8))[10]'(by omega) = (84 : U8) := by
                    rw [Array.getElem_push_lt (by omega), hbase_10]
                  have ht' : (base.push (90 : U8)).extract 11 19 = text.extract 11 19 := by
                    rw [← hbase_t]
                    apply array_ext_get
                    · rw [extract_size_of_le _ 11 19 (by omega), extract_size_of_le _ 11 19 (by omega)]
                    · intro i ha hb
                      have hi8 : i < 8 := by rw [extract_size_of_le _ 11 19 (by omega)] at ha; omega
                      rw [extract_get_of_lt, extract_get_of_lt, Array.getElem_push_lt (by omega)]
                  have h19' : (base.push (90 : U8))[19]'(by omega) = (90 : U8) := by
                    simp [Array.getElem_push, hbase_sz]
                  have hpf : parseFracEnd (base.push (90 : U8)) = (true, 19) := by
                    unfold parseFracEnd
                    rw [dif_pos (by omega), h19']
                    rfl
                  have htailZ : (base.push (90 : U8)).extract 19 (base.push (90 : U8)).size = #[(90 : U8)] :=
                    arr_eq_singleton _ _
                      (by rw [extract_size_of_le _ 19 _ (Nat.le_refl _)]; omega)
                      (by rw [extract_get_of_lt]; simpa using h19')
                  have hzoZ : isZeroOffsetBool (#[(90 : U8)] : OdinString) = true := by decide
                  simp only [hd', hd, h10', ht', ht, hpf, htailZ, hzoZ,
                    Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                    show ((84 : U8) != (32 : U8) && (84 : U8) != (84 : U8)) = false by decide,
                    show ¬(19 > 19) by omega]
                  rfl
                by_cases hpgt : (parseFracEnd text).2 > 19
                · simp only [hpgt, ↓reduceIte]
                  let frac := stripTrailingZeros (text.extract 20 (parseFracEnd text).2)
                  by_cases hfpos : (stripTrailingZeros (text.extract 20 (parseFracEnd text).2)).size > 0
                  · simp only [hfpos, ↓reduceIte]
                    have hp_eq := parseFracEnd_gt19_eq text hpgt
                    have hsubF_sz : (text.extract 20 (parseFracEnd text).2).size = (parseFracEnd text).2 - 20 :=
                      extract_size_of_le text 20 (parseFracEnd text).2 hp_eq.2.2
                    have hfr_sz_le : frac.size ≤ (text.extract 20 (parseFracEnd text).2).size :=
                      stripTrailingZerosAux_size_le _ _ (Nat.le_refl _)
                    have hfrac_dig : ∀ i (hi : i < frac.size), isAsciiDigit (frac[i]'hi) = true := by
                      intro i hi
                      have h1 := stripTrailingZerosAux_get (text.extract 20 (parseFracEnd text).2)
                        (text.extract 20 (parseFracEnd text).2).size (Nat.le_refl _) i hi
                      have hi_sub : i < (text.extract 20 (parseFracEnd text).2).size := by omega
                      dsimp only [frac, stripTrailingZeros]
                      rw [h1, extract_get_of_lt]
                      exact scanDigitsAux_all_digits text 20 (text.size - 20) (by omega) (20 + i)
                        (by omega) (by omega) (by have hsc := hp_eq.2.1; unfold scanDigitsFrom at hsc; omega)
                    have hfrac_strip : stripTrailingZeros frac = frac :=
                      stripTrailingZeros_idemp_of_last_ne frac
                        (stripTrailingZerosAux_last_ne _ _ (Nat.le_refl _))
                    let out := ((base.push (46 : U8)) ++ frac).push (90 : U8)
                    have hout_sz : out.size = 21 + frac.size := by
                      simp [out, hbase_sz]; omega
                    change normalizeTimestampSpec out = out
                    unfold normalizeTimestampSpec
                    have hnot19 : ¬(out.size < 19) := by omega
                    rw [dif_neg hnot19]
                    have hd' : out.extract 0 10 = text.extract 0 10 := by
                      rw [← hbase_d]
                      apply array_ext_get
                      · rw [extract_size_of_le _ 0 10 (by omega), extract_size_of_le _ 0 10 (by omega)]
                      · intro i ha hb
                        have hi10 : i < 10 := by rw [extract_size_of_le _ 0 10 (by omega)] at ha; omega
                        rw [extract_get_of_lt, extract_get_of_lt]
                        simp [out, Array.getElem_append, hbase_sz]
                        rw [dif_pos (by omega), Array.getElem_push_lt (by omega)]
                    have h10' : out[10]'(by omega) = (84 : U8) := by
                      simp [out, Array.getElem_push_lt, hbase_sz, hbase_10]
                    have ht' : out.extract 11 19 = text.extract 11 19 := by
                      rw [← hbase_t]
                      apply array_ext_get
                      · rw [extract_size_of_le _ 11 19 (by omega), extract_size_of_le _ 11 19 (by omega)]
                      · intro i ha hb
                        have hi8 : i < 8 := by rw [extract_size_of_le _ 11 19 (by omega)] at ha; omega
                        rw [extract_get_of_lt, extract_get_of_lt]
                        simp [out, Array.getElem_append, hbase_sz]
                        have h19lt : 11 + i < 19 := by omega
                        simp [Array.getElem_push_lt, hbase_sz, h19lt]; omega
                    have h19' : out[19]'(by omega) = (46 : U8) := by
                      simp [out, hbase_sz, Array.getElem_push]
                    have hfrac_at : ∀ t (ht : t < frac.size), out[20 + t]'(by omega) = frac[t]'ht := by
                      intro t ht
                      simp [out, hbase_sz]
                      exact Array.getElem_push_lt ht
                    have hZ_at : out[20 + frac.size]'(by omega) = (90 : U8) := by
                      have hidx : 20 + frac.size = ((base.push (46 : U8)) ++ frac).size := by
                        simp [hbase_sz]
                      simp [out, hidx, Array.getElem_push]
                    have hfpos' : frac.size > 0 := hfpos
                    have hscan : scanDigitsFrom out 20 = 20 + frac.size := by
                      unfold scanDigitsFrom
                      apply scanDigitsAux_exact_run out 20 frac.size (out.size - 20) (by omega) (by omega)
                      · intro t ht; rw [hfrac_at t ht]; exact hfrac_dig t ht
                      · rw [hZ_at]; rfl
                    have hpf : parseFracEnd out = (true, 20 + frac.size) := by
                      unfold parseFracEnd
                      rw [dif_pos (by omega), h19']
                      have hjne20 : (20 + frac.size == 20) = false := beq_eq_false_iff_ne.mpr (by omega)
                      simp [hscan, hjne20]
                    have htailZ : out.extract (20 + frac.size) out.size = #[(90 : U8)] :=
                      arr_eq_singleton _ _
                        (by rw [extract_size_of_le _ (20 + frac.size) _ (Nat.le_refl _)]; omega)
                        (by rw [extract_get_of_lt]; simpa using hZ_at)
                    have hfrac_ex : out.extract 20 (20 + frac.size) = frac := by
                      apply array_ext_get
                      · rw [extract_size_of_le _ 20 (20 + frac.size) (by omega)]; omega
                      · intro i ha hb
                        rw [extract_get_of_lt]
                        exact hfrac_at i hb
                    have hzoZ : isZeroOffsetBool (#[(90 : U8)] : OdinString) = true := by decide
                    simp only [hd', hd, h10', ht', ht, hpf, htailZ, hzoZ, hfrac_ex, hfrac_strip, hfpos',
                      Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                      show ((84 : U8) != (32 : U8) && (84 : U8) != (84 : U8)) = false by decide,
                      show 20 + frac.size > 19 by omega]
                    rfl
                  · simp only [hfpos, ↓reduceIte]; exact hno_frac
                · simp only [hpgt, ↓reduceIte]; exact hno_frac
            · simp only [Bool.eq_false_iff.mpr hp1, Bool.not_false, ↓reduceIte] at hrec; cases hrec
          · simp only [Bool.eq_false_iff.mpr ht, Bool.not_false, ↓reduceIte] at hrec; cases hrec
  · have hpres := normalizeTimestampSpec_preserves text hrec
    rw [hpres, hpres]

private theorem normalizeTimestampSpec_size_le (text : OdinString) :
    (normalizeTimestampSpec text).size ≤ text.size + 1 := by
  unfold normalizeTimestampSpec
  by_cases h19 : text.size < 19
  · rw [dif_pos h19]; omega
  · rw [dif_neg h19]
    cases isDateBool (text.extract 0 10)
    · simp
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases (text[10]'(by omega) != (32 : U8) && text[10]'(by omega) != (84 : U8))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases isTimeBool (text.extract 11 19)
        · simp
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases (parseFracEnd text).1
          · simp
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases (decide ((parseFracEnd text).2 < text.size) &&
                !isZeroOffsetBool (text.extract (parseFracEnd text).2 text.size))
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hbase_sz : (((#[] : OdinString) ++ text.extract 0 10).push (84 : U8) ++ text.extract 11 19).size = 19 := by
                simp [extract_size_of_le text 0 10 (by omega), extract_size_of_le text 11 19 (by omega)]
              have hp2_le := parseFracEnd_le_size text (by omega)
              by_cases hpgt : (parseFracEnd text).2 > 19
              · rw [if_pos hpgt]
                have hfr_le : (stripTrailingZeros (text.extract 20 (parseFracEnd text).2)).size ≤ (parseFracEnd text).2 - 20 := by
                  unfold stripTrailingZeros
                  have h := stripTrailingZerosAux_size_le (text.extract 20 (parseFracEnd text).2)
                    (text.extract 20 (parseFracEnd text).2).size (Nat.le_refl _)
                  have hsz := extract_size_of_le text 20 (parseFracEnd text).2 hp2_le
                  omega
                by_cases hfpos : (stripTrailingZeros (text.extract 20 (parseFracEnd text).2)).size > 0
                · rw [if_pos hfpos]; simp [hbase_sz]; omega
                · rw [if_neg hfpos]; simp [hbase_sz]; omega
              · rw [if_neg hpgt]; simp [hbase_sz]; omega
            · simp
      · simp

theorem normalize_timestamp_idempotent (fuel1 fuel2 : Nat) (text out1 : OdinString)
    (hmax : (text.size : Int) + 1 < i64MaxInt)
    (hfuel1 : text.size + 1 ≤ fuel1)
    (hout1 : normalize_timestamp fuel1 text = .ok out1)
    (hfuel2 : out1.size + 1 ≤ fuel2) :
    normalize_timestamp fuel2 out1 = .ok out1 := by
  have h1 := normalize_timestamp_spec fuel1 text (by omega) hfuel1
  rw [h1] at hout1
  have hEq := Result.ok.inj hout1
  subst hEq
  have hsz_le := normalizeTimestampSpec_size_le text
  rw [normalize_timestamp_spec fuel2 (normalizeTimestampSpec text) (by omega) hfuel2]
  rw [normalizeTimestampSpec_idempotent text]

/-! ## 5. Concrete golden test vectors (kernel-checked via `normalize_timestamp_spec`) -/

theorem normalize_timestamp_vectors :
    normalize_timestamp 40 vecSpaceNaive = .ok vecCanon ∧
    normalize_timestamp 40 vecFracOffset = .ok vecCanonFrac ∧
    normalize_timestamp 40 vecFracAllZero = .ok vecCanon ∧
    normalize_timestamp 40 vecLoneDot = .ok vecLoneDot ∧
    normalize_timestamp 40 vecNonzeroOffset = .ok vecNonzeroOffset ∧
    normalize_timestamp 40 vecInfinity = .ok vecInfinity ∧
    normalize_timestamp 40 vecSyntacticNonCalendar = .ok vecSyntacticNonCalendarOut := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [normalize_timestamp_spec 40 vecSpaceNaive (by decide) (by decide)]; rfl
  · rw [normalize_timestamp_spec 40 vecFracOffset (by decide) (by decide)]; rfl
  · rw [normalize_timestamp_spec 40 vecFracAllZero (by decide) (by decide)]; rfl
  · rw [normalize_timestamp_spec 40 vecLoneDot (by decide) (by decide)]; rfl
  · rw [normalize_timestamp_spec 40 vecNonzeroOffset (by decide) (by decide)]; rfl
  · rw [normalize_timestamp_spec 40 vecInfinity (by decide) (by decide)]; rfl
  · rw [normalize_timestamp_spec 40 vecSyntacticNonCalendar (by decide) (by decide)]; rfl

end TinyQueryVerified.Stage19TemporalProof
