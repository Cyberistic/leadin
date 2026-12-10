import BB5Verified.ChampionSpec
import BB5Verified.ChampionCaptured

open BB5Verified.ChampionCaptured
open BB5Verified.ChampionSpec

namespace BB5Verified.ChampionProof

def allZero (l : List Bool) : Prop := ∀ b ∈ l, b = false

theorem allZero_tail {l : List Bool} (h : allZero l) : allZero l.tail := by
  cases l with
  | nil => intro b hb; simp at hb
  | cons x xs => intro b hb; exact h b (List.mem_cons_of_mem x hb)

theorem allZero_replicate_false (n : Nat) : allZero (List.replicate n false) := by
  induction n with
  | zero => intro b hb; simp at hb
  | succ n ih =>
      rw [List.replicate_succ]
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact ih b hb

theorem headD_allZero {l : List Bool} (h : allZero l) :
    l.head?.getD false = false := by
  cases l with
  | nil => rfl
  | cons b bs =>
      have hb : b = false := h b List.mem_cons_self
      rw [hb]
      rfl

theorem listOnes_zero_of_allZero {l : List Bool} (h : allZero l) :
    listOnes l = 0 := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      have hb : b = false := h b List.mem_cons_self
      have hbs : allZero bs := fun x hx => h x (List.mem_cons_of_mem _ hx)
      subst hb
      exact ih hbs

theorem eq_replicate_false_of_allZero {l : List Bool} (h : allZero l) :
    l = List.replicate l.length false := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
      have hb : b = false := h b List.mem_cons_self
      have hbs : allZero bs := fun x hx => h x (List.mem_cons_of_mem _ hx)
      subst hb
      have e := ih hbs
      rw [e]
      simp only [List.length_cons, List.length_replicate, List.replicate_succ]

theorem listOnes_append (xs ys : List Bool) :
    listOnes (xs ++ ys) = listOnes xs + listOnes ys := by
  induction xs with
  | nil => simp [listOnes]
  | cons b bs ih =>
      cases b with
      | false => exact ih
      | true => simp [listOnes, ih]; omega

def pat001 : Nat -> List Bool
  | 0 => []
  | k + 1 => false :: false :: true :: pat001 k

theorem pat001_succ (k : Nat) :
    pat001 (k + 1) = [false, false, true] ++ pat001 k := rfl

theorem pat001_succ' (j : Nat) :
    pat001 j ++ [false, false, true] = pat001 (j + 1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      show false :: false :: true :: (pat001 j ++ [false, false, true])
        = false :: false :: true :: pat001 (j + 1)
      rw [ih]

theorem listOnes_pat001 (k : Nat) : listOnes (pat001 k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have e1 : listOnes [false, false, true] = 1 := rfl
      rw [pat001_succ, listOnes_append, e1, ih]
      omega

theorem Steps_cast {c c' : Config} {n m : Nat} (h : n = m) (s : Steps c n c') :
    Steps c m c' := by
  subst h; exact s

theorem Steps_trans {c c' c'' : Config} {n m : Nat} (h1 : Steps c n c')
    (h2 : Steps c' m c'') : Steps c (n + m) c'' := by
  induction h1 with
  | zero _ => exact Steps_cast (Nat.zero_add m).symm h2
  | succ hstep htail ih =>
      refine Steps_cast ?_ (Steps.succ hstep (ih h2)); omega

theorem step_to {c c' : Config} (h : step c = some c') : Steps c 1 c' :=
  Steps.succ h (Steps.zero c')

theorem step_none_of_halt {c : Config} (h : c.state = State.HALT) :
    step c = none := by
  cases c with
  | mk st l hd rt =>
      simp only [] at h
      subst h
      rfl

theorem Steps_det_halt {c : Config} {n m : Nat} {f g : Config}
    (h1 : Steps c n f) (h2 : Steps c m g)
    (hf : f.state = State.HALT) (hg : g.state = State.HALT) :
    n = m ∧ f = g := by
  induction h1 generalizing m g with
  | zero c =>
      cases h2 with
      | zero c => exact ⟨rfl, rfl⟩
      | succ hstep htail =>
          exfalso
          have hn := step_none_of_halt hf
          rw [hstep] at hn
          cases hn
  | succ hstep htail ih =>
      cases h2 with
      | zero c =>
          exfalso
          have hn := step_none_of_halt hg
          rw [hstep] at hn
          cases hn
      | succ hstep2 htail2 =>
          have hmid := Option.some.inj (hstep.symm.trans hstep2)
          subst hmid
          obtain ⟨h1', h2'⟩ := ih htail2 hf hg
          exact ⟨by omega, h2'⟩

theorem step_D0_allZero {L R : List Bool} (hL : allZero L) :
    step { state := State.D, left := L, head := false, right := R }
      = some { state := State.A, left := L.tail, head := false,
               right := true :: R } := by
  cases L with
  | nil => rfl
  | cons b bs =>
      have hb : b = false := hL b List.mem_cons_self
      subst hb
      rfl

theorem step_D1_allZero {L R : List Bool} (hL : allZero L) :
    step { state := State.D, left := L, head := true, right := R }
      = some { state := State.D, left := L.tail, head := false,
               right := true :: R } := by
  cases L with
  | nil => rfl
  | cons b bs =>
      have hb : b = false := hL b List.mem_cons_self
      subst hb
      rfl

theorem step_E1_allZero {L R : List Bool} (hL : allZero L) :
    step { state := State.E, left := L, head := true, right := R }
      = some { state := State.A, left := L.tail, head := false,
               right := false :: R } := by
  cases L with
  | nil => rfl
  | cons b bs =>
      have hb : b = false := hL b List.mem_cons_self
      subst hb
      rfl

theorem step_A1_allZero {L R : List Bool} (hL : allZero L) :
    step { state := State.A, left := L, head := true, right := R }
      = some { state := State.C, left := L.tail, head := false,
               right := true :: R } := by
  cases L with
  | nil => rfl
  | cons b bs =>
      have hb : b = false := hL b List.mem_cons_self
      subst hb
      rfl

theorem step_C1_allZero {L R : List Bool} (hL : allZero L) :
    step { state := State.C, left := L, head := true, right := R }
      = some { state := State.E, left := L.tail, head := false,
               right := false :: R } := by
  cases L with
  | nil => rfl
  | cons b bs =>
      have hb : b = false := hL b List.mem_cons_self
      subst hb
      rfl

theorem step_E0_cons {L R : List Bool} {r : Bool} :
    step { state := State.E, left := L, head := false, right := r :: R }
      = some { state := State.HALT, left := true :: L, head := r, right := R } :=
  rfl

theorem rep_append_cons (p : Nat) (L : List Bool) :
    List.replicate p true ++ (true :: L)
      = true :: (List.replicate p true ++ L) := by
  induction p with
  | zero => rfl
  | succ p ih => simp [List.replicate_succ, ih]

theorem rep_succ_append (p : Nat) (L : List Bool) :
    List.replicate (p + 1) true ++ (true :: L)
      = List.replicate (p + 2) true ++ L := by
  rw [rep_append_cons]
  rfl

theorem rep_add (a b : Nat) :
    List.replicate (a + b) true
      = List.replicate a true ++ List.replicate b true := by
  induction a with
  | zero => simp
  | succ a ih =>
      rw [show a + 1 + b = (a + b) + 1 from by omega, List.replicate_succ, ih,
        List.replicate_succ]
      rfl

theorem rep_append_singleton (n : Nat) (a : Bool) :
    List.replicate n a ++ [a] = List.replicate (n + 1) a := by
  induction n with
  | zero => rfl
  | succ n ih =>
      show a :: (List.replicate n a ++ [a]) = a :: List.replicate (n + 1) a
      rw [ih]

theorem b_sweep (p : Nat) (L R : List Bool) :
    Steps { state := State.B, left := L, head := true,
            right := List.replicate p true ++ R } (p + 1)
      { state := State.B, left := List.replicate (p + 1) true ++ L,
        head := R.head?.getD false, right := R.tail } := by
  induction p generalizing L with
  | zero =>
      refine Steps.succ ?_ (Steps.zero _)
      cases R with
      | nil => rfl
      | cons r rs => rfl
  | succ p ih =>
      have h1 : step { state := State.B, left := L, head := true,
                       right := List.replicate (p + 1) true ++ R }
          = some { state := State.B, left := true :: L, head := true,
                   right := List.replicate p true ++ R } := rfl
      have h2 := ih (L := true :: L)
      rw [rep_succ_append] at h2
      refine Steps_cast ?_ (Steps.succ h1 h2); omega

theorem d_sweep (p : Nat) (L R : List Bool) :
    Steps { state := State.D, left := List.replicate p true ++ L, head := true,
            right := R } (p + 1)
      { state := State.D, left := L.tail, head := L.head?.getD false,
        right := List.replicate (p + 1) true ++ R } := by
  induction p generalizing R with
  | zero =>
      refine Steps.succ ?_ (Steps.zero _)
      cases L with
      | nil => rfl
      | cons b bs => rfl
  | succ p ih =>
      have h1 : step { state := State.D,
                       left := List.replicate (p + 1) true ++ L, head := true, right := R }
          = some { state := State.D, left := List.replicate p true ++ L,
                   head := true, right := true :: R } := rfl
      have h2 := ih (R := true :: R)
      rw [rep_succ_append] at h2
      refine Steps_cast ?_ (Steps.succ h1 h2); omega

theorem peel3 (Ls R : List Bool) :
    Steps { state := State.A, left := true :: true :: true :: Ls, head := true,
            right := R } 3
      { state := State.A, left := Ls, head := true,
        right := [false, false, true] ++ R } := by
  have s1 : step { state := State.A, left := true :: true :: true :: Ls,
                   head := true, right := R }
      = some { state := State.C, left := true :: true :: Ls, head := true,
               right := true :: R } := rfl
  have s2 : step { state := State.C, left := true :: true :: Ls, head := true,
                   right := true :: R }
      = some { state := State.E, left := true :: Ls, head := true,
               right := false :: true :: R } := rfl
  have s3 : step { state := State.E, left := true :: Ls, head := true,
                   right := false :: true :: R }
      = some { state := State.A, left := Ls, head := true,
               right := false :: false :: true :: R } := rfl
  exact Steps_trans (step_to s1) (Steps_trans (step_to s2) (step_to s3))

theorem peel_iter (j : Nat) (Ls R : List Bool) :
    Steps { state := State.A,
            left := List.replicate (3 * j) true ++ (true :: Ls), head := true,
            right := R } (3 * j)
      { state := State.A, left := true :: Ls, head := true,
        right := pat001 j ++ R } := by
  induction j generalizing R with
  | zero => exact Steps.zero _
  | succ j ih =>
      have hrep : List.replicate (3 * (j + 1)) true ++ (true :: Ls)
          = true :: true :: true :: (List.replicate (3 * j) true ++ (true :: Ls)) := by
        have e3 : List.replicate 3 true = [true, true, true] := rfl
        rw [show 3 * (j + 1) = 3 * j + 3 from by omega, rep_add, List.append_assoc, e3]
        simp only [List.cons_append, List.nil_append, rep_append_cons]
      rw [hrep]
      have h3 := peel3 (List.replicate (3 * j) true ++ (true :: Ls)) R
      have hij := ih (R := [false, false, true] ++ R)
      have h := Steps_trans h3 hij
      rw [← List.append_assoc, pat001_succ'] at h
      refine Steps_cast ?_ h
      omega

theorem phase_one (n : Nat) (L0 : List Bool) :
    Steps { state := State.A, left := L0, head := false,
            right := List.replicate n true } (n + 4)
      { state := State.A, left := List.replicate (n + 2) true ++ L0, head := true,
        right := [true] } := by
  cases n with
  | zero =>
      have s1 : step { state := State.A, left := L0, head := false, right := [] }
          = some { state := State.B, left := true :: L0, head := false,
                   right := [] } := rfl
      have s2 : step { state := State.B, left := true :: L0, head := false,
                       right := [] }
          = some { state := State.C, left := true :: true :: L0, head := false,
                   right := [] } := rfl
      have s3 : step { state := State.C, left := true :: true :: L0, head := false,
                       right := [] }
          = some { state := State.D, left := true :: true :: true :: L0,
                   head := false, right := [] } := rfl
      have s4 : step { state := State.D, left := true :: true :: true :: L0,
                       head := false, right := [] }
          = some { state := State.A, left := true :: true :: L0, head := true,
                   right := [true] } := rfl
      refine Steps_cast ?_ (Steps_trans (step_to s1)
        (Steps_trans (step_to s2) (Steps_trans (step_to s3) (step_to s4))))
      omega
  | succ n =>
      have s1 : step { state := State.A, left := L0, head := false,
                       right := List.replicate (n + 1) true }
          = some { state := State.B, left := true :: L0, head := true,
                   right := List.replicate n true } := rfl
      have hb := b_sweep n (true :: L0) []
      rw [List.append_nil] at hb
      have s2 : step { state := State.B,
                       left := List.replicate (n + 1) true ++ (true :: L0), head := false,
                       right := [] }
          = some { state := State.C,
                   left := true :: (List.replicate (n + 1) true ++ (true :: L0)),
                   head := false, right := [] } := rfl
      have s3 : step { state := State.C,
                       left := true :: (List.replicate (n + 1) true ++ (true :: L0)),
                       head := false, right := [] }
          = some { state := State.D,
                   left := true :: true :: (List.replicate (n + 1) true ++ (true :: L0)),
                   head := false, right := [] } := rfl
      have s4 : step { state := State.D,
                       left := true :: true :: (List.replicate (n + 1) true ++ (true :: L0)),
                       head := false, right := [] }
          = some { state := State.A,
                   left := true :: (List.replicate (n + 1) true ++ (true :: L0)),
                   head := true, right := [true] } := rfl
      have h := Steps_trans (step_to s1)
        (Steps_trans hb (Steps_trans (step_to s2)
          (Steps_trans (step_to s3) (step_to s4))))
      have e : List.replicate (n + 1 + 2) true ++ L0
          = true :: (List.replicate (n + 1) true ++ (true :: L0)) := by
        rw [rep_append_cons]
        rfl
      rw [e]
      refine Steps_cast ?_ h
      omega

theorem sweep_return (m : Nat) (L S : List Bool) (hL : allZero L) :
    Steps { state := State.A, left := L, head := false,
            right := List.replicate m true ++ (false :: false :: true :: S) }
        (2 * m + 8)
      { state := State.A, left := L.tail.tail, head := false,
        right := List.replicate (m + 5) true ++ S } := by
  cases m with
  | zero =>
      have s1 : step { state := State.A, left := L, head := false,
                       right := false :: false :: true :: S }
          = some { state := State.B, left := true :: L, head := false,
                   right := false :: true :: S } := rfl
      have s2 : step { state := State.B, left := true :: L, head := false,
                       right := false :: true :: S }
          = some { state := State.C, left := true :: true :: L, head := false,
                   right := true :: S } := rfl
      have s3 : step { state := State.C, left := true :: true :: L, head := false,
                       right := true :: S }
          = some { state := State.D, left := true :: true :: true :: L,
                   head := true, right := S } := rfl
      have s4 : step { state := State.D, left := true :: true :: true :: L,
                       head := true, right := S }
          = some { state := State.D, left := true :: true :: L, head := true,
                   right := true :: S } := rfl
      have s5 : step { state := State.D, left := true :: true :: L, head := true,
                       right := true :: S }
          = some { state := State.D, left := true :: L, head := true,
                   right := true :: true :: S } := rfl
      have s6 : step { state := State.D, left := true :: L, head := true,
                       right := true :: true :: S }
          = some { state := State.D, left := L, head := true,
                   right := true :: true :: true :: S } := rfl
      have s7 := step_D1_allZero (L := L) (R := true :: true :: true :: S) hL
      have s8 := step_D0_allZero (L := L.tail)
        (R := true :: true :: true :: true :: S) (allZero_tail hL)
      refine Steps_cast ?_ (Steps_trans (step_to s1) (Steps_trans (step_to s2)
        (Steps_trans (step_to s3) (Steps_trans (step_to s4)
          (Steps_trans (step_to s5) (Steps_trans (step_to s6)
            (Steps_trans (step_to s7) (step_to s8))))))))
      omega
  | succ p =>
      have s1 : step { state := State.A, left := L, head := false,
                       right := List.replicate (p + 1) true ++ (false :: false :: true :: S) }
          = some { state := State.B, left := true :: L, head := true,
                   right := List.replicate p true ++ (false :: false :: true :: S) } := rfl
      have hb := b_sweep p (true :: L) (false :: false :: true :: S)
      have s2 : step { state := State.B,
                       left := List.replicate (p + 1) true ++ (true :: L), head := false,
                       right := false :: true :: S }
          = some { state := State.C,
                   left := true :: (List.replicate (p + 1) true ++ (true :: L)),
                   head := false, right := true :: S } := rfl
      have s3 : step { state := State.C,
                       left := true :: (List.replicate (p + 1) true ++ (true :: L)),
                       head := false, right := true :: S }
          = some { state := State.D,
                   left := true :: true :: (List.replicate (p + 1) true ++ (true :: L)),
                   head := true, right := S } := rfl
      have h := Steps_trans (step_to s1)
        (Steps_trans hb (Steps_trans (step_to s2) (step_to s3)))
      have e : true :: true :: (List.replicate (p + 1) true ++ (true :: L))
          = List.replicate (p + 4) true ++ L := by
        rw [rep_append_cons]
        rfl
      rw [e] at h
      have hd := d_sweep (p + 4) L S
      rw [headD_allZero hL] at hd
      have s4 := step_D0_allZero (L := L.tail) (R := List.replicate (p + 5) true ++ S)
        (allZero_tail hL)
      have h2 := Steps_trans h (Steps_trans hd (step_to s4))
      refine Steps_cast ?_ h2
      simp only [Nat.mul_add, Nat.mul_one]; omega

theorem sweeps_iter (j m : Nat) (L S : List Bool) (hL : allZero L) :
    ∃ L', allZero L' ∧
      Steps { state := State.A, left := L, head := false,
              right := List.replicate m true ++ pat001 j ++ S }
          (2 * m * j + 5 * j * j + 3 * j)
        { state := State.A, left := L', head := false,
          right := List.replicate (m + 5 * j) true ++ S } := by
  induction j generalizing m L with
  | zero =>
      refine ⟨L, hL, ?_⟩
      have e : List.replicate m true ++ pat001 0 ++ S
          = List.replicate m true ++ S := by simp [pat001]
      rw [e]
      exact Steps.zero _
  | succ j ih =>
      have e : List.replicate m true ++ pat001 (j + 1) ++ S
          = List.replicate m true ++ (false :: false :: true :: (pat001 j ++ S)) := by
        simp [pat001_succ, List.append_assoc]
      rw [e]
      have hs1 := sweep_return m L (pat001 j ++ S) hL
      have hL1 : allZero L.tail.tail := allZero_tail (allZero_tail hL)
      rw [← List.append_assoc (List.replicate (m + 5) true) (pat001 j) S] at hs1
      obtain ⟨L', hL', hs2⟩ := ih (m := m + 5) (L := L.tail.tail) hL1
      have er : m + 5 + 5 * j = m + 5 * (j + 1) := by omega
      rw [er] at hs2
      refine ⟨L', hL', Steps_cast ?_ (Steps_trans hs1 hs2)⟩
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_one]; omega

theorem macro0_gen (k : Nat) (L0 : List Bool) (hL0 : allZero L0) :
    ∃ L', allZero L' ∧
      Steps { state := State.A, left := L0, head := false,
              right := List.replicate (3 * k) true } (5 * k * k + 19 * k + 15)
        { state := State.A, left := L', head := false,
          right := List.replicate (5 * k + 6) true } := by
  have hp1 := phase_one (3 * k) L0
  have e1 : List.replicate (3 * k + 2) true ++ L0
      = List.replicate (3 * k) true ++ (true :: true :: L0) := by
    have e2 : List.replicate (3 * k + 2) true
        = List.replicate (3 * k) true ++ [true, true] := by
      rw [rep_add]
      rfl
    rw [e2, List.append_assoc]
    rfl
  rw [e1] at hp1
  have hpeel := peel_iter k (true :: L0) [true]
  have h1 := Steps_trans hp1 hpeel
  have s1 : step { state := State.A, left := true :: true :: L0, head := true,
                   right := pat001 k ++ [true] }
      = some { state := State.C, left := true :: L0, head := true,
               right := true :: (pat001 k ++ [true]) } := rfl
  have s2 : step { state := State.C, left := true :: L0, head := true,
                   right := true :: (pat001 k ++ [true]) }
      = some { state := State.E, left := L0, head := true,
               right := false :: true :: (pat001 k ++ [true]) } := rfl
  have s3 := step_E1_allZero (L := L0) (R := false :: true :: (pat001 k ++ [true])) hL0
  have h2 := Steps_trans h1
    (Steps_trans (step_to s1) (Steps_trans (step_to s2) (step_to s3)))
  have e2 : false :: false :: true :: (pat001 k ++ [true])
      = pat001 (k + 1) ++ [true] := by
    simp [pat001_succ]
  rw [e2] at h2
  obtain ⟨L', hL', hs⟩ := sweeps_iter (k + 1) 0 L0.tail [true] (allZero_tail hL0)
  have e3 : List.replicate (0 + 5 * (k + 1)) true ++ [true]
      = List.replicate (5 * k + 6) true := by
    rw [show 0 + 5 * (k + 1) = 5 * k + 5 from by omega,
      show 5 * k + 6 = (5 * k + 5) + 1 from by omega, rep_append_singleton]
  rw [e3] at hs
  refine ⟨L', hL', Steps_cast ?_ (Steps_trans h2 hs)⟩
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_one]; omega

theorem macro1_gen (k : Nat) (L0 : List Bool) (hL0 : allZero L0) :
    ∃ L', allZero L' ∧
      Steps { state := State.A, left := L0, head := false,
              right := List.replicate (3 * k + 1) true } (5 * k * k + 25 * k + 27)
        { state := State.A, left := L', head := false,
          right := List.replicate (5 * k + 9) true } := by
  have hp1 := phase_one (3 * k + 1) L0
  have e1 : List.replicate (3 * k + 1 + 2) true ++ L0
      = List.replicate (3 * k) true ++ (true :: true :: true :: L0) := by
    have e2 : List.replicate (3 * k + 3) true
        = List.replicate (3 * k) true ++ [true, true, true] := by
      rw [rep_add]
      rfl
    rw [show 3 * k + 1 + 2 = 3 * k + 3 from by omega, e2, List.append_assoc]
    rfl
  rw [e1] at hp1
  have hpeel := peel_iter k (true :: true :: L0) [true]
  have h1 := Steps_trans hp1 hpeel
  have s1 : step { state := State.A, left := true :: true :: true :: L0, head := true,
                   right := pat001 k ++ [true] }
      = some { state := State.C, left := true :: true :: L0, head := true,
               right := true :: (pat001 k ++ [true]) } := rfl
  have s2 : step { state := State.C, left := true :: true :: L0, head := true,
                   right := true :: (pat001 k ++ [true]) }
      = some { state := State.E, left := true :: L0, head := true,
               right := false :: true :: (pat001 k ++ [true]) } := rfl
  have s3 : step { state := State.E, left := true :: L0, head := true,
                   right := false :: true :: (pat001 k ++ [true]) }
      = some { state := State.A, left := L0, head := true,
               right := false :: false :: true :: (pat001 k ++ [true]) } := rfl
  have s4 := step_A1_allZero (L := L0)
    (R := false :: false :: true :: (pat001 k ++ [true])) hL0
  have s5 : step { state := State.C, left := L0.tail, head := false,
                   right := true :: false :: false :: true :: (pat001 k ++ [true]) }
      = some { state := State.D, left := true :: L0.tail, head := true,
               right := false :: false :: true :: (pat001 k ++ [true]) } := rfl
  have s6 : step { state := State.D, left := true :: L0.tail, head := true,
                   right := false :: false :: true :: (pat001 k ++ [true]) }
      = some { state := State.D, left := L0.tail, head := true,
               right := true :: false :: false :: true :: (pat001 k ++ [true]) } := rfl
  have s7 := step_D1_allZero (L := L0.tail)
    (R := true :: false :: false :: true :: (pat001 k ++ [true])) (allZero_tail hL0)
  have s8 := step_D0_allZero (L := L0.tail.tail)
    (R := true :: true :: false :: false :: true :: (pat001 k ++ [true]))
    (allZero_tail (allZero_tail hL0))
  have h2 := Steps_trans h1 (Steps_trans (step_to s1) (Steps_trans (step_to s2)
    (Steps_trans (step_to s3) (Steps_trans (step_to s4) (Steps_trans (step_to s5)
      (Steps_trans (step_to s6) (Steps_trans (step_to s7) (step_to s8))))))))
  have e2 : true :: true :: true :: false :: false :: true :: (pat001 k ++ [true])
      = List.replicate 3 true ++ pat001 (k + 1) ++ [true] := by
    simp [pat001_succ]
  rw [e2] at h2
  obtain ⟨L', hL', hs⟩ := sweeps_iter (k + 1) 3 L0.tail.tail.tail [true]
    (allZero_tail (allZero_tail (allZero_tail hL0)))
  have e3 : List.replicate (3 + 5 * (k + 1)) true ++ [true]
      = List.replicate (5 * k + 9) true := by
    rw [show 3 + 5 * (k + 1) = 5 * k + 8 from by omega,
      show 5 * k + 9 = (5 * k + 8) + 1 from by omega, rep_append_singleton]
  rw [e3] at hs
  refine ⟨L', hL', Steps_cast ?_ (Steps_trans h2 hs)⟩
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_one]; omega

theorem macro2_gen (k : Nat) (L0 : List Bool) (hL0 : allZero L0) :
    ∃ final, Steps { state := State.A, left := L0, head := false,
                     right := List.replicate (3 * k + 2) true } (6 * k + 12) final
        ∧ final.state = State.HALT ∧ tapeOnes final = k + 4 := by
  have hp1 := phase_one (3 * k + 2) L0
  have e1 : List.replicate (3 * k + 2 + 2) true ++ L0
      = List.replicate (3 * k) true ++ (true :: true :: true :: true :: L0) := by
    have e2 : List.replicate (3 * k + 4) true
        = List.replicate (3 * k) true ++ [true, true, true, true] := by
      rw [rep_add]
      rfl
    rw [show 3 * k + 2 + 2 = 3 * k + 4 from by omega, e2, List.append_assoc]
    rfl
  rw [e1] at hp1
  have hpeel := peel_iter k (true :: true :: true :: L0) [true]
  have h1 := Steps_trans hp1 hpeel
  have s1 : step { state := State.A,
                   left := true :: true :: true :: true :: L0, head := true,
                   right := pat001 k ++ [true] }
      = some { state := State.C, left := true :: true :: true :: L0, head := true,
               right := true :: (pat001 k ++ [true]) } := rfl
  have s2 : step { state := State.C, left := true :: true :: true :: L0, head := true,
                   right := true :: (pat001 k ++ [true]) }
      = some { state := State.E, left := true :: true :: L0, head := true,
               right := false :: true :: (pat001 k ++ [true]) } := rfl
  have s3 : step { state := State.E, left := true :: true :: L0, head := true,
                   right := false :: true :: (pat001 k ++ [true]) }
      = some { state := State.A, left := true :: L0, head := true,
               right := false :: false :: true :: (pat001 k ++ [true]) } := rfl
  have s4 : step { state := State.A, left := true :: L0, head := true,
                   right := false :: false :: true :: (pat001 k ++ [true]) }
      = some { state := State.C, left := L0, head := true,
               right := true :: false :: false :: true :: (pat001 k ++ [true]) } := rfl
  have s5 := step_C1_allZero (L := L0)
    (R := true :: false :: false :: true :: (pat001 k ++ [true])) hL0
  have send := Steps_trans h1 (Steps_trans (step_to s1) (Steps_trans (step_to s2)
    (Steps_trans (step_to s3) (Steps_trans (step_to s4) (step_to s5)))))
  have s6 := step_E0_cons (L := L0.tail)
    (R := true :: false :: false :: true :: (pat001 k ++ [true])) (r := false)
  have hfinal := Steps_trans send (step_to s6)
  refine ⟨_, Steps_cast ?_ hfinal, rfl, ?_⟩
  · omega
  · have h1z : listOnes L0.tail = 0 :=
      listOnes_zero_of_allZero (allZero_tail hL0)
    have h2o : listOnes (pat001 k ++ [true]) = k + 1 := by
      simp [listOnes_append, listOnes_pat001, listOnes]
    have e1 : listOnes (true :: L0.tail) = listOnes L0.tail + 1 := rfl
    have e2 : listOnes (true :: false :: false :: true :: (pat001 k ++ [true]))
        = listOnes (pat001 k ++ [true]) + 1 + 1 := rfl
    have e3 : (if (false : Bool) then (1 : Nat) else 0) = 0 := rfl
    show listOnes (true :: L0.tail) + (if false then 1 else 0)
        + listOnes (true :: false :: false :: true :: (pat001 k ++ [true])) = k + 4
    rw [e1, e2, e3, h1z, h2o]
    omega

theorem bb5_trans_no_ub :
    ∀ (st : State) (sym : Bool), ∃ tr, bb5_trans st sym = .ok tr := by
  intro st sym
  cases st <;> cases sym <;> exact ⟨_, rfl⟩

theorem halts_in_deterministic :
    ∀ (c : Config) (k1 k2 : Nat) (f1 f2 : Config),
      HaltsIn c k1 f1 -> HaltsIn c k2 f2 -> k1 = k2 ∧ f1 = f2 := by
  intro c k1 k2 f1 f2 h1 h2
  exact Steps_det_halt h1.1 h2.1 h1.2 h2.2

theorem macro_step_mod0 :
    ∀ (z k : Nat), ∃ z',
      Steps { state := State.A, left := List.replicate z false, head := false,
              right := List.replicate (3 * k) true } (5 * k * k + 19 * k + 15)
        { state := State.A, left := List.replicate z' false, head := false,
          right := List.replicate (5 * k + 6) true } := by
  intro z k
  obtain ⟨L', hL', hs⟩ := macro0_gen k (List.replicate z false) (allZero_replicate_false z)
  refine ⟨L'.length, ?_⟩
  rwa [eq_replicate_false_of_allZero hL'] at hs

theorem macro_step_mod1 :
    ∀ (z k : Nat), ∃ z',
      Steps { state := State.A, left := List.replicate z false, head := false,
              right := List.replicate (3 * k + 1) true } (5 * k * k + 25 * k + 27)
        { state := State.A, left := List.replicate z' false, head := false,
          right := List.replicate (5 * k + 9) true } := by
  intro z k
  obtain ⟨L', hL', hs⟩ := macro1_gen k (List.replicate z false) (allZero_replicate_false z)
  refine ⟨L'.length, ?_⟩
  rwa [eq_replicate_false_of_allZero hL'] at hs

theorem macro_step_mod2_halt :
    ∀ (z k : Nat), ∃ final,
      HaltsIn { state := State.A, left := List.replicate z false, head := false,
                right := List.replicate (3 * k + 2) true } (6 * k + 12) final
        ∧ tapeOnes final = k + 4 := by
  intro z k
  obtain ⟨final, hs, hhalt, hones⟩ :=
    macro2_gen k (List.replicate z false) (allZero_replicate_false z)
  exact ⟨final, ⟨hs, hhalt⟩, hones⟩

theorem bb5_champion_halts_47176870 :
    ∃ final, HaltsIn blankConfig 47176870 final ∧ tapeOnes final = 4098 := by
  obtain ⟨z1, h1⟩ := macro_step_mod0 0 0
  obtain ⟨z2, h2⟩ := macro_step_mod0 z1 2
  obtain ⟨z3, h3⟩ := macro_step_mod1 z2 5
  obtain ⟨z4, h4⟩ := macro_step_mod1 z3 11
  obtain ⟨z5, h5⟩ := macro_step_mod1 z4 21
  obtain ⟨z6, h6⟩ := macro_step_mod0 z5 38
  obtain ⟨z7, h7⟩ := macro_step_mod1 z6 65
  obtain ⟨z8, h8⟩ := macro_step_mod1 z7 111
  obtain ⟨z9, h9⟩ := macro_step_mod0 z8 188
  obtain ⟨z10, h10⟩ := macro_step_mod1 z9 315
  obtain ⟨z11, h11⟩ := macro_step_mod0 z10 528
  obtain ⟨z12, h12⟩ := macro_step_mod0 z11 882
  obtain ⟨z13, h13⟩ := macro_step_mod0 z12 1472
  obtain ⟨z14, h14⟩ := macro_step_mod1 z13 2455
  obtain ⟨final, ⟨hsteps14, hhalt⟩, hones⟩ := macro_step_mod2_halt z14 4094
  have hsteps := Steps_trans h1 (Steps_trans h2 (Steps_trans h3 (Steps_trans h4
    (Steps_trans h5 (Steps_trans h6 (Steps_trans h7 (Steps_trans h8
      (Steps_trans h9 (Steps_trans h10 (Steps_trans h11 (Steps_trans h12
        (Steps_trans h13 (Steps_trans h14 hsteps14)))))))))))))
  refine ⟨final, ⟨Steps_cast ?_ hsteps, hhalt⟩, ?_⟩
  · decide
  · omega

end BB5Verified.ChampionProof
