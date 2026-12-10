import TinyQueryVerified.Stage4.LikePrefixCaptured
import TinyQueryVerified.Stage4.LikePrefixSpec
import LeadinTheory

namespace TinyQueryVerified.Stage4.LikePrefixProof

open LeadinTrusted
open TinyQueryVerified.Stage4.LikePrefixCaptured
open TinyQueryVerified.Stage4.LikePrefixSpec

private theorem int64_toInt_ofInt_nat {n : Nat} (h : (n : Int) ≤ i64MaxInt) :
    (Int64.ofInt (n : Int)).toInt = (n : Int) := by
  unfold i64MaxInt at h
  exact Int64.toInt_ofInt_of_le (by omega) (by omega)

private theorem int64_add_one_toInt {x : I64}
    (hlo : -2 ^ 63 ≤ x.toInt + 1) (hhi : x.toInt + 1 < 2 ^ 63) :
    (x + 1).toInt = x.toInt + 1 := by
  have h1 : (1 : I64).toInt = 1 := rfl
  have hadd : x + 1 = Int64.ofInt (x.toInt + 1) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_add, h1]
    have hmod : (Int64.ofInt (x.toInt + 1)).toInt = x.toInt + 1 :=
      Int64.toInt_ofInt_of_le hlo hhi
    simpa [Int64.toInt_ofInt] using hmod.symm
  rw [hadd]
  exact Int64.toInt_ofInt_of_le hlo hhi

private theorem int64_add_one_toInt' {x : I64} (hlo : -1 ≤ x.toInt)
    (hhi : x.toInt < i64MaxInt) :
    (x + 1).toInt = x.toInt + 1 := by
  apply int64_add_one_toInt <;> unfold i64MaxInt at hhi <;> omega

private theorem int64_sub_one_toInt {x : I64}
    (hlo : -2 ^ 63 ≤ x.toInt - 1) (hhi : x.toInt - 1 < 2 ^ 63) :
    (x - 1).toInt = x.toInt - 1 := by
  have h1 : (1 : I64).toInt = 1 := rfl
  have hsub : x - 1 = Int64.ofInt (x.toInt - 1) := by
    apply Int64.toInt_inj.mp
    rw [Int64.toInt_sub, h1]
    have hmod : (Int64.ofInt (x.toInt - 1)).toInt = x.toInt - 1 :=
      Int64.toInt_ofInt_of_le hlo hhi
    simpa [Int64.toInt_ofInt] using hmod.symm
  rw [hsub]
  exact Int64.toInt_ofInt_of_le hlo hhi

private theorem int64_sub_one_toInt' {x : I64} (hlo : -1 ≤ x.toInt)
    (hhi : x.toInt ≤ i64MaxInt) :
    (x - 1).toInt = x.toInt - 1 := by
  apply int64_sub_one_toInt <;> unfold i64MaxInt at hhi <;> omega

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

private theorem sliceSet_of_lt {α : Type} {s : Array α} {i : I64} {v : α}
    (hlo : 0 ≤ i.toInt) (hlt : i.toInt.toNat < s.size) :
    sliceSet s i v = .ok (s.set i.toInt.toNat v hlt) := by
  unfold sliceSet
  have hnn : ¬(i.toInt < 0) := by omega
  simp only [hnn, ↓reduceIte, hlt, ↓reduceDIte]

private theorem sliceSet_size_of_ok {α : Type} {s t : Array α} {i : I64} {v : α}
    (h : sliceSet s i v = .ok t) : t.size = s.size := by
  unfold sliceSet at h
  by_cases h1 : i.toInt < 0
  · rw [if_pos h1] at h; cases h
  · by_cases h2 : i.toInt.toNat < s.size
    · rw [if_neg h1, dif_pos h2] at h
      have ht := Result.ok.inj h
      rw [← ht]
      exact Array.size_set h2
    · rw [if_neg h1, dif_neg h2] at h; cases h

private theorem sliceCopyLoop_size {α : Type} {dst src : Array α}
    (off srcOff rem : Nat) :
    (sliceCopyLoop dst src off srcOff rem).size = dst.size := by
  induction rem generalizing dst off srcOff with
  | zero => rfl
  | succ k ih =>
    unfold sliceCopyLoop
    split
    · split
      · rw [ih]
        exact Array.size_set _
      · rfl
    · rfl

private theorem sliceCopyInto_of_le {α : Type} {dst src : Array α} {lo hi : I64}
    (hlo : 0 ≤ lo.toInt) (hle : lo.toInt ≤ hi.toInt)
    (hhi : hi.toInt.toNat ≤ dst.size) :
    sliceCopyInto dst lo hi src =
      .ok (sliceCopyLoop dst src lo.toInt.toNat 0
        (min (hi.toInt.toNat - lo.toInt.toNat) src.size)) := by
  unfold sliceCopyInto
  have h1 : ¬(lo.toInt < 0) := by omega
  have h2 : ¬(lo.toInt > hi.toInt) := by omega
  have h3 : ¬(hi.toInt.toNat > dst.size) := by omega
  simp only [h1, h2, h3, ↓reduceIte]

private theorem sliceCopyInto_size_of_ok {α : Type} {dst src t : Array α}
    {lo hi : I64}
    (h : sliceCopyInto dst lo hi src = .ok t) : t.size = dst.size := by
  unfold sliceCopyInto at h
  by_cases h1 : lo.toInt < 0
  · rw [if_pos h1] at h; cases h
  · by_cases h2 : lo.toInt > hi.toInt
    · rw [if_neg h1, if_pos h2] at h; cases h
    · by_cases h3 : hi.toInt.toNat > dst.size
      · rw [if_neg h1, if_neg h2, if_pos h3] at h; cases h
      · rw [if_neg h1, if_neg h2, if_neg h3] at h
        have ht := Result.ok.inj h
        rw [← ht]
        exact sliceCopyLoop_size _ _ _

private theorem sliceCopyLoop_getElem_of_lt_off {α : Type} {dst src : Array α}
    {off srcOff rem j : Nat}
    (hj : j < off) (hjdst : j < dst.size)
    (hjres : j < (sliceCopyLoop dst src off srcOff rem).size) :
    (sliceCopyLoop dst src off srcOff rem)[j]'hjres = dst[j]'hjdst := by
  induction rem generalizing dst off srcOff with
  | zero => rfl
  | succ k ih =>
    unfold sliceCopyLoop
    split
    · rename_i hd
      split
      · rename_i hs
        exact (ih (dst := dst.set off (src[srcOff]'hs) hd) (off := off + 1)
          (srcOff := srcOff + 1) (by omega)
          (by rw [Array.size_set]; exact hjdst)
          (by rw [sliceCopyLoop_size, Array.size_set]; exact hjdst)).trans
          (Array.getElem_set_ne hd hjdst (by omega))
      · rfl
    · rfl

private theorem sliceCopyLoop_getElem_of_mem {α : Type} {dst src : Array α}
    {off rem j : Nat}
    (hdst : off + rem ≤ dst.size) (hsrc : off + rem ≤ src.size)
    (hj1 : off ≤ j) (hj2 : j < off + rem) (hjdst : j < dst.size)
    (hjres : j < (sliceCopyLoop dst src off off rem).size) :
    (sliceCopyLoop dst src off off rem)[j]'hjres = src[j]'(by omega) := by
  induction rem generalizing dst off with
  | zero => exfalso; omega
  | succ k ih =>
    unfold sliceCopyLoop
    split
    · rename_i hd
      split
      · rename_i hs
        by_cases hjoff : j = off
        · subst hjoff
          exact (sliceCopyLoop_getElem_of_lt_off
            (dst := dst.set j (src[j]'hs) hd) (off := j + 1) (srcOff := j + 1)
            (rem := k) (j := j) (by omega)
            (by rw [Array.size_set]; exact hjdst)
            (by rw [sliceCopyLoop_size, Array.size_set]; exact hjdst)).trans
            (Array.getElem_set_self hd)
        · have hjgt : off + 1 ≤ j := by omega
          exact ih (by rw [Array.size_set]; omega) (by omega) hjgt (by omega)
            (by rw [Array.size_set]; exact hjdst)
            (by rw [sliceCopyLoop_size, Array.size_set]; exact hjdst)
      · exfalso; omega
    · exfalso; omega

private theorem extract_size_of_le {α : Type} {s : Array α} {lo hi : Nat}
    (hle : lo ≤ hi) (hhi : hi ≤ s.size) :
    (s.extract lo hi).size = hi - lo := by
  rw [Array.size_extract, Nat.min_eq_left hhi]

private theorem extract_getElem_zero {α : Type} {s : Array α} {hi j : Nat}
    (hhi : hi ≤ s.size) {hj : j < (s.extract 0 hi).size} :
    (s.extract 0 hi)[j]'hj = s[j]'(by
      have hsz : (s.extract 0 hi).size = hi := by
        rw [extract_size_of_le (Nat.zero_le hi) hhi]; simp
      omega) := by
  have h := Array.getElem_extract (i := j) (xs := s) (start := 0) (stop := hi) hj
  simpa using h

private theorem isLikeSpecial_eq (b : U8) :
    isLikeSpecial b =
      (((b == (37 : U8)) || (b == (95 : U8))) || (b == (92 : U8))) := by
  unfold isLikeSpecial
  cases h1 : (b == (37 : U8)) <;> cases h2 : (b == (95 : U8)) <;>
    cases h3 : (b == (92 : U8)) <;> simp [h1, h2, h3]

private theorem u8_toNat_lt_of_lt {c : U8} (h : c < (255 : U8)) :
    c.toNat < 255 := h

private theorem u8_add_one_toNat {c : U8} (h : c.toNat < 255) :
    (c + 1).toNat = c.toNat + 1 := by
  rw [UInt8.toNat_add]
  have h1 : ((1 : U8).toNat) = 1 := rfl
  rw [h1]
  omega

private theorem u8_eq_255_of_not_lt {c : U8} (h : ¬c < (255 : U8)) :
    c = 255 := by
  apply UInt8.toNat_inj.mp
  have hle : c.toNat ≤ 255 := Nat.le_of_lt_succ (UInt8.toNat_lt c)
  have h2 : ¬c.toNat < 255 := by
    intro hh
    exact h hh
  have h255 : ((255 : U8).toNat) = 255 := rfl
  rw [h255]
  omega

private theorem compareAux_eq_neg_one_of_lt_at :
    ∀ (d : Nat) (a b : OdinString) (i k : Nat), k - i = d → i ≤ k →
    ∀ (hka : k < a.size) (hkb : k < b.size),
    (∀ j (hj1 : i ≤ j) (hj2 : j < k) (hja : j < a.size) (hjb : j < b.size),
      a[j]'hja = b[j]'hjb) →
    a[k]'hka < b[k]'hkb →
    odinStringCompareAux a b i = (-1 : I64) := by
  intro d
  induction d with
  | zero =>
    intro a b i k hk hik hka hkb _ hlt
    have hik_eq : i = k := by omega
    subst hik_eq
    unfold odinStringCompareAux
    simp [hka, hkb, hlt]
  | succ d ih =>
    intro a b i k hk hik hka hkb heq hlt
    have hik_lt : i < k := by omega
    have hai : i < a.size := Nat.lt_trans hik_lt hka
    have hbi : i < b.size := Nat.lt_trans hik_lt hkb
    have heqi := heq i (Nat.le_refl i) hik_lt hai hbi
    have hnotlt : ¬(a[i]'hai < b[i]'hbi) := by
      rw [heqi]; exact Nat.lt_irrefl _
    have hnotgt : ¬(a[i]'hai > b[i]'hbi) := by
      rw [heqi]; exact Nat.lt_irrefl _
    unfold odinStringCompareAux
    simp only [show (i < a.size ∧ i < b.size) from ⟨hai, hbi⟩, ↓reduceDIte,
      hnotlt, hnotgt, ↓reduceIte]
    exact ih a b (i + 1) k (by omega) (by omega) hka hkb
      (fun j hj1 hj2 hja hjb => heq j (by omega) hj2 hja hjb) hlt

private theorem compare_eq_neg_one_of_lt_at {a b : OdinString} {k : Nat}
    (hka : k < a.size) (hkb : k < b.size)
    (heq : ∀ j (hj : j < k) (hja : j < a.size) (hjb : j < b.size),
      a[j]'hja = b[j]'hjb)
    (hlt : a[k]'hka < b[k]'hkb) :
    odinStringCompare a b = (-1 : I64) := by
  unfold odinStringCompare
  exact compareAux_eq_neg_one_of_lt_at (k - 0) a b 0 k (by simp) (Nat.zero_le k)
    hka hkb (fun j hj1 hj2 hja hjb => heq j hj2 hja hjb) hlt

private theorem like_rangeLoopNat_spec (pat : OdinString)
    (hpat : (pat.size : Int) ≤ i64MaxInt)
    (cur : Nat) (rem : Nat) (st : OdinBool × OdinString)
    (hrem : cur + rem ≤ pat.size) :
    ∃ out : LoopOut (OdinBool × OdinString) (OdinString × OdinBool),
      rangeLoopNat (cur : Int) rem st
        (fun (i : I64) (__bst_2 : (OdinBool × OdinString)) => do
          let (__bst_2_exact, __bst_2_prefix_) := __bst_2
          let mut exact : OdinBool := __bst_2_exact
          let mut prefix_ : OdinString := __bst_2_prefix_
          let __init_3 : U8 := (← sliceGet (pat) (i))
          let mut c : U8 := __init_3
          if (((c == (37 : U8)) || (c == (95 : U8))) || (c == (92 : U8))) then do
            return LoopStep.ret (((← sliceSub (pat) ((0 : I64)) (i)), false))
          return LoopStep.cont (exact, prefix_)) = .ok out ∧
      ((∃ k, ∃ hk : k < pat.size, cur ≤ k ∧
          isLikeSpecial (pat[k]'hk) = true ∧
          (∀ j (hj1 : cur ≤ j) (hj2 : j < k) (hjp : j < pat.size),
            isLikeSpecial (pat[j]'hjp) = false) ∧
          out = .ret ((pat.extract 0 k, false) : OdinString × OdinBool)) ∨
       ((∀ j (hj1 : cur ≤ j) (hj2 : j < cur + rem) (hjp : j < pat.size),
          isLikeSpecial (pat[j]'hjp) = false) ∧
        out = .done st)) := by
  induction rem generalizing cur st with
  | zero =>
    refine ⟨.done st, rfl, Or.inr ⟨?_, rfl⟩⟩
    intro j hj1 hj2 _
    exfalso; omega
  | succ rem ih =>
    rcases st with ⟨ex, pf⟩
    have hjcur : cur < pat.size := by omega
    have hget : sliceGet pat (Int64.ofInt (cur : Int)) =
        .ok (pat[cur]'hjcur) :=
      sliceGet_of_lt (int64_toInt_ofInt_nat (n := cur) (by omega)) hjcur
    cases hb : isLikeSpecial (pat[cur]'hjcur) with
    | true =>
      have hcond : (((pat[cur]'hjcur == (37 : U8)) ||
          (pat[cur]'hjcur == (95 : U8))) ||
          (pat[cur]'hjcur == (92 : U8))) = true := by
        rw [← isLikeSpecial_eq]; exact hb
      have hcurInt : (Int64.ofInt (cur : Int)).toInt = (cur : Int) :=
        int64_toInt_ofInt_nat (n := cur) (by omega)
      have hsub : sliceSub pat (0 : I64) (Int64.ofInt (cur : Int)) =
          .ok (pat.extract 0 cur) := by
        have h0nat : ((0 : I64).toInt.toNat) = 0 := rfl
        have h := sliceSub_of_le (s := pat) (lo := (0 : I64))
          (hi := Int64.ofInt (cur : Int)) (by decide) (by omega) (by omega)
        simpa only [hcurInt, h0nat, Int.toNat_natCast] using h
      refine ⟨.ret ((pat.extract 0 cur, false) : OdinString × OdinBool), ?_,
        Or.inl ⟨cur, hjcur, Nat.le_refl cur, hb, ?_, rfl⟩⟩
      · unfold rangeLoopNat
        simp only [hget, hcond, ↓reduceIte, hsub,
          LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
      · intro j hj1 hj2 _
        exfalso; omega
    | false =>
      have hcond : (((pat[cur]'hjcur == (37 : U8)) ||
          (pat[cur]'hjcur == (95 : U8))) ||
          (pat[cur]'hjcur == (92 : U8))) = false := by
        rw [← isLikeSpecial_eq]; exact hb
      obtain ⟨out, hout, hor⟩ := ih (cur + 1) (ex, pf) (by omega)
      push_cast at hout
      refine ⟨out, ?_, ?_⟩
      · unfold rangeLoopNat
        simp only [hget, hcond, Bool.false_eq_true, ↓reduceIte,
          LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
        exact hout
      · rcases hor with ⟨k, hk, hk1, hspec, hnot, hout_eq⟩ | ⟨hnot, hout_eq⟩
        · refine Or.inl ⟨k, hk, by omega, hspec, ?_, hout_eq⟩
          intro j hj1 hj2 hjp
          by_cases hjc : j = cur
          · subst hjc; exact hb
          · exact hnot j (by omega) hj2 hjp
        · refine Or.inr ⟨?_, hout_eq⟩
          intro j hj1 hj2 hjp
          by_cases hjc : j = cur
          · subst hjc; exact hb
          · exact hnot j (by omega) (by omega) hjp

private theorem like_static_prefix_cases (pat : OdinString)
    (hpat : (pat.size : Int) ≤ i64MaxInt) :
    ∃ pfx exact,
      like_static_prefix pat = .ok (pfx, exact) ∧
      ((exact = true ∧ pfx = pat ∧ noLikeSpecial pat) ∨
       (exact = false ∧ ∃ k, ∃ hk : k < pat.size,
          pfx = pat.extract 0 k ∧ isLikeSpecial (pat[k]'hk) = true ∧
          ∀ j (hj : j < k) (hjp : j < pat.size),
            isLikeSpecial (pat[j]'hjp) = false)) := by
  have hlen : sliceLen pat = .ok (Int64.ofInt (pat.size : Int)) :=
    sliceLen_of_size_le hpat
  have hlenInt : (Int64.ofInt (pat.size : Int)).toInt = (pat.size : Int) :=
    int64_toInt_ofInt_nat hpat
  have hmain : like_static_prefix pat =
      (rangeLoop (0 : I64) (Int64.ofInt (pat.size : Int)) (false, (#[] : OdinString))
        (fun (i : I64) (__bst_2 : (OdinBool × OdinString)) => do
          let (__bst_2_exact, __bst_2_prefix_) := __bst_2
          let mut exact : OdinBool := __bst_2_exact
          let mut prefix_ : OdinString := __bst_2_prefix_
          let __init_3 : U8 := (← sliceGet (pat) (i))
          let mut c : U8 := __init_3
          if (((c == (37 : U8)) || (c == (95 : U8))) || (c == (92 : U8))) then do
            return LoopStep.ret (((← sliceSub (pat) ((0 : I64)) (i)), false))
          return LoopStep.cont (exact, prefix_)) >>= fun out => match out with
        | .ret r => .ok r
        | .done _s => .ok (pat, true)) := by
    unfold like_static_prefix
    simp only [hlen, LeadinTheory.result_bind_ok]
    rfl
  by_cases hsz : pat.size = 0
  · have hrange : rangeLoop (0 : I64) (Int64.ofInt (pat.size : Int))
        (false, (#[] : OdinString))
        (fun (i : I64) (__bst_2 : (OdinBool × OdinString)) => do
          let (__bst_2_exact, __bst_2_prefix_) := __bst_2
          let mut exact : OdinBool := __bst_2_exact
          let mut prefix_ : OdinString := __bst_2_prefix_
          let __init_3 : U8 := (← sliceGet (pat) (i))
          let mut c : U8 := __init_3
          if (((c == (37 : U8)) || (c == (95 : U8))) || (c == (92 : U8))) then do
            return LoopStep.ret (((← sliceSub (pat) ((0 : I64)) (i)), false))
          return LoopStep.cont (exact, prefix_)) =
        .ok (.done (false, (#[] : OdinString))) := by
      unfold rangeLoop
      simp [hlenInt, hsz]
    refine ⟨pat, true, ?_, Or.inl ⟨rfl, rfl, ?_⟩⟩
    · rw [hmain, hrange, LeadinTheory.result_bind_ok]
    · intro j hj
      exfalso
      rw [hsz] at hj
      exact Nat.not_lt_zero j hj
  · have hszpos : 0 < pat.size := Nat.pos_of_ne_zero hsz
    have hrangeNat : rangeLoop (0 : I64) (Int64.ofInt (pat.size : Int))
        (false, (#[] : OdinString))
        (fun (i : I64) (__bst_2 : (OdinBool × OdinString)) => do
          let (__bst_2_exact, __bst_2_prefix_) := __bst_2
          let mut exact : OdinBool := __bst_2_exact
          let mut prefix_ : OdinString := __bst_2_prefix_
          let __init_3 : U8 := (← sliceGet (pat) (i))
          let mut c : U8 := __init_3
          if (((c == (37 : U8)) || (c == (95 : U8))) || (c == (92 : U8))) then do
            return LoopStep.ret (((← sliceSub (pat) ((0 : I64)) (i)), false))
          return LoopStep.cont (exact, prefix_)) =
        rangeLoopNat ((0 : Nat) : Int) pat.size (false, (#[] : OdinString))
        (fun (i : I64) (__bst_2 : (OdinBool × OdinString)) => do
          let (__bst_2_exact, __bst_2_prefix_) := __bst_2
          let mut exact : OdinBool := __bst_2_exact
          let mut prefix_ : OdinString := __bst_2_prefix_
          let __init_3 : U8 := (← sliceGet (pat) (i))
          let mut c : U8 := __init_3
          if (((c == (37 : U8)) || (c == (95 : U8))) || (c == (92 : U8))) then do
            return LoopStep.ret (((← sliceSub (pat) ((0 : I64)) (i)), false))
          return LoopStep.cont (exact, prefix_)) := by
      unfold rangeLoop
      simp [hlenInt, hszpos]
    obtain ⟨out, hout, hor⟩ := like_rangeLoopNat_spec pat hpat 0 pat.size
      (false, (#[] : OdinString)) (by omega)
    rcases hor with ⟨k, hk, _hk1, hspec, hnot, hout_eq⟩ | ⟨hnot, hout_eq⟩
    · subst hout_eq
      refine ⟨pat.extract 0 k, false, ?_,
        Or.inr ⟨rfl, k, hk, rfl, hspec, ?_⟩⟩
      · simp only [hmain, hrangeNat, hout, LeadinTheory.result_bind_ok]
      · intro j hj hjp
        exact hnot j (Nat.zero_le j) hj hjp
    · subst hout_eq
      refine ⟨pat, true, ?_, Or.inl ⟨rfl, rfl, ?_⟩⟩
      · simp only [hmain, hrangeNat, hout, LeadinTheory.result_bind_ok]
      · intro j hj
        exact hnot j (Nat.zero_le j) (by simpa using hj) hj

theorem like_static_prefix_no_ub (pat : OdinString)
    (hpat : (pat.size : Int) ≤ i64MaxInt) :
    ∃ pfx exact, like_static_prefix pat = .ok (pfx, exact) := by
  obtain ⟨pfx, exact, h, _⟩ := like_static_prefix_cases pat hpat
  exact ⟨pfx, exact, h⟩

theorem like_static_prefix_sound (pat : OdinString)
    (hpat : (pat.size : Int) ≤ i64MaxInt)
    (pfx : OdinString) (exact : OdinBool)
    (h : like_static_prefix pat = .ok (pfx, exact)) :
    isBytePrefix pfx pat ∧ noLikeSpecial pfx ∧
    (exact = true → pfx = pat ∧ noLikeSpecial pat) ∧
    (exact = false → ∃ hlt : pfx.size < pat.size,
      isLikeSpecial (pat[pfx.size]'hlt) = true) := by
  obtain ⟨pfx0, exact0, h0, hor⟩ := like_static_prefix_cases pat hpat
  rw [h0] at h
  have hinj := Result.ok.inj h
  rw [Prod.mk.injEq] at hinj
  obtain ⟨rfl, rfl⟩ := hinj
  rcases hor with ⟨rfl, rfl, hno⟩ | ⟨hex, k, hk, hpfx_eq, hspec, hnot⟩
  · refine ⟨?_, hno, fun _ => ⟨rfl, hno⟩, fun hfalse => by cases hfalse⟩
    unfold isBytePrefix
    exact ⟨Nat.le_refl _, fun j _ _ => rfl⟩
  · subst hex
    subst hpfx_eq
    have hsz_eq : (pat.extract 0 k).size = k := by
      simp [Array.size_extract, Nat.min_eq_left (show k ≤ pat.size by omega)]
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold isBytePrefix
      refine ⟨?_, ?_⟩
      · rw [hsz_eq]; omega
      · intro j hj1 _
        rw [extract_getElem_zero (show k ≤ pat.size by omega)]
    · intro j hj
      rw [hsz_eq] at hj
      rw [extract_getElem_zero (show k ≤ pat.size by omega)]
      exact hnot j hj (by omega)
    · intro htrue
      cases htrue
    · intro _
      refine ⟨?_, ?_⟩
      · rw [hsz_eq]; exact hk
      · simp only [hsz_eq]
        exact hspec

private theorem result_bind_ub {α β : Type} (m : String) (f : α → Result β) :
    ((Result.ub m : Result α) >>= f) = .ub m := rfl

private theorem next_body_size (prefix_ : OdinString)
    (st : (OdinSlice U8) × I64 × OdinString × OdinBool)
    (step : LoopStep ((OdinSlice U8) × I64 × OdinString × OdinBool)
      ((OdinString × OdinBool) × OdinSlice U8))
    (h : (fun (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
      let (__bst_8_buf, __bst_8_i, __bst_8_next, __bst_8_ok) := __bst_8
      let mut buf : (OdinSlice U8) := __bst_8_buf
      let mut i : I64 := __bst_8_i
      let mut next : OdinString := __bst_8_next
      let mut ok : OdinBool := __bst_8_ok
      if ((← sliceGet (prefix_) (i)) < (255 : U8)) then do
        let __copy_9 : (OdinSlice U8) := (← sliceCopyInto (buf) ((0 : I64)) (i) ((← sliceSub (prefix_) ((0 : I64)) (i))))
        buf := __copy_9
        let __asgn_10 : U8 := ((← sliceGet (prefix_) (i)) + (1 : U8))
        let __idx_11 : I64 := i
        let __set_12 : (OdinSlice U8) := (← sliceSet (buf) (__idx_11) (__asgn_10))
        buf := __set_12
        return LoopStep.ret (((((← sliceSub (buf) ((0 : I64)) ((i + (1 : I64)))) : OdinString), true), buf))
      let __asgn_13 : I64 := (1 : I64)
      let __upd_14 : I64 := (i - __asgn_13)
      i := __upd_14
      return LoopStep.cont (buf, i, next, ok)) st = .ok step) :
    (∀ s', step = .cont s' → s'.1.size = st.1.size) ∧
    (∀ s', step = .brk s' → s'.1.size = st.1.size) ∧
    (∀ r, step = .ret r → r.2.size = st.1.size) := by
  rcases st with ⟨buf, i, next, ok⟩
  cases hget : sliceGet prefix_ i with
  | ub m => simp [hget] at h
  | ok c =>
    by_cases hc : c < (255 : U8)
    · cases hsubp : sliceSub prefix_ (0 : I64) i with
      | ub m => simp [hget, hc, hsubp] at h
      | ok src =>
        cases hcopy : sliceCopyInto buf (0 : I64) i src with
        | ub m => simp [hget, hc, hsubp, hcopy] at h
        | ok buf1 =>
          cases hset : sliceSet buf1 i (c + 1) with
          | ub m => simp [hget, hc, hsubp, hcopy, hset] at h
          | ok buf2 =>
            cases hsubb : sliceSub buf2 (0 : I64) (i + 1) with
            | ub m => simp [hget, hc, hsubp, hcopy, hset, hsubb] at h
            | ok nextStr =>
              have hstep : step =
                  .ret (((nextStr, true), buf2) :
                    (OdinString × OdinBool) × OdinSlice U8) := by
                have hh : (fun (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
                    let (__bst_8_buf, __bst_8_i, __bst_8_next, __bst_8_ok) := __bst_8
                    let mut buf : (OdinSlice U8) := __bst_8_buf
                    let mut i : I64 := __bst_8_i
                    let mut next : OdinString := __bst_8_next
                    let mut ok : OdinBool := __bst_8_ok
                    if ((← sliceGet (prefix_) (i)) < (255 : U8)) then do
                      let __copy_9 : (OdinSlice U8) := (← sliceCopyInto (buf) ((0 : I64)) (i) ((← sliceSub (prefix_) ((0 : I64)) (i))))
                      buf := __copy_9
                      let __asgn_10 : U8 := ((← sliceGet (prefix_) (i)) + (1 : U8))
                      let __idx_11 : I64 := i
                      let __set_12 : (OdinSlice U8) := (← sliceSet (buf) (__idx_11) (__asgn_10))
                      buf := __set_12
                      return LoopStep.ret (((((← sliceSub (buf) ((0 : I64)) ((i + (1 : I64)))) : OdinString), true), buf))
                    let __asgn_13 : I64 := (1 : I64)
                    let __upd_14 : I64 := (i - __asgn_13)
                    i := __upd_14
                    return LoopStep.cont (buf, i, next, ok)) (buf, i, next, ok) =
                    .ok (.ret (((nextStr, true), buf2) :
                      (OdinString × OdinBool) × OdinSlice U8)) := by
                  simp only [hget, hc, ↓reduceIte, hsubp, hcopy, hset, hsubb,
                    LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
                rw [hh] at h
                exact (Result.ok.inj h).symm
              have h1sz : buf1.size = buf.size := sliceCopyInto_size_of_ok hcopy
              have h2sz : buf2.size = buf1.size := sliceSet_size_of_ok hset
              subst hstep
              refine ⟨?_, ?_, ?_⟩
              · intro s' hs; cases hs
              · intro s' hs; cases hs
              · intro r hr; cases hr; exact h2sz.trans h1sz
    · have hstep : step = .cont (buf, i - 1, next, ok) := by
        have hh : (fun (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
            let (__bst_8_buf, __bst_8_i, __bst_8_next, __bst_8_ok) := __bst_8
            let mut buf : (OdinSlice U8) := __bst_8_buf
            let mut i : I64 := __bst_8_i
            let mut next : OdinString := __bst_8_next
            let mut ok : OdinBool := __bst_8_ok
            if ((← sliceGet (prefix_) (i)) < (255 : U8)) then do
              let __copy_9 : (OdinSlice U8) := (← sliceCopyInto (buf) ((0 : I64)) (i) ((← sliceSub (prefix_) ((0 : I64)) (i))))
              buf := __copy_9
              let __asgn_10 : U8 := ((← sliceGet (prefix_) (i)) + (1 : U8))
              let __idx_11 : I64 := i
              let __set_12 : (OdinSlice U8) := (← sliceSet (buf) (__idx_11) (__asgn_10))
              buf := __set_12
              return LoopStep.ret (((((← sliceSub (buf) ((0 : I64)) ((i + (1 : I64)))) : OdinString), true), buf))
            let __asgn_13 : I64 := (1 : I64)
            let __upd_14 : I64 := (i - __asgn_13)
            i := __upd_14
            return LoopStep.cont (buf, i, next, ok)) (buf, i, next, ok) =
            .ok (.cont (buf, i - 1, next, ok) :
              LoopStep ((OdinSlice U8) × I64 × OdinString × OdinBool)
                ((OdinString × OdinBool) × OdinSlice U8)) := by
          simp only [hget, hc, ↓reduceIte,
            LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
        rw [hh] at h
        exact (Result.ok.inj h).symm
      subst hstep
      refine ⟨?_, ?_, ?_⟩
      · intro s' hs; cases hs; rfl
      · intro s' hs; cases hs
      · intro r hr; cases hr

private theorem next_body_step (prefix_ : OdinString)
    (buf : OdinSlice U8) (i : I64) (next : OdinString) (ok : OdinBool)
    (hmax : (prefix_.size : Int) ≤ i64MaxInt)
    (hbuf : prefix_.size ≤ buf.size)
    (hi0 : 0 ≤ i.toInt) (hilt : i.toInt.toNat < prefix_.size) :
    ∃ step, (fun (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
      let (__bst_8_buf, __bst_8_i, __bst_8_next, __bst_8_ok) := __bst_8
      let mut buf : (OdinSlice U8) := __bst_8_buf
      let mut i : I64 := __bst_8_i
      let mut next : OdinString := __bst_8_next
      let mut ok : OdinBool := __bst_8_ok
      if ((← sliceGet (prefix_) (i)) < (255 : U8)) then do
        let __copy_9 : (OdinSlice U8) := (← sliceCopyInto (buf) ((0 : I64)) (i) ((← sliceSub (prefix_) ((0 : I64)) (i))))
        buf := __copy_9
        let __asgn_10 : U8 := ((← sliceGet (prefix_) (i)) + (1 : U8))
        let __idx_11 : I64 := i
        let __set_12 : (OdinSlice U8) := (← sliceSet (buf) (__idx_11) (__asgn_10))
        buf := __set_12
        return LoopStep.ret (((((← sliceSub (buf) ((0 : I64)) ((i + (1 : I64)))) : OdinString), true), buf))
      let __asgn_13 : I64 := (1 : I64)
      let __upd_14 : I64 := (i - __asgn_13)
      i := __upd_14
      return LoopStep.cont (buf, i, next, ok)) (buf, i, next, ok) = .ok step ∧
      ((prefix_[i.toInt.toNat]'hilt < (255 : U8)) →
        ∃ buf2,
          step = .ret ((((buf2.extract 0 (i.toInt.toNat + 1)) : OdinString),
            true), buf2) ∧
          buf2.size = buf.size ∧
          (∀ h : i.toInt.toNat < buf2.size,
            buf2[i.toInt.toNat]'h = (prefix_[i.toInt.toNat]'hilt) + 1) ∧
          (∀ j (hj : j < i.toInt.toNat) (hjb : j < buf2.size)
              (hjp : j < prefix_.size),
            buf2[j]'hjb = prefix_[j]'hjp)) ∧
      ((¬ prefix_[i.toInt.toNat]'hilt < (255 : U8)) →
        step = .cont (buf, i - 1, next, ok)) := by
  have hget : sliceGet prefix_ i = .ok (prefix_[i.toInt.toNat]'hilt) :=
    sliceGet_of_lt (by omega) hilt
  by_cases h255 : prefix_[i.toInt.toNat]'hilt < (255 : U8)
  · have hsubp : sliceSub prefix_ (0 : I64) i =
        .ok (prefix_.extract 0 i.toInt.toNat) := by
      have h0nat : ((0 : I64).toInt.toNat) = 0 := rfl
      have h := sliceSub_of_le (s := prefix_) (lo := (0 : I64)) (hi := i)
        (by decide) (by omega) (by omega)
      simpa only [h0nat] using h
    have hsrcsz : (prefix_.extract 0 i.toInt.toNat).size = i.toInt.toNat := by
      simp only [extract_size_of_le (Nat.zero_le _)
        (show i.toInt.toNat ≤ prefix_.size by omega), Nat.sub_zero]
    have hcopy : sliceCopyInto buf (0 : I64) i (prefix_.extract 0 i.toInt.toNat) =
        .ok (sliceCopyLoop buf (prefix_.extract 0 i.toInt.toNat) 0 0
          i.toInt.toNat) := by
      have h0nat : ((0 : I64).toInt.toNat) = 0 := rfl
      have h := sliceCopyInto_of_le (dst := buf)
        (src := prefix_.extract 0 i.toInt.toNat) (lo := (0 : I64)) (hi := i)
        (by decide) (by omega) (by omega)
      simpa only [h0nat, hsrcsz, Nat.sub_zero, Nat.min_self] using h
    obtain ⟨buf1, hbuf1def⟩ : ∃ b : OdinSlice U8,
        b = sliceCopyLoop buf (prefix_.extract 0 i.toInt.toNat) 0 0
          i.toInt.toNat := ⟨_, rfl⟩
    rw [← hbuf1def] at hcopy
    have hcopysz : buf1.size = buf.size := by
      rw [hbuf1def]; exact sliceCopyLoop_size _ _ _
    have hb1lt : i.toInt.toNat < buf1.size := by rw [hcopysz]; omega
    have hset : sliceSet buf1 i ((prefix_[i.toInt.toNat]'hilt) + 1) =
        .ok (buf1.set i.toInt.toNat ((prefix_[i.toInt.toNat]'hilt) + 1) hb1lt) :=
      sliceSet_of_lt hi0 hb1lt
    have hadd1 : (i + 1).toInt = i.toInt + 1 :=
      int64_add_one_toInt' (by omega) (by omega)
    have hadd1nat : (i + 1).toInt.toNat = i.toInt.toNat + 1 := by omega
    have hsubb : sliceSub (buf1.set i.toInt.toNat
          ((prefix_[i.toInt.toNat]'hilt) + 1) hb1lt) (0 : I64) (i + 1) =
        .ok ((buf1.set i.toInt.toNat ((prefix_[i.toInt.toNat]'hilt) + 1)
          hb1lt).extract 0 (i.toInt.toNat + 1)) := by
      have h0nat : ((0 : I64).toInt.toNat) = 0 := rfl
      have hsz2 : (buf1.set i.toInt.toNat ((prefix_[i.toInt.toNat]'hilt) + 1)
          hb1lt).size = buf.size := by
        rw [Array.size_set]; exact hcopysz
      have h := sliceSub_of_le
        (s := buf1.set i.toInt.toNat ((prefix_[i.toInt.toNat]'hilt) + 1) hb1lt)
        (lo := (0 : I64)) (hi := i + 1) (by decide) (by omega) (by omega)
      simpa only [h0nat, hadd1nat] using h
    refine ⟨.ret ((((buf1.set i.toInt.toNat ((prefix_[i.toInt.toNat]'hilt) + 1)
        hb1lt).extract 0 (i.toInt.toNat + 1) : OdinString), true),
        buf1.set i.toInt.toNat ((prefix_[i.toInt.toNat]'hilt) + 1) hb1lt), ?_, ?_,
        fun hcon => absurd h255 hcon⟩
    · simp only [hget, h255, ↓reduceIte, hsubp, hcopy, hset, hsubb,
        LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
    · intro _
      refine ⟨buf1.set i.toInt.toNat ((prefix_[i.toInt.toNat]'hilt) + 1) hb1lt,
        rfl, ?_, ?_, ?_⟩
      · rw [Array.size_set]; exact hcopysz
      · intro h
        exact Array.getElem_set_self hb1lt
      · intro j hj hjb _
        have hne : i.toInt.toNat ≠ j := by omega
        have hjb1 : j < buf1.size := by
          have hh := hjb
          rw [Array.size_set] at hh
          exact hh
        have h2 := sliceCopyLoop_getElem_of_mem (dst := buf)
          (src := prefix_.extract 0 i.toInt.toNat) (off := 0)
          (rem := i.toInt.toNat) (j := j) (by omega) (by omega)
          (Nat.zero_le j) (by omega) (by omega) (by rw [← hbuf1def]; exact hjb1)
        simp only [← hbuf1def] at h2
        exact (Array.getElem_set_ne hb1lt hjb1 hne).trans
          (h2.trans (extract_getElem_zero (show i.toInt.toNat ≤ prefix_.size by omega)))
  · have hbody : (fun (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
        let (__bst_8_buf, __bst_8_i, __bst_8_next, __bst_8_ok) := __bst_8
        let mut buf : (OdinSlice U8) := __bst_8_buf
        let mut i : I64 := __bst_8_i
        let mut next : OdinString := __bst_8_next
        let mut ok : OdinBool := __bst_8_ok
        if ((← sliceGet (prefix_) (i)) < (255 : U8)) then do
          let __copy_9 : (OdinSlice U8) := (← sliceCopyInto (buf) ((0 : I64)) (i) ((← sliceSub (prefix_) ((0 : I64)) (i))))
          buf := __copy_9
          let __asgn_10 : U8 := ((← sliceGet (prefix_) (i)) + (1 : U8))
          let __idx_11 : I64 := i
          let __set_12 : (OdinSlice U8) := (← sliceSet (buf) (__idx_11) (__asgn_10))
          buf := __set_12
          return LoopStep.ret (((((← sliceSub (buf) ((0 : I64)) ((i + (1 : I64)))) : OdinString), true), buf))
        let __asgn_13 : I64 := (1 : I64)
        let __upd_14 : I64 := (i - __asgn_13)
        i := __upd_14
        return LoopStep.cont (buf, i, next, ok)) (buf, i, next, ok) =
        .ok (.cont (buf, i - 1, next, ok) :
          LoopStep ((OdinSlice U8) × I64 × OdinString × OdinBool)
            ((OdinString × OdinBool) × OdinSlice U8)) := by
      simp only [hget, h255, ↓reduceIte,
        LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
    exact ⟨.cont (buf, i - 1, next, ok), hbody, fun hlt => absurd hlt h255,
      fun _ => rfl⟩

private theorem next_whileLoop_size (prefix_ : OdinString) :
    ∀ (fuel : Nat) (st : (OdinSlice U8) × I64 × OdinString × OdinBool)
      (out : LoopOut ((OdinSlice U8) × I64 × OdinString × OdinBool)
        ((OdinString × OdinBool) × OdinSlice U8)),
      whileLoop fuel
        (fun (__cst_7 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
          let (__cst_7_buf, __cst_7_i, __cst_7_next, __cst_7_ok) := __cst_7
          let buf : (OdinSlice U8) := __cst_7_buf
          let i : I64 := __cst_7_i
          let next : OdinString := __cst_7_next
          let ok : OdinBool := __cst_7_ok
          pure ((i >= (0 : I64))))
        (fun (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
          let (__bst_8_buf, __bst_8_i, __bst_8_next, __bst_8_ok) := __bst_8
          let mut buf : (OdinSlice U8) := __bst_8_buf
          let mut i : I64 := __bst_8_i
          let mut next : OdinString := __bst_8_next
          let mut ok : OdinBool := __bst_8_ok
          if ((← sliceGet (prefix_) (i)) < (255 : U8)) then do
            let __copy_9 : (OdinSlice U8) := (← sliceCopyInto (buf) ((0 : I64)) (i) ((← sliceSub (prefix_) ((0 : I64)) (i))))
            buf := __copy_9
            let __asgn_10 : U8 := ((← sliceGet (prefix_) (i)) + (1 : U8))
            let __idx_11 : I64 := i
            let __set_12 : (OdinSlice U8) := (← sliceSet (buf) (__idx_11) (__asgn_10))
            buf := __set_12
            return LoopStep.ret (((((← sliceSub (buf) ((0 : I64)) ((i + (1 : I64)))) : OdinString), true), buf))
          let __asgn_13 : I64 := (1 : I64)
          let __upd_14 : I64 := (i - __asgn_13)
          i := __upd_14
          return LoopStep.cont (buf, i, next, ok)) st = .ok out →
      (∀ s', out = .done s' → s'.1.size = st.1.size) ∧
      (∀ r, out = .ret r → r.2.size = st.1.size) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st out h
    unfold whileLoop at h
    cases h
  | succ fuel ih =>
    intro st out h
    have hcond : (fun (__cst_7 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
          let (__cst_7_buf, __cst_7_i, __cst_7_next, __cst_7_ok) := __cst_7
          let buf : (OdinSlice U8) := __cst_7_buf
          let i : I64 := __cst_7_i
          let next : OdinString := __cst_7_next
          let ok : OdinBool := __cst_7_ok
          pure ((i >= (0 : I64)))) st =
        Result.ok (decide (st.2.1 >= (0 : I64))) := by
      rcases st with ⟨buf, i, next, ok⟩
      rfl
    unfold whileLoop at h
    simp only [hcond, LeadinTheory.result_bind_ok] at h
    cases hb : decide (st.2.1 >= (0 : I64)) with
    | false =>
      simp only [hb, Bool.not_false, ↓reduceIte, LeadinTheory.result_bind_ok] at h
      have hout : out = .done st := (Result.ok.inj h).symm
      subst hout
      refine ⟨?_, ?_⟩
      · intro s' hs; cases hs; rfl
      · intro r hr; cases hr
    | true =>
      simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hstep : ((fun (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
          let (__bst_8_buf, __bst_8_i, __bst_8_next, __bst_8_ok) := __bst_8
          let mut buf : (OdinSlice U8) := __bst_8_buf
          let mut i : I64 := __bst_8_i
          let mut next : OdinString := __bst_8_next
          let mut ok : OdinBool := __bst_8_ok
          if ((← sliceGet (prefix_) (i)) < (255 : U8)) then do
            let __copy_9 : (OdinSlice U8) := (← sliceCopyInto (buf) ((0 : I64)) (i) ((← sliceSub (prefix_) ((0 : I64)) (i))))
            buf := __copy_9
            let __asgn_10 : U8 := ((← sliceGet (prefix_) (i)) + (1 : U8))
            let __idx_11 : I64 := i
            let __set_12 : (OdinSlice U8) := (← sliceSet (buf) (__idx_11) (__asgn_10))
            buf := __set_12
            return LoopStep.ret (((((← sliceSub (buf) ((0 : I64)) ((i + (1 : I64)))) : OdinString), true), buf))
          let __asgn_13 : I64 := (1 : I64)
          let __upd_14 : I64 := (i - __asgn_13)
          i := __upd_14
          return LoopStep.cont (buf, i, next, ok)) st :
          Result (LoopStep ((OdinSlice U8) × I64 × OdinString × OdinBool)
            ((OdinString × OdinBool) × OdinSlice U8))) with
      | ub m =>
        simp only [hstep, result_bind_ub] at h
        cases h
      | ok step =>
        simp only [hstep, LeadinTheory.result_bind_ok] at h
        obtain ⟨hc1, hc2, hc3⟩ := next_body_size prefix_ st step hstep
        cases step with
        | cont s' =>
          obtain ⟨hdone, hret⟩ := ih s' out h
          refine ⟨?_, ?_⟩
          · intro s'' hs
            exact (hdone s'' hs).trans (hc1 s' rfl)
          · intro r hr
            exact (hret r hr).trans (hc1 s' rfl)
        | brk s' =>
          have hout : out = .done s' := (Result.ok.inj h).symm
          subst hout
          refine ⟨?_, ?_⟩
          · intro s'' hs; cases hs; exact hc2 s' rfl
          · intro r hr; cases hr
        | ret r =>
          have hout : out = .ret r := (Result.ok.inj h).symm
          subst hout
          refine ⟨?_, ?_⟩
          · intro s' hs; cases hs
          · intro r' hr; cases hr; exact hc3 r rfl

private theorem next_whileLoop_forward (prefix_ : OdinString)
    (hmax : (prefix_.size : Int) ≤ i64MaxInt) :
    ∀ (fuel : Nat) (st : (OdinSlice U8) × I64 × OdinString × OdinBool) (k : Nat),
      st.2.1.toInt = ((k : Nat) : Int) - 1 →
      k ≤ prefix_.size →
      prefix_.size ≤ st.1.size →
      k + 1 ≤ fuel →
      ∃ out : LoopOut ((OdinSlice U8) × I64 × OdinString × OdinBool)
          ((OdinString × OdinBool) × OdinSlice U8),
        whileLoop fuel
          (fun (__cst_7 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
            let (__cst_7_buf, __cst_7_i, __cst_7_next, __cst_7_ok) := __cst_7
            let buf : (OdinSlice U8) := __cst_7_buf
            let i : I64 := __cst_7_i
            let next : OdinString := __cst_7_next
            let ok : OdinBool := __cst_7_ok
            pure ((i >= (0 : I64))))
          (fun (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
            let (__bst_8_buf, __bst_8_i, __bst_8_next, __bst_8_ok) := __bst_8
            let mut buf : (OdinSlice U8) := __bst_8_buf
            let mut i : I64 := __bst_8_i
            let mut next : OdinString := __bst_8_next
            let mut ok : OdinBool := __bst_8_ok
            if ((← sliceGet (prefix_) (i)) < (255 : U8)) then do
              let __copy_9 : (OdinSlice U8) := (← sliceCopyInto (buf) ((0 : I64)) (i) ((← sliceSub (prefix_) ((0 : I64)) (i))))
              buf := __copy_9
              let __asgn_10 : U8 := ((← sliceGet (prefix_) (i)) + (1 : U8))
              let __idx_11 : I64 := i
              let __set_12 : (OdinSlice U8) := (← sliceSet (buf) (__idx_11) (__asgn_10))
              buf := __set_12
              return LoopStep.ret (((((← sliceSub (buf) ((0 : I64)) ((i + (1 : I64)))) : OdinString), true), buf))
            let __asgn_13 : I64 := (1 : I64)
            let __upd_14 : I64 := (i - __asgn_13)
            i := __upd_14
            return LoopStep.cont (buf, i, next, ok)) st = .ok out ∧
        (∀ s', out = .done s' → s'.1 = st.1) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st k _ _ _ hfuel
    exfalso; omega
  | succ fuel ih =>
    intro st k hik hk1 hbufsz hfuel
    rcases st with ⟨buf, i, next, ok⟩
    dsimp only at hik hk1 hbufsz
    have hcond : (fun (__cst_7 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
          let (__cst_7_buf, __cst_7_i, __cst_7_next, __cst_7_ok) := __cst_7
          let buf : (OdinSlice U8) := __cst_7_buf
          let i : I64 := __cst_7_i
          let next : OdinString := __cst_7_next
          let ok : OdinBool := __cst_7_ok
          pure ((i >= (0 : I64)))) (buf, i, next, ok) =
        Result.ok (decide (i >= (0 : I64))) := rfl
    unfold whileLoop
    simp only [hcond, LeadinTheory.result_bind_ok]
    cases hb : decide (i >= (0 : I64)) with
    | false =>
      simp only [hb, Bool.not_false, ↓reduceIte, LeadinTheory.result_bind_ok]
      refine ⟨.done (buf, i, next, ok), rfl, ?_⟩
      intro s' hs; cases hs; rfl
    | true =>
      simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hi0 : 0 ≤ i.toInt := by
        have h1 : (i >= (0 : I64)) := of_decide_eq_true hb
        exact Int64.le_iff_toInt_le.mp h1
      have hilt : i.toInt.toNat < prefix_.size := by omega
      obtain ⟨step, hstep, hretF, hcontF⟩ :=
        next_body_step prefix_ buf i next ok hmax hbufsz hi0 hilt
      by_cases h255 : prefix_[i.toInt.toNat]'hilt < (255 : U8)
      · obtain ⟨buf2, hstepret, -, -, -⟩ := hretF h255
        subst hstepret
        simp only [hstep, LeadinTheory.result_bind_ok]
        refine ⟨.ret ((((buf2.extract 0 (i.toInt.toNat + 1)) : OdinString), true),
          buf2), rfl, ?_⟩
        intro s' hs; cases hs
      · have hstepcont : step = .cont (buf, i - 1, next, ok) := hcontF h255
        subst hstepcont
        simp only [hstep, LeadinTheory.result_bind_ok]
        have hik' : (i - 1).toInt = (((k - 1 : Nat)) : Int) - 1 := by
          have hsub1 : (i - 1).toInt = i.toInt - 1 :=
            int64_sub_one_toInt' (by omega) (by omega)
          omega
        obtain ⟨out, hout, hdone⟩ := ih (buf, i - 1, next, ok) (k - 1) hik'
          (by omega) hbufsz (by omega)
        refine ⟨out, hout, ?_⟩
        intro s' hs
        exact hdone s' hs

private theorem next_whileLoop_ret_spec (prefix_ : OdinString)
    (hmax : (prefix_.size : Int) ≤ i64MaxInt) :
    ∀ (fuel : Nat) (st : (OdinSlice U8) × I64 × OdinString × OdinBool)
      (out : LoopOut ((OdinSlice U8) × I64 × OdinString × OdinBool)
        ((OdinString × OdinBool) × OdinSlice U8)),
      whileLoop fuel
        (fun (__cst_7 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
          let (__cst_7_buf, __cst_7_i, __cst_7_next, __cst_7_ok) := __cst_7
          let buf : (OdinSlice U8) := __cst_7_buf
          let i : I64 := __cst_7_i
          let next : OdinString := __cst_7_next
          let ok : OdinBool := __cst_7_ok
          pure ((i >= (0 : I64))))
        (fun (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
          let (__bst_8_buf, __bst_8_i, __bst_8_next, __bst_8_ok) := __bst_8
          let mut buf : (OdinSlice U8) := __bst_8_buf
          let mut i : I64 := __bst_8_i
          let mut next : OdinString := __bst_8_next
          let mut ok : OdinBool := __bst_8_ok
          if ((← sliceGet (prefix_) (i)) < (255 : U8)) then do
            let __copy_9 : (OdinSlice U8) := (← sliceCopyInto (buf) ((0 : I64)) (i) ((← sliceSub (prefix_) ((0 : I64)) (i))))
            buf := __copy_9
            let __asgn_10 : U8 := ((← sliceGet (prefix_) (i)) + (1 : U8))
            let __idx_11 : I64 := i
            let __set_12 : (OdinSlice U8) := (← sliceSet (buf) (__idx_11) (__asgn_10))
            buf := __set_12
            return LoopStep.ret (((((← sliceSub (buf) ((0 : I64)) ((i + (1 : I64)))) : OdinString), true), buf))
          let __asgn_13 : I64 := (1 : I64)
          let __upd_14 : I64 := (i - __asgn_13)
          i := __upd_14
          return LoopStep.cont (buf, i, next, ok)) st = .ok out →
      prefix_.size ≤ st.1.size →
      -1 ≤ st.2.1.toInt →
      st.2.1.toInt < (prefix_.size : Int) →
      ((∀ (nextStr : OdinString) (okv : OdinBool) (buf' : OdinSlice U8),
          out = .ret ((nextStr, okv), buf') →
          okv = true ∧ ∃ m, ∃ hm : m < prefix_.size, ∃ buf2 : OdinSlice U8,
            nextStr = buf2.extract 0 (m + 1) ∧ buf'.size = st.1.size ∧
            buf2.size = st.1.size ∧
            (prefix_[m]'hm).toNat < 255 ∧
            (∀ h : m < buf2.size,
              buf2[m]'h = (prefix_[m]'hm) + 1) ∧
            (∀ j (hj : j < m) (hjb : j < buf2.size) (hjp : j < prefix_.size),
              buf2[j]'hjb = prefix_[j]'hjp)) ∧
       (∀ s', out = .done s' →
          s'.1 = st.1 ∧ s'.2.1.toInt = -1 ∧ s'.2.2 = st.2.2)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st out h
    unfold whileLoop at h
    cases h
  | succ fuel ih =>
    intro st out h hbufsz hi1 hi2
    rcases st with ⟨buf, i, next, ok⟩
    dsimp only at hbufsz hi1 hi2
    have hcond : (fun (__cst_7 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
          let (__cst_7_buf, __cst_7_i, __cst_7_next, __cst_7_ok) := __cst_7
          let buf : (OdinSlice U8) := __cst_7_buf
          let i : I64 := __cst_7_i
          let next : OdinString := __cst_7_next
          let ok : OdinBool := __cst_7_ok
          pure ((i >= (0 : I64)))) (buf, i, next, ok) =
        Result.ok (decide (i >= (0 : I64))) := rfl
    unfold whileLoop at h
    simp only [hcond, LeadinTheory.result_bind_ok] at h
    cases hb : decide (i >= (0 : I64)) with
    | false =>
      simp only [hb, Bool.not_false, ↓reduceIte, LeadinTheory.result_bind_ok] at h
      have hout : out = .done (buf, i, next, ok) := (Result.ok.inj h).symm
      subst hout
      have hi_eq : i.toInt = -1 := by
        have hnot0 : ¬(0 ≤ i.toInt) := by
          intro h0
          have hle : (0 : I64) ≤ i := Int64.le_iff_toInt_le.mpr h0
          have hge : (i >= (0 : I64)) := hle
          have hdec : decide (i >= (0 : I64)) = true := by simp [hge]
          rw [hdec] at hb
          cases hb
        omega
      refine ⟨?_, ?_⟩
      · intro nextStr okv buf' hr; cases hr
      · intro s' hs; cases hs; exact ⟨rfl, hi_eq, rfl⟩
    | true =>
      simp only [hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hi0 : 0 ≤ i.toInt := by
        have h1 : (i >= (0 : I64)) := of_decide_eq_true hb
        exact Int64.le_iff_toInt_le.mp h1
      have hilt : i.toInt.toNat < prefix_.size := by omega
      obtain ⟨step, hstep, hretF, hcontF⟩ :=
        next_body_step prefix_ buf i next ok hmax hbufsz hi0 hilt
      by_cases h255 : prefix_[i.toInt.toNat]'hilt < (255 : U8)
      · obtain ⟨buf2, hstepret, hbuf2sz, hbuf2m, hbuf2lt⟩ := hretF h255
        subst hstepret
        simp only [hstep, LeadinTheory.result_bind_ok] at h
        have hout : out = .ret ((((buf2.extract 0 (i.toInt.toNat + 1)) : OdinString),
            true), buf2) := (Result.ok.inj h).symm
        subst hout
        refine ⟨?_, ?_⟩
        · intro nextStr okv buf' hr
          cases hr
          exact ⟨rfl, i.toInt.toNat, hilt, buf2, rfl, hbuf2sz, hbuf2sz,
            u8_toNat_lt_of_lt h255, hbuf2m, hbuf2lt⟩
        · intro s' hs; cases hs
      · have hstepcont : step = .cont (buf, i - 1, next, ok) := hcontF h255
        subst hstepcont
        simp only [hstep, LeadinTheory.result_bind_ok] at h
        have hsub1 : (i - 1).toInt = i.toInt - 1 :=
          int64_sub_one_toInt' (by omega) (by omega)
        obtain ⟨hret, hdone⟩ := ih (buf, i - 1, next, ok) out h hbufsz
          (by show -1 ≤ (i - 1).toInt; omega)
          (by show (i - 1).toInt < (prefix_.size : Int); omega)
        refine ⟨?_, ?_⟩
        · intro nextStr okv buf' hr
          exact hret nextStr okv buf' hr
        · intro s' hs
          exact hdone s' hs

private theorem next_initial_i_int {prefix_ : OdinString}
    (hpsz : (prefix_.size : Int) ≤ i64MaxInt) :
    (Int64.ofInt (prefix_.size : Int) - 1).toInt = (prefix_.size : Int) - 1 := by
  have h1 : (Int64.ofInt (prefix_.size : Int)).toInt = (prefix_.size : Int) :=
    int64_toInt_ofInt_nat hpsz
  have hsub := int64_sub_one_toInt' (x := Int64.ofInt (prefix_.size : Int))
    (by rw [h1]; omega) (by rw [h1]; exact hpsz)
  rw [h1] at hsub
  exact hsub

private theorem next_utf8_prefix_cases (fuel : Nat) (prefix_ : OdinString)
    (buf : OdinSlice U8)
    (hpsz : (prefix_.size : Int) ≤ i64MaxInt)
    (hbsz : (buf.size : Int) ≤ i64MaxInt) :
    ((prefix_.size = 0 ∨ prefix_.size > buf.size) →
      next_utf8_prefix fuel prefix_ buf =
        .ok (((#[] : OdinString), false), buf)) ∧
    ((¬(prefix_.size = 0 ∨ prefix_.size > buf.size)) →
      next_utf8_prefix fuel prefix_ buf =
        (whileLoop fuel
          (fun (__cst_7 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
            let (__cst_7_buf, __cst_7_i, __cst_7_next, __cst_7_ok) := __cst_7
            let buf : (OdinSlice U8) := __cst_7_buf
            let i : I64 := __cst_7_i
            let next : OdinString := __cst_7_next
            let ok : OdinBool := __cst_7_ok
            pure ((i >= (0 : I64))))
          (fun (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
            let (__bst_8_buf, __bst_8_i, __bst_8_next, __bst_8_ok) := __bst_8
            let mut buf : (OdinSlice U8) := __bst_8_buf
            let mut i : I64 := __bst_8_i
            let mut next : OdinString := __bst_8_next
            let mut ok : OdinBool := __bst_8_ok
            if ((← sliceGet (prefix_) (i)) < (255 : U8)) then do
              let __copy_9 : (OdinSlice U8) := (← sliceCopyInto (buf) ((0 : I64)) (i) ((← sliceSub (prefix_) ((0 : I64)) (i))))
              buf := __copy_9
              let __asgn_10 : U8 := ((← sliceGet (prefix_) (i)) + (1 : U8))
              let __idx_11 : I64 := i
              let __set_12 : (OdinSlice U8) := (← sliceSet (buf) (__idx_11) (__asgn_10))
              buf := __set_12
              return LoopStep.ret (((((← sliceSub (buf) ((0 : I64)) ((i + (1 : I64)))) : OdinString), true), buf))
            let __asgn_13 : I64 := (1 : I64)
            let __upd_14 : I64 := (i - __asgn_13)
            i := __upd_14
            return LoopStep.cont (buf, i, next, ok))
          (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false) >>=
          fun out => match out with
          | .ret r => .ok r
          | .done s' => .ok (((#[] : OdinString), false), s'.1))) := by
  have hlenp : sliceLen prefix_ = .ok (Int64.ofInt (prefix_.size : Int)) :=
    sliceLen_of_size_le hpsz
  have hlenb : sliceLen buf = .ok (Int64.ofInt (buf.size : Int)) :=
    sliceLen_of_size_le hbsz
  have hlenpInt : (Int64.ofInt (prefix_.size : Int)).toInt = (prefix_.size : Int) :=
    int64_toInt_ofInt_nat hpsz
  have hlenbInt : (Int64.ofInt (buf.size : Int)).toInt = (buf.size : Int) :=
    int64_toInt_ofInt_nat hbsz
  constructor
  · intro hev
    by_cases hp0 : prefix_.size = 0
    · have hbeq : ((Int64.ofInt (prefix_.size : Int)) == (0 : I64)) = true := by
        simp [hp0]
      unfold next_utf8_prefix
      simp only [hlenp, hlenb, LeadinTheory.result_bind_ok,
        LeadinTheory.result_pure_eq, hbeq, ↓reduceIte]
    · have hgt : prefix_.size > buf.size := by omega
      have hne : Int64.ofInt (prefix_.size : Int) ≠ 0 := by
        intro hh
        have h2 := congrArg Int64.toInt hh
        rw [hlenpInt] at h2
        have h0i : ((0 : I64).toInt) = 0 := rfl
        rw [h0i] at h2
        omega
      have hbeq : ((Int64.ofInt (prefix_.size : Int)) == (0 : I64)) = false :=
        beq_false_of_ne hne
      have hgtdec : decide ((Int64.ofInt (prefix_.size : Int)) >
          (Int64.ofInt (buf.size : Int))) = true := by
        simp only [decide_eq_true_eq]
        exact Int64.lt_iff_toInt_lt.mpr (by rw [hlenpInt, hlenbInt]; omega)
      unfold next_utf8_prefix
      simp only [hlenp, hlenb, LeadinTheory.result_bind_ok,
        LeadinTheory.result_pure_eq, hbeq, Bool.false_eq_true, ↓reduceIte, hgtdec]
  · intro hnev
    have hp0 : prefix_.size ≠ 0 := by omega
    have hngt : ¬prefix_.size > buf.size := by omega
    have hne : Int64.ofInt (prefix_.size : Int) ≠ 0 := by
      intro hh
      have h2 := congrArg Int64.toInt hh
      rw [hlenpInt] at h2
      have h0i : ((0 : I64).toInt) = 0 := rfl
      rw [h0i] at h2
      omega
    have hbeq : ((Int64.ofInt (prefix_.size : Int)) == (0 : I64)) = false :=
      beq_false_of_ne hne
    have hngtdec : decide ((Int64.ofInt (prefix_.size : Int)) >
        (Int64.ofInt (buf.size : Int))) = false := by
      simp only [decide_eq_false_iff_not]
      intro hh
      have h2 := Int64.lt_iff_toInt_lt.mp hh
      rw [hlenpInt, hlenbInt] at h2
      omega
    unfold next_utf8_prefix
    simp only [hlenp, hlenb, LeadinTheory.result_bind_ok,
      LeadinTheory.result_pure_eq, hbeq, Bool.false_eq_true, ↓reduceIte, hngtdec]
    rfl

private theorem next_size_le_of_ok {fuel : Nat} {prefix_ : OdinString}
    {buf : OdinSlice U8} {next : OdinString} {ok : OdinBool} {buf' : OdinSlice U8}
    (h : next_utf8_prefix fuel prefix_ buf = .ok ((next, ok), buf')) :
    (prefix_.size : Int) ≤ i64MaxInt ∧
      (prefix_.size = 0 ∨ (buf.size : Int) ≤ i64MaxInt) := by
  have hpmain : (prefix_.size : Int) ≤ i64MaxInt := by
    by_cases hle : (prefix_.size : Int) ≤ i64MaxInt
    · exact hle
    · exfalso
      have hgt2 : (prefix_.size : Int) > i64MaxInt := by omega
      have hlen : sliceLen prefix_ = .ub "slice length overflows i64" := by
        unfold sliceLen
        simp [hgt2]
      unfold next_utf8_prefix at h
      simp only [hlen, result_bind_ub] at h
      cases h
  refine ⟨hpmain, ?_⟩
  by_cases hp0 : prefix_.size = 0
  · exact Or.inl hp0
  · right
    by_cases hle2 : (buf.size : Int) ≤ i64MaxInt
    · exact hle2
    · exfalso
      have hgt2 : (buf.size : Int) > i64MaxInt := by omega
      have hlenp : sliceLen prefix_ =
          .ok (Int64.ofInt (prefix_.size : Int)) := sliceLen_of_size_le hpmain
      have hlenb : sliceLen buf = .ub "slice length overflows i64" := by
        unfold sliceLen
        simp [hgt2]
      have hlenpInt : (Int64.ofInt (prefix_.size : Int)).toInt =
          (prefix_.size : Int) := int64_toInt_ofInt_nat hpmain
      have hne : Int64.ofInt (prefix_.size : Int) ≠ 0 := by
        intro hh
        have h2 := congrArg Int64.toInt hh
        rw [hlenpInt] at h2
        have h0i : ((0 : I64).toInt) = 0 := rfl
        rw [h0i] at h2
        omega
      have hbeq : ((Int64.ofInt (prefix_.size : Int)) == (0 : I64)) = false :=
        beq_false_of_ne hne
      unfold next_utf8_prefix at h
      simp only [hlenp, hlenb, hbeq, Bool.false_eq_true, ↓reduceIte,
        result_bind_ub, LeadinTheory.result_bind_ok] at h
      cases h

theorem next_utf8_prefix_no_ub (fuel : Nat) (prefix_ : OdinString)
    (buf : OdinSlice U8)
    (hpsz : (prefix_.size : Int) ≤ i64MaxInt)
    (hbsz : (buf.size : Int) ≤ i64MaxInt)
    (hfuel : prefix_.size + 1 ≤ fuel) :
    ∃ next ok buf', next_utf8_prefix fuel prefix_ buf = .ok ((next, ok), buf') := by
  by_cases hev : prefix_.size = 0 ∨ prefix_.size > buf.size
  · exact ⟨#[], false, buf, (next_utf8_prefix_cases fuel prefix_ buf hpsz hbsz).1 hev⟩
  · have hle : prefix_.size ≤ buf.size := by omega
    obtain ⟨out, hout, -⟩ := next_whileLoop_forward prefix_ hpsz fuel
      (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false)
      prefix_.size (next_initial_i_int hpsz) (Nat.le_refl _) hle hfuel
    have hnc := (next_utf8_prefix_cases fuel prefix_ buf hpsz hbsz).2 hev
    cases out with
    | ret r =>
      obtain ⟨⟨next, ok⟩, buf'⟩ := r
      exact ⟨next, ok, buf', by simp only [hnc, hout, LeadinTheory.result_bind_ok]⟩
    | done s' =>
      exact ⟨#[], false, s'.1,
        by simp only [hnc, hout, LeadinTheory.result_bind_ok]⟩

theorem next_utf8_prefix_empty_or_short_buf (fuel : Nat) (prefix_ : OdinString)
    (buf : OdinSlice U8)
    (hpsz : (prefix_.size : Int) ≤ i64MaxInt)
    (hbsz : (buf.size : Int) ≤ i64MaxInt)
    (hev : prefix_.size = 0 ∨ prefix_.size > buf.size) :
    next_utf8_prefix fuel prefix_ buf = .ok ((#[], false), buf) :=
  (next_utf8_prefix_cases fuel prefix_ buf hpsz hbsz).1 hev

theorem next_utf8_prefix_all_ff (fuel : Nat) (prefix_ : OdinString)
    (buf : OdinSlice U8)
    (hpsz : (prefix_.size : Int) ≤ i64MaxInt)
    (hbsz : (buf.size : Int) ≤ i64MaxInt)
    (hfuel : prefix_.size + 1 ≤ fuel)
    (hall : allFF prefix_) :
    ∃ buf', next_utf8_prefix fuel prefix_ buf = .ok (((#[] : OdinString), false), buf') := by
  by_cases hev : prefix_.size = 0 ∨ prefix_.size > buf.size
  · exact ⟨buf, (next_utf8_prefix_cases fuel prefix_ buf hpsz hbsz).1 hev⟩
  · have hle : prefix_.size ≤ buf.size := by omega
    have hi_int : (Int64.ofInt (prefix_.size : Int) - 1).toInt =
        (prefix_.size : Int) - 1 := next_initial_i_int hpsz
    obtain ⟨out, hout, -⟩ := next_whileLoop_forward prefix_ hpsz fuel
      (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false)
      prefix_.size hi_int (Nat.le_refl _) hle hfuel
    have hnc := (next_utf8_prefix_cases fuel prefix_ buf hpsz hbsz).2 hev
    obtain ⟨hretH, hdoneH⟩ := next_whileLoop_ret_spec prefix_ hpsz fuel
      (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false) out hout
      hle (by show -1 ≤ (Int64.ofInt (prefix_.size : Int) - 1).toInt; omega)
      (by show (Int64.ofInt (prefix_.size : Int) - 1).toInt <
        (prefix_.size : Int); omega)
    cases out with
    | ret r =>
      obtain ⟨⟨nextStr, okv⟩, buf'⟩ := r
      obtain ⟨-, m, hm, buf2, -, -, -, hm255, -, -⟩ := hretH nextStr okv buf' rfl
      exfalso
      have h255eq : prefix_[m]'hm = (255 : U8) := hall m hm
      simp [h255eq] at hm255
    | done s' =>
      exact ⟨s'.1, by simp only [hnc, hout, LeadinTheory.result_bind_ok]⟩

theorem next_utf8_prefix_buf_len_preserved (fuel : Nat) (prefix_ : OdinString)
    (buf : OdinSlice U8) (next : OdinString) (ok : OdinBool) (buf' : OdinSlice U8)
    (h : next_utf8_prefix fuel prefix_ buf = .ok ((next, ok), buf')) :
    buf'.size = buf.size := by
  obtain ⟨hpmain, hp0_or_hb⟩ := next_size_le_of_ok h
  rcases hp0_or_hb with hp0 | hbmain
  · have hlenp : sliceLen prefix_ =
        .ok (Int64.ofInt (prefix_.size : Int)) := sliceLen_of_size_le hpmain
    have hbuf_eq : buf' = buf := by
      have hh := h
      have hbeq : ((Int64.ofInt (prefix_.size : Int)) == (0 : I64)) = true := by
        simp [hp0]
      unfold next_utf8_prefix at hh
      simp only [hlenp, LeadinTheory.result_bind_ok,
        LeadinTheory.result_pure_eq, hbeq, ↓reduceIte] at hh
      have hinj := Result.ok.inj hh
      exact (congrArg Prod.snd hinj).symm
    rw [hbuf_eq]
  · have hcases := next_utf8_prefix_cases fuel prefix_ buf hpmain hbmain
    by_cases hev : prefix_.size = 0 ∨ prefix_.size > buf.size
    · rw [hcases.1 hev] at h
      have hinj := Result.ok.inj h
      have h2 : buf = buf' := congrArg Prod.snd hinj
      rw [← h2]
    · have hnc := hcases.2 hev
      cases hw : whileLoop fuel
          (fun (__cst_7 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
            let (__cst_7_buf, __cst_7_i, __cst_7_next, __cst_7_ok) := __cst_7
            let buf : (OdinSlice U8) := __cst_7_buf
            let i : I64 := __cst_7_i
            let next : OdinString := __cst_7_next
            let ok : OdinBool := __cst_7_ok
            pure ((i >= (0 : I64))))
          (fun (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
            let (__bst_8_buf, __bst_8_i, __bst_8_next, __bst_8_ok) := __bst_8
            let mut buf : (OdinSlice U8) := __bst_8_buf
            let mut i : I64 := __bst_8_i
            let mut next : OdinString := __bst_8_next
            let mut ok : OdinBool := __bst_8_ok
            if ((← sliceGet (prefix_) (i)) < (255 : U8)) then do
              let __copy_9 : (OdinSlice U8) := (← sliceCopyInto (buf) ((0 : I64)) (i) ((← sliceSub (prefix_) ((0 : I64)) (i))))
              buf := __copy_9
              let __asgn_10 : U8 := ((← sliceGet (prefix_) (i)) + (1 : U8))
              let __idx_11 : I64 := i
              let __set_12 : (OdinSlice U8) := (← sliceSet (buf) (__idx_11) (__asgn_10))
              buf := __set_12
              return LoopStep.ret (((((← sliceSub (buf) ((0 : I64)) ((i + (1 : I64)))) : OdinString), true), buf))
            let __asgn_13 : I64 := (1 : I64)
            let __upd_14 : I64 := (i - __asgn_13)
            i := __upd_14
            return LoopStep.cont (buf, i, next, ok))
          (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false) with
      | ub m =>
        rw [hnc, hw, result_bind_ub] at h
        cases h
      | ok out =>
        simp only [hnc, hw, LeadinTheory.result_bind_ok] at h
        obtain ⟨hdone_sz, hret_sz⟩ := next_whileLoop_size prefix_ fuel
          (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false)
          out hw
        cases out with
        | done s' =>
          have hinj := Result.ok.inj h
          have h2 : s'.1 = buf' := congrArg Prod.snd hinj
          have hsz := hdone_sz s' rfl
          exact (congrArg Array.size h2).symm.trans hsz
        | ret r =>
          have hinj := Result.ok.inj h
          have h2 : r.2 = buf' := congrArg Prod.snd hinj
          have hsz := hret_sz r rfl
          exact (congrArg Array.size h2).symm.trans hsz

theorem next_utf8_prefix_strict_upper_bound (fuel : Nat) (prefix_ : OdinString)
    (buf : OdinSlice U8) (next : OdinString) (buf' : OdinSlice U8)
    (hpsz : (prefix_.size : Int) ≤ i64MaxInt)
    (hbsz : (buf.size : Int) ≤ i64MaxInt)
    (h : next_utf8_prefix fuel prefix_ buf = .ok ((next, true), buf')) :
    (0 < next.size ∧ next.size ≤ prefix_.size) ∧
    odinStringCompare prefix_ next = (-1 : I64) ∧
    (∀ s, isBytePrefix prefix_ s → odinStringCompare s next = (-1 : I64)) := by
  have hcases := next_utf8_prefix_cases fuel prefix_ buf hpsz hbsz
  by_cases hev : prefix_.size = 0 ∨ prefix_.size > buf.size
  · rw [hcases.1 hev] at h
    have hinj := Result.ok.inj h
    have h2 : false = true := congrArg (fun z => z.1.2) hinj
    cases h2
  · rw [hcases.2 hev] at h
    cases hw : whileLoop fuel
        (fun (__cst_7 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
          let (__cst_7_buf, __cst_7_i, __cst_7_next, __cst_7_ok) := __cst_7
          let buf : (OdinSlice U8) := __cst_7_buf
          let i : I64 := __cst_7_i
          let next : OdinString := __cst_7_next
          let ok : OdinBool := __cst_7_ok
          pure ((i >= (0 : I64))))
        (fun (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
          let (__bst_8_buf, __bst_8_i, __bst_8_next, __bst_8_ok) := __bst_8
          let mut buf : (OdinSlice U8) := __bst_8_buf
          let mut i : I64 := __bst_8_i
          let mut next : OdinString := __bst_8_next
          let mut ok : OdinBool := __bst_8_ok
          if ((← sliceGet (prefix_) (i)) < (255 : U8)) then do
            let __copy_9 : (OdinSlice U8) := (← sliceCopyInto (buf) ((0 : I64)) (i) ((← sliceSub (prefix_) ((0 : I64)) (i))))
            buf := __copy_9
            let __asgn_10 : U8 := ((← sliceGet (prefix_) (i)) + (1 : U8))
            let __idx_11 : I64 := i
            let __set_12 : (OdinSlice U8) := (← sliceSet (buf) (__idx_11) (__asgn_10))
            buf := __set_12
            return LoopStep.ret (((((← sliceSub (buf) ((0 : I64)) ((i + (1 : I64)))) : OdinString), true), buf))
          let __asgn_13 : I64 := (1 : I64)
          let __upd_14 : I64 := (i - __asgn_13)
          i := __upd_14
          return LoopStep.cont (buf, i, next, ok))
        (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false) with
    | ub m =>
      rw [hw, result_bind_ub] at h
      cases h
    | ok out =>
      have hle : prefix_.size ≤ buf.size := by omega
      have hi_int : (Int64.ofInt (prefix_.size : Int) - 1).toInt =
          (prefix_.size : Int) - 1 := next_initial_i_int hpsz
      obtain ⟨hretH, hdoneH⟩ := next_whileLoop_ret_spec prefix_ hpsz fuel
        (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false)
        out hw hle
        (by show -1 ≤ (Int64.ofInt (prefix_.size : Int) - 1).toInt; omega)
        (by show (Int64.ofInt (prefix_.size : Int) - 1).toInt <
          (prefix_.size : Int); omega)
      simp only [hw, LeadinTheory.result_bind_ok] at h
      cases out with
      | done s' =>
        have hinj := Result.ok.inj h
        have h2 : false = true := congrArg (fun z => z.1.2) hinj
        cases h2
      | ret r =>
        obtain ⟨⟨nextStr, okv⟩, bufR⟩ := r
        have hinj := Result.ok.inj h
        rw [Prod.mk.injEq, Prod.mk.injEq] at hinj
        obtain ⟨⟨hnext_eqn, -⟩, -⟩ := hinj
        obtain ⟨-, m, hm, buf2, hnext_eq, -, hbuf2sz, hm255, hbuf2m, hbuf2lt⟩ :=
          hretH nextStr okv bufR rfl
        rw [← hnext_eqn]
        have hbuf2sz' : buf2.size = buf.size := hbuf2sz
        have hnextsz : nextStr.size = m + 1 := by
          rw [hnext_eq]
          simp [Array.size_extract,
            Nat.min_eq_left (show m + 1 ≤ buf2.size by omega)]
        have hnext_eq_prefix : ∀ j (hj : j < m) (hjb : j < nextStr.size),
            nextStr[j]'hjb = prefix_[j]'(by omega) := by
          intro j hj hjb
          simp only [hnext_eq, extract_getElem_zero (show m + 1 ≤ buf2.size by omega)]
          exact hbuf2lt j hj (by omega) (by omega)
        have hnext_m : ∀ (hjb : m < nextStr.size),
            nextStr[m]'hjb = (prefix_[m]'hm) + 1 := by
          intro hjb
          simp only [hnext_eq, extract_getElem_zero (show m + 1 ≤ buf2.size by omega)]
          exact hbuf2m (by omega)
        have hlt_m : ∀ (hjb : m < nextStr.size), prefix_[m]'hm < nextStr[m]'hjb := by
          intro hjb
          rw [hnext_m hjb]
          have hnat : (prefix_[m]'hm).toNat < ((prefix_[m]'hm) + 1).toNat := by
            rw [u8_add_one_toNat hm255]; omega
          exact hnat
        refine ⟨⟨by omega, by omega⟩, ?_, ?_⟩
        · apply compare_eq_neg_one_of_lt_at (k := m) hm (by omega)
          · intro j hj _ hjb
            exact (hnext_eq_prefix j hj hjb).symm
          · exact hlt_m _
        · intro s hs
          unfold isBytePrefix at hs
          obtain ⟨hpre_le, hpre⟩ := hs
          apply compare_eq_neg_one_of_lt_at (k := m) (by omega) (by omega)
          · intro j hj hja hjb
            rw [hnext_eq_prefix j hj hjb]
            exact (hpre j (by omega) (by omega)).symm
          · have hsm : s[m]'(by omega) = prefix_[m]'hm :=
              (hpre m hm (by omega)).symm
            exact hsm.symm ▸ hlt_m (show m < nextStr.size by omega)

end TinyQueryVerified.Stage4.LikePrefixProof
