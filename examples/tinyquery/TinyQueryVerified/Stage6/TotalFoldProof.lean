import TinyQueryVerified.Stage6.TotalFoldCaptured
import TinyQueryVerified.Stage6.TotalFoldSpec
import LeadinTheory

namespace TinyQueryVerified.Stage6.TotalFoldProof

open LeadinTrusted
open TinyQueryVerified.Stage6.TotalFoldCaptured
open TinyQueryVerified.Stage6.TotalFoldSpec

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

private theorem result_bind_ub {α β : Type} (m : String) (f : α → Result β) :
    ((Result.ub m : Result α) >>= f) = .ub m := rfl

private theorem next_body_step (prefix_ : OdinString) (a : I64)
    (buf : OdinSlice U8) (i : I64) (next : OdinString) (ok : OdinBool)
    (hmax : (prefix_.size : Int) ≤ i64MaxInt)
    (hbuf : prefix_.size ≤ buf.size)
    (hi0 : 0 ≤ i.toInt) (hilt : i.toInt.toNat < prefix_.size) :
    ∃ step, (fun (_idx : I64) (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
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
      return LoopStep.cont (buf, i, next, ok)) a (buf, i, next, ok) = .ok step ∧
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
  · have hbody : (fun (_idx : I64) (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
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
        return LoopStep.cont (buf, i, next, ok)) a (buf, i, next, ok) =
        .ok (.cont (buf, i - 1, next, ok) :
          LoopStep ((OdinSlice U8) × I64 × OdinString × OdinBool)
            ((OdinString × OdinBool) × OdinSlice U8)) := by
      simp only [hget, h255, ↓reduceIte,
        LeadinTheory.result_bind_ok, LeadinTheory.result_pure_eq]
    exact ⟨.cont (buf, i - 1, next, ok), hbody, fun hlt => absurd hlt h255,
      fun _ => rfl⟩

private theorem next_range_forward (prefix_ : OdinString)
    (hmax : (prefix_.size : Int) ≤ i64MaxInt) :
    ∀ (k : Nat) (st : (OdinSlice U8) × I64 × OdinString × OdinBool),
      st.2.1.toInt = ((k : Nat) : Int) - 1 →
      k ≤ prefix_.size →
      prefix_.size ≤ st.1.size →
      ∃ out : LoopOut ((OdinSlice U8) × I64 × OdinString × OdinBool)
          ((OdinString × OdinBool) × OdinSlice U8),
        rangeLoopDownNat (((k : Nat) : Int) - 1) k st (fun (_idx : I64) (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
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
      return LoopStep.cont (buf, i, next, ok)) = .ok out ∧
        (∀ s', out = .done s' → s'.1 = st.1) := by
  intro k
  induction k with
  | zero =>
    intro st _ _ _
    exact ⟨.done st, rfl, fun s' hs => by cases hs; rfl⟩
  | succ k ih =>
    intro st hik hk hbufsz
    rcases st with ⟨buf, i, next, ok⟩
    dsimp only at hik hk hbufsz
    have hik' : i.toInt = (k : Int) := by omega
    have hilt : i.toInt.toNat < prefix_.size := by omega
    obtain ⟨step, hstep, hretF, hcontF⟩ :=
      next_body_step prefix_ (Int64.ofInt (((k + 1 : Nat) : Int) - 1)) buf i next ok
        hmax hbufsz (by omega) hilt
    by_cases h255 : prefix_[i.toInt.toNat]'hilt < (255 : U8)
    · obtain ⟨buf2, hstepret, -, -, -⟩ := hretF h255
      subst hstepret
      refine ⟨.ret ((((buf2.extract 0 (i.toInt.toNat + 1)) : OdinString), true),
        buf2), ?_, ?_⟩
      · unfold rangeLoopDownNat
        simp only [hstep, LeadinTheory.result_bind_ok]
      · intro s' hs; cases hs
    · have hstepcont : step = .cont (buf, i - 1, next, ok) := hcontF h255
      subst hstepcont
      have hik'' : (i - 1).toInt = ((k : Nat) : Int) - 1 := by
        have hsub1 : (i - 1).toInt = i.toInt - 1 :=
          int64_sub_one_toInt' (by omega) (by omega)
        omega
      obtain ⟨out, hout, hdone⟩ := ih (buf, i - 1, next, ok) hik''
        (by omega) hbufsz
      refine ⟨out, ?_, hdone⟩
      · unfold rangeLoopDownNat
        simp only [hstep, LeadinTheory.result_bind_ok]
        have hcurEq : (((k + 1 : Nat) : Int) - 1) - 1 = ((k : Nat) : Int) - 1 := by
          omega
        rw [hcurEq]
        exact hout

private theorem next_range_ret_spec (prefix_ : OdinString)
    (hmax : (prefix_.size : Int) ≤ i64MaxInt) :
    ∀ (k : Nat) (st : (OdinSlice U8) × I64 × OdinString × OdinBool)
      (out : LoopOut ((OdinSlice U8) × I64 × OdinString × OdinBool)
        ((OdinString × OdinBool) × OdinSlice U8)),
      rangeLoopDownNat (((k : Nat) : Int) - 1) k st (fun (_idx : I64) (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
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
      return LoopStep.cont (buf, i, next, ok)) = .ok out →
      st.2.1.toInt = ((k : Nat) : Int) - 1 →
      k ≤ prefix_.size →
      prefix_.size ≤ st.1.size →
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
  intro k
  induction k with
  | zero =>
    intro st out h hik _ _
    have hout : out = .done st := by
      have hh : rangeLoopDownNat (((0 : Nat) : Int) - 1) 0 st (fun (_idx : I64) (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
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
      return LoopStep.cont (buf, i, next, ok)) =
          .ok (.done st) := rfl
      rw [hh] at h
      exact (Result.ok.inj h).symm
    subst hout
    refine ⟨?_, ?_⟩
    · intro nextStr okv buf' hr; cases hr
    · intro s' hs; cases hs; exact ⟨rfl, by omega, rfl⟩
  | succ k ih =>
    intro st out h hik hk hbufsz
    rcases st with ⟨buf, i, next, ok⟩
    dsimp only at hik hk hbufsz
    have hik' : i.toInt = (k : Int) := by omega
    have hilt : i.toInt.toNat < prefix_.size := by omega
    obtain ⟨step, hstep, hretF, hcontF⟩ :=
      next_body_step prefix_ (Int64.ofInt (((k + 1 : Nat) : Int) - 1)) buf i next ok
        hmax hbufsz (by omega) hilt
    unfold rangeLoopDownNat at h
    simp only [hstep, LeadinTheory.result_bind_ok] at h
    by_cases h255 : prefix_[i.toInt.toNat]'hilt < (255 : U8)
    · obtain ⟨buf2, hstepret, hbuf2sz, hbuf2m, hbuf2lt⟩ := hretF h255
      subst hstepret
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
      have hik'' : (i - 1).toInt = ((k : Nat) : Int) - 1 := by
        have hsub1 : (i - 1).toInt = i.toInt - 1 :=
          int64_sub_one_toInt' (by omega) (by omega)
        omega
      have hcurEq : (((k + 1 : Nat) : Int) - 1) - 1 = ((k : Nat) : Int) - 1 := by
        omega
      rw [hcurEq] at h
      exact ih (buf, i - 1, next, ok) out h hik'' (by omega) hbufsz

private theorem next_initial_i_int {prefix_ : OdinString}
    (hpsz : (prefix_.size : Int) ≤ i64MaxInt) :
    (Int64.ofInt (prefix_.size : Int) - 1).toInt = (prefix_.size : Int) - 1 := by
  have h1 : (Int64.ofInt (prefix_.size : Int)).toInt = (prefix_.size : Int) :=
    int64_toInt_ofInt_nat hpsz
  have hsub := int64_sub_one_toInt' (x := Int64.ofInt (prefix_.size : Int))
    (by rw [h1]; omega) (by rw [h1]; exact hpsz)
  rw [h1] at hsub
  exact hsub

private theorem next_utf8_prefix_cases (prefix_ : OdinString)
    (buf : OdinSlice U8)
    (hpsz : (prefix_.size : Int) ≤ i64MaxInt)
    (hbsz : (buf.size : Int) ≤ i64MaxInt) :
    ((prefix_.size = 0 ∨ prefix_.size > buf.size) →
      next_utf8_prefix prefix_ buf =
        .ok (((#[] : OdinString), false), buf)) ∧
    ((¬(prefix_.size = 0 ∨ prefix_.size > buf.size)) →
      next_utf8_prefix prefix_ buf =
        (rangeLoopDownNat ((prefix_.size : Int) - 1) prefix_.size
          (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false)
          (fun (_idx : I64) (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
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
      return LoopStep.cont (buf, i, next, ok)) >>=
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
    have hrange : rangeLoopDown (Int64.ofInt (prefix_.size : Int) - 1) (0 : I64)
        (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false)
        (fun (_idx : I64) (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
        let __do_lift ← sliceGet prefix_ __bst_8.2.fst
        if (__do_lift < (255 : U8)) then do
          let __do_lift ← sliceSub prefix_ (0 : I64) __bst_8.2.fst
          let __do_lift ← sliceCopyInto __bst_8.fst (0 : I64) __bst_8.2.fst __do_lift
          let __do_lift_1 ← sliceGet prefix_ __bst_8.2.fst
          let __do_lift ← sliceSet __do_lift __bst_8.2.fst (__do_lift_1 + (1 : U8))
          let __do_lift_2 ← sliceSub __do_lift (0 : I64) (__bst_8.2.fst + (1 : I64))
          Result.ok (LoopStep.ret ((__do_lift_2, true), __do_lift))
        else Result.ok (LoopStep.cont (__bst_8.fst, __bst_8.2.fst - (1 : I64), __bst_8.2.2.fst, __bst_8.2.2.snd))) =
      rangeLoopDownNat ((prefix_.size : Int) - 1) prefix_.size
        (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false)
        (fun (_idx : I64) (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
        let __do_lift ← sliceGet prefix_ __bst_8.2.fst
        if (__do_lift < (255 : U8)) then do
          let __do_lift ← sliceSub prefix_ (0 : I64) __bst_8.2.fst
          let __do_lift ← sliceCopyInto __bst_8.fst (0 : I64) __bst_8.2.fst __do_lift
          let __do_lift_1 ← sliceGet prefix_ __bst_8.2.fst
          let __do_lift ← sliceSet __do_lift __bst_8.2.fst (__do_lift_1 + (1 : U8))
          let __do_lift_2 ← sliceSub __do_lift (0 : I64) (__bst_8.2.fst + (1 : I64))
          Result.ok (LoopStep.ret ((__do_lift_2, true), __do_lift))
        else Result.ok (LoopStep.cont (__bst_8.fst, __bst_8.2.fst - (1 : I64), __bst_8.2.2.fst, __bst_8.2.2.snd))) := by
      unfold rangeLoopDown
      have hiInt := next_initial_i_int hpsz
      have h0i : ((0 : I64).toInt) = 0 := rfl
      simp only [hiInt]
      have hcond : (0 : I64).toInt ≤ (prefix_.size : Int) - 1 := by
        rw [h0i]; omega
      simp only [hcond, ↓reduceDIte]
      have hrem : (((prefix_.size : Int) - 1 - (0 : I64).toInt + 1).toNat) =
          prefix_.size := by
        have heq : (prefix_.size : Int) - 1 - (0 : I64).toInt + 1 =
            (prefix_.size : Int) := by simp
        rw [heq]
        exact Int.toNat_natCast _
      rw [hrem]
      rfl
    unfold next_utf8_prefix
    simp only [hlenp, hlenb, LeadinTheory.result_bind_ok,
      LeadinTheory.result_pure_eq, hbeq, Bool.false_eq_true, ↓reduceIte, hngtdec]
    rw [hrange]
    rfl

theorem next_utf8_prefix_total_no_ub : ∀ (prefix_ : OdinString) (buf : OdinSlice U8),
    (prefix_.size : Int) ≤ i64MaxInt → (buf.size : Int) ≤ i64MaxInt →
    ∃ next ok buf', next_utf8_prefix prefix_ buf = .ok ((next, ok), buf') := by
  intro prefix_ buf hpsz hbsz
  by_cases hev : prefix_.size = 0 ∨ prefix_.size > buf.size
  · exact ⟨#[], false, buf, (next_utf8_prefix_cases prefix_ buf hpsz hbsz).1 hev⟩
  · have hle : prefix_.size ≤ buf.size := by omega
    obtain ⟨out, hout, -⟩ := next_range_forward prefix_ hpsz prefix_.size
      (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false)
      (next_initial_i_int hpsz) (Nat.le_refl _) hle
    have hnc := (next_utf8_prefix_cases prefix_ buf hpsz hbsz).2 hev
    cases out with
    | ret r =>
      obtain ⟨⟨next, ok⟩, buf'⟩ := r
      exact ⟨next, ok, buf', by simp only [hnc, hout, LeadinTheory.result_bind_ok]⟩
    | done s' =>
      exact ⟨#[], false, s'.1,
        by simp only [hnc, hout, LeadinTheory.result_bind_ok]⟩

theorem next_utf8_prefix_total_all_ff : ∀ (prefix_ : OdinString) (buf : OdinSlice U8),
    (prefix_.size : Int) ≤ i64MaxInt → (buf.size : Int) ≤ i64MaxInt →
    allFF prefix_ →
    ∃ buf', next_utf8_prefix prefix_ buf = .ok (((#[] : OdinString), false), buf') := by
  intro prefix_ buf hpsz hbsz hall
  by_cases hev : prefix_.size = 0 ∨ prefix_.size > buf.size
  · exact ⟨buf, (next_utf8_prefix_cases prefix_ buf hpsz hbsz).1 hev⟩
  · have hle : prefix_.size ≤ buf.size := by omega
    obtain ⟨out, hout, -⟩ := next_range_forward prefix_ hpsz prefix_.size
      (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false)
      (next_initial_i_int hpsz) (Nat.le_refl _) hle
    have hnc := (next_utf8_prefix_cases prefix_ buf hpsz hbsz).2 hev
    obtain ⟨hretH, -⟩ := next_range_ret_spec prefix_ hpsz prefix_.size
      (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false) out hout
      (next_initial_i_int hpsz) (Nat.le_refl _) hle
    cases out with
    | ret r =>
      obtain ⟨⟨nextStr, okv⟩, buf'⟩ := r
      obtain ⟨-, m, hm, buf2, -, -, -, hm255, -, -⟩ := hretH nextStr okv buf' rfl
      exfalso
      have h255eq : prefix_[m]'hm = (255 : U8) := hall m hm
      simp [h255eq] at hm255
    | done s' =>
      exact ⟨s'.1, by simp only [hnc, hout, LeadinTheory.result_bind_ok]⟩

theorem next_utf8_prefix_total_strict_upper_bound : ∀ (prefix_ : OdinString)
    (buf : OdinSlice U8) (next : OdinString) (buf' : OdinSlice U8),
    (prefix_.size : Int) ≤ i64MaxInt → (buf.size : Int) ≤ i64MaxInt →
    next_utf8_prefix prefix_ buf = .ok ((next, true), buf') →
    (0 < next.size ∧ next.size ≤ prefix_.size) ∧
    odinStringCompare prefix_ next = (-1 : I64) ∧
    (∀ s, isBytePrefix prefix_ s → odinStringCompare s next = (-1 : I64)) := by
  intro prefix_ buf next buf' hpsz hbsz h
  have hcases := next_utf8_prefix_cases prefix_ buf hpsz hbsz
  by_cases hev : prefix_.size = 0 ∨ prefix_.size > buf.size
  · rw [hcases.1 hev] at h
    have hinj := Result.ok.inj h
    have h2 : false = true := congrArg (fun z => z.1.2) hinj
    cases h2
  · rw [hcases.2 hev] at h
    cases hw : rangeLoopDownNat ((prefix_.size : Int) - 1) prefix_.size
        (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false)
        (fun (_idx : I64) (__bst_8 : ((OdinSlice U8) × I64 × OdinString × OdinBool)) => do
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
      return LoopStep.cont (buf, i, next, ok)) with
    | ub m =>
      rw [hw, result_bind_ub] at h
      cases h
    | ok out =>
      have hle : prefix_.size ≤ buf.size := by omega
      obtain ⟨hretH, hdoneH⟩ := next_range_ret_spec prefix_ hpsz prefix_.size
        (buf, Int64.ofInt (prefix_.size : Int) - 1, (#[] : OdinString), false)
        out hw (next_initial_i_int hpsz) (Nat.le_refl _) hle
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

end TinyQueryVerified.Stage6.TotalFoldProof
