import LeadinTrusted.Semantics
import TinyQueryVerified.Stage30AmbiCaptured

open LeadinTrusted
open TinyQueryVerified.Stage30AmbiCaptured

namespace TinyQueryVerified.Stage30AmbiSpec

/-- Saturating addition on non-negative integers in `[0, i64MaxInt]`. -/
def satAddInt (a b : Int) : Int :=
  if a + b > i64MaxInt then i64MaxInt else a + b

/-- Saturating multiplication on non-negative integers in `[0, i64MaxInt]`. -/
def satMulInt (a b : Int) : Int :=
  if a * b > i64MaxInt then i64MaxInt else a * b

/-- Finiteness predicate (non-NaN and non-Inf) matching `math.is_nan`/`math.is_inf` in `ambi.odin`. -/
def finiteFloat (x : OdinFloat64) : Bool :=
  !(odinFloatIsNaN x) && !(odinFloatIsInf x (0 : I64))

/-- Single weight validity predicate in `ambi.odin:verify_cover_cert`. -/
def validWeight (x : OdinFloat64) : Bool :=
  !(odinFloatIsNaN x) && !(odinFloatIsInf x (0 : I64)) && !(x < (0.0 : OdinFloat64))

/-- Vertex `v` is covered by edge incidence bitmask `mask`. -/
def maskCoversVertex (mask : U32) (v : Nat) : Bool :=
  (mask &&& ((1 : U32) <<< UInt32.ofNat v)) != (0 : U32)

/-- Per-vertex float accumulation over edges `0 ..< k`, matching the exact
left-to-right edge-loop addition order of `verify_cover_cert`. -/
def coverSumVertex (w : OdinSlice OdinFloat64) (inc_mask : OdinSlice U32) (v : Nat) :
    Nat → OdinFloat64
  | 0 => (0.0 : OdinFloat64)
  | k + 1 =>
    let prev := coverSumVertex w inc_mask v k
    if hk : k < w.size ∧ k < inc_mask.size then
      if maskCoversVertex (inc_mask[k]'hk.2) v then prev + (w[k]'hk.1) else prev
    else prev

/-- Accumulate one edge `e` across vertices `0 ..< rem` into `cov`. -/
def coverAddEdgeAux (we : OdinFloat64) (mask : U32) (v : Nat) (cov : Vector OdinFloat64 16) :
    Nat → Vector OdinFloat64 16
  | 0 => cov
  | rem + 1 =>
    let cov' :=
      if hv : v < 16 then
        if maskCoversVertex mask v then
          cov.set v ((cov[v]'hv) + we) hv
        else cov
      else cov
    coverAddEdgeAux we mask (v + 1) cov' rem

/-- Exact edge-validation & coverage-accumulation pass of `verify_cover_cert`. -/
def coverEdgeLoop (w : OdinSlice OdinFloat64) (inc_mask : OdinSlice U32) (nv : Nat)
    (e : Nat) (cov : Vector OdinFloat64 16) : Nat → Option (Vector OdinFloat64 16)
  | 0 => some cov
  | rem + 1 =>
    if he : e < w.size ∧ e < inc_mask.size then
      let we := w[e]'he.1
      if !validWeight we then none
      else
        let cov' := coverAddEdgeAux we (inc_mask[e]'he.2) 0 cov nv
        coverEdgeLoop w inc_mask nv (e + 1) cov' rem
    else none

/-- Exact vertex-validation pass of `verify_cover_cert`. -/
def coverCheckLoop (dw : OdinSlice OdinFloat64) (cov : Vector OdinFloat64 16) (v : Nat) :
    Nat → Bool
  | 0 => true
  | rem + 1 =>
    if hv : v < dw.size ∧ v < 16 then
      let dv := dw[v]'hv.1
      if !validWeight dv then false
      else
        let cv := cov[v]'hv.2
        let tot := cv + dv
        if !finiteFloat cv || !finiteFloat tot || tot < (1.0 : OdinFloat64) then false
        else coverCheckLoop dw cov (v + 1) rem
    else false

/-- Exact functional specification of `ambi.odin:verify_cover_cert`. -/
def verifyCoverCertSpec (w dw : OdinSlice OdinFloat64) (inc_mask : OdinSlice U32)
    (nv m : I64) : Bool :=
  if nv.toInt ≤ 0 ∨ nv.toInt > 16 ∨ m.toInt ≤ 0 ∨
     (w.size : Int) < m.toInt ∨ (dw.size : Int) < nv.toInt ∨ (inc_mask.size : Int) < m.toInt then
    false
  else
    match coverEdgeLoop w inc_mask nv.toInt.toNat 0 (Vector.replicate 16 (0.0 : OdinFloat64)) m.toInt.toNat with
    | none => false
    | some cov => coverCheckLoop dw cov 0 nv.toInt.toNat

/-- Non-negativity invariant for all degeneracy moments in `Ambi_Edge_Profile`. -/
def NonNegAmbiProfile (ap : Ambi_Edge_Profile) : Prop :=
  0 ≤ ap.s20.toInt ∧ 0 ≤ ap.s11.toInt ∧ 0 ≤ ap.s02.toInt ∧
  0 ≤ ap.s20_f.toInt ∧ 0 ≤ ap.s02_f.toInt ∧ 0 ≤ ap.c2_sum.toInt ∧
  0 ≤ ap.s30.toInt ∧ 0 ≤ ap.s21.toInt ∧ 0 ≤ ap.s12.toInt ∧ 0 ≤ ap.s03.toInt ∧
  0 ≤ ap.s30_f.toInt ∧ 0 ≤ ap.s21_f.toInt ∧ 0 ≤ ap.s12_f.toInt ∧ 0 ≤ ap.s03_f.toInt ∧
  0 ≤ ap.c3_sum.toInt ∧
  (∀ (p q r : Nat) (hp : p < 2) (hq : q < 2) (hr : r < 2),
    0 ≤ (((ap.c4_sub1[p]'hp)[q]'hq)[r]'hr).toInt) ∧
  (∀ (p q s2 s3 : Nat) (hp : p < 2) (hq : q < 2) (hs2 : s2 < 2) (hs3 : s3 < 2),
    0 ≤ ((((ap.c4_case2[p]'hp)[q]'hq)[s2]'hs2)[s3]'hs3).toInt) ∧
  (∀ (r1 r2 : Nat) (h1 : r1 < 4) (h2 : r2 < 4),
    0 ≤ ((ap.tri_pair[r1]'h1)[r2]'h2).toInt) ∧
  (∀ (p q : Nat) (hp : p < 2) (hq : q < 2),
    0 ≤ ((ap.dup_d[p]'hp)[q]'hq).toInt) ∧
  (∀ (p q t : Nat) (hp : p < 2) (hq : q < 2) (ht : t < 2),
    0 ≤ (((ap.dup_u[p]'hp)[q]'hq)[t]'ht).toInt)

/-- Pointwise dominance relation between two `Ambi_Edge_Profile`s with the same flags & `pmax`. -/
def AmbiProfileLe (a b : Ambi_Edge_Profile) : Prop :=
  a.has_self_loops = b.has_self_loops ∧
  a.is_antisym = b.is_antisym ∧
  a.pmax = b.pmax ∧
  a.s20.toInt ≤ b.s20.toInt ∧ a.s11.toInt ≤ b.s11.toInt ∧ a.s02.toInt ≤ b.s02.toInt ∧
  a.s20_f.toInt ≤ b.s20_f.toInt ∧ a.s02_f.toInt ≤ b.s02_f.toInt ∧ a.c2_sum.toInt ≤ b.c2_sum.toInt ∧
  a.s30.toInt ≤ b.s30.toInt ∧ a.s21.toInt ≤ b.s21.toInt ∧ a.s12.toInt ≤ b.s12.toInt ∧ a.s03.toInt ≤ b.s03.toInt ∧
  a.s30_f.toInt ≤ b.s30_f.toInt ∧ a.s21_f.toInt ≤ b.s21_f.toInt ∧ a.s12_f.toInt ≤ b.s12_f.toInt ∧ a.s03_f.toInt ≤ b.s03_f.toInt ∧
  a.c3_sum.toInt ≤ b.c3_sum.toInt ∧
  (∀ (p q r : Nat) (hp : p < 2) (hq : q < 2) (hr : r < 2),
    (((a.c4_sub1[p]'hp)[q]'hq)[r]'hr).toInt ≤ (((b.c4_sub1[p]'hp)[q]'hq)[r]'hr).toInt) ∧
  (∀ (p q s2 s3 : Nat) (hp : p < 2) (hq : q < 2) (hs2 : s2 < 2) (hs3 : s3 < 2),
    ((((a.c4_case2[p]'hp)[q]'hq)[s2]'hs2)[s3]'hs3).toInt ≤ ((((b.c4_case2[p]'hp)[q]'hq)[s2]'hs2)[s3]'hs3).toInt) ∧
  (∀ (p q : Nat) (hp : p < 2) (hq : q < 2),
    ((a.dup_d[p]'hp)[q]'hq).toInt ≤ ((b.dup_d[p]'hp)[q]'hq).toInt) ∧
  (∀ (p q t : Nat) (hp : p < 2) (hq : q < 2) (ht : t < 2),
    (((a.dup_u[p]'hp)[q]'hq)[t]'ht).toInt ≤ (((b.dup_u[p]'hp)[q]'hq)[t]'ht).toInt)

/-- Exact specification of `ambi.odin:ambi_quad_moment`. -/
def quadMomentSpec (ap : Ambi_Edge_Profile) (ov iv : I64) : I64 :=
  if ov == 2 && iv == 0 then (if !ap.has_self_loops then ap.s20_f else ap.s20)
  else if ov == 1 && iv == 1 then ap.s11
  else if ov == 0 && iv == 2 then (if !ap.has_self_loops then ap.s02_f else ap.s02)
  else Int64.ofInt i64MaxInt

/-- Exact specification of `ambi.odin:ambi_cubic_moment`. -/
def cubicMomentSpec (ap : Ambi_Edge_Profile) (ov iv : I64) : I64 :=
  if ov == 3 && iv == 0 then (if !ap.has_self_loops then ap.s30_f else ap.s30)
  else if ov == 2 && iv == 1 then (if !ap.has_self_loops then ap.s21_f else ap.s21)
  else if ov == 1 && iv == 2 then (if !ap.has_self_loops then ap.s12_f else ap.s12)
  else if ov == 0 && iv == 3 then (if !ap.has_self_loops then ap.s03_f else ap.s03)
  else Int64.ofInt i64MaxInt

/-- Effective pair-multiplicity factor `max(pmax, 1)` as `Int`. -/
def effPmax (ap : Ambi_Edge_Profile) : Int :=
  max ap.pmax.toInt 1

/-- 3-element descending sorting network `(0,1), (1,2), (0,1)` matching `ambi_k4_bound`. -/
def sort3Desc (x y z : Int) : Int × Int × Int :=
  let (a0, a1) := if x < y then (y, x) else (x, y)
  let (b1, b2) := if a1 < z then (z, a1) else (a1, z)
  let (c0, c1) := if a0 < b1 then (b1, a0) else (a0, b1)
  (c0, c1, b2)

/-- One K4 vertex-role 3-edge telescoping peeling excess term. -/
def k4RoleExc (pm pm2 pm3 x y z : Int) : Int :=
  let (r0, r1, r2) := sort3Desc x y z
  satAddInt (satMulInt pm r0) (satAddInt (satMulInt pm2 r1) (satMulInt pm3 r2))

/-- Exact total pair-multiplicity peeling excess across all 4 K4 vertex roles (`a = 0..3`). -/
def k4DupExcSpec (ap : Ambi_Edge_Profile) : Int :=
  let pm := effPmax ap
  let pm2 := satMulInt pm pm
  let pm3 := satMulInt pm2 pm
  let u110 := (((ap.dup_u[1]'(by omega))[1]'(by omega))[0]'(by omega)).toInt
  let u010 := (((ap.dup_u[0]'(by omega))[1]'(by omega))[0]'(by omega)).toInt
  let u111 := (((ap.dup_u[1]'(by omega))[1]'(by omega))[1]'(by omega)).toInt
  let u000 := (((ap.dup_u[0]'(by omega))[0]'(by omega))[0]'(by omega)).toInt
  let u011 := (((ap.dup_u[0]'(by omega))[1]'(by omega))[1]'(by omega)).toInt
  let u001 := (((ap.dup_u[0]'(by omega))[0]'(by omega))[1]'(by omega)).toInt
  let e0 := satAddInt 0 (k4RoleExc pm pm2 pm3 u110 u110 u110)
  let e1 := satAddInt e0 (k4RoleExc pm pm2 pm3 u010 u010 u111)
  let e2 := satAddInt e1 (k4RoleExc pm pm2 pm3 u000 u011 u011)
  satAddInt e2 (k4RoleExc pm pm2 pm3 u001 u001 u001)

/-- Exact integer-level specification of `ambi.odin:ambi_triangle_bound` on non-negative profiles
(including pair-multiplicity peeling for `pmax > 1` on directed 3-cycles and feed-forward triangles). -/
def ambiTriangleBoundSpec (ap : Ambi_Edge_Profile) (out_deg : Vector I64 3) : Int :=
  let d0 := out_deg[0]
  let d1 := out_deg[1]
  let d2 := out_deg[2]
  if d0.toInt < 0 ∨ d0.toInt > 2 ∨ d1.toInt < 0 ∨ d1.toInt > 2 ∨ d2.toInt < 0 ∨ d2.toInt > 2 ∨
     d0.toInt + d1.toInt + d2.toInt ≠ 3 then
    i64MaxInt
  else
    let q0 := (quadMomentSpec ap d0 (2 - d0)).toInt
    let q1 := (quadMomentSpec ap d1 (2 - d1)).toInt
    let q2 := (quadMomentSpec ap d2 (2 - d2)).toInt
    let sum := satAddInt (satAddInt q0 q1) q2
    let pm := effPmax ap
    let baseCap := satMulInt pm sum
    let has0 := d0 == 0 || d1 == 0 || d2 == 0
    let has1 := d0 == 1 || d1 == 1 || d2 == 1
    let has2 := d0 == 2 || d1 == 2 || d2 == 2
    let isDir := d0 == 1 && d1 == 1 && d2 == 1
    let isFF := has0 && has1 && has2
    let cap1 :=
      if ap.pmax.toInt > 1 then
        if isDir then
          min baseCap (satAddInt sum (satMulInt pm (satMulInt 3 ((ap.dup_d[1]'(by omega))[0]'(by omega)).toInt)))
        else if isFF then
          let exc := satAddInt ((ap.dup_d[1]'(by omega))[1]'(by omega)).toInt
            (satAddInt ((ap.dup_d[0]'(by omega))[1]'(by omega)).toInt
                       ((ap.dup_d[0]'(by omega))[0]'(by omega)).toInt)
          min baseCap (satAddInt sum (satMulInt pm exc))
        else baseCap
      else baseCap
    if ap.pmax == 1 && ap.is_antisym && isFF then
      min ap.c2_sum.toInt cap1
    else cap1

/-- Exact integer-level specification of `ambi.odin:ambi_k4_bound` on non-negative profiles
(including 3-edge telescoping pair-multiplicity peeling for `pmax > 1` on strict K4 tournaments). -/
def ambiK4BoundSpec (ap : Ambi_Edge_Profile) (out_deg : Vector I64 4) : Int :=
  let d0 := out_deg[0]
  let d1 := out_deg[1]
  let d2 := out_deg[2]
  let d3 := out_deg[3]
  if d0.toInt < 0 ∨ d0.toInt > 3 ∨ d1.toInt < 0 ∨ d1.toInt > 3 ∨
     d2.toInt < 0 ∨ d2.toInt > 3 ∨ d3.toInt < 0 ∨ d3.toInt > 3 ∨
     d0.toInt + d1.toInt + d2.toInt + d3.toInt ≠ 6 then
    i64MaxInt
  else
    let c0 := (cubicMomentSpec ap d0 (3 - d0)).toInt
    let c1 := (cubicMomentSpec ap d1 (3 - d1)).toInt
    let c2 := (cubicMomentSpec ap d2 (3 - d2)).toInt
    let c3 := (cubicMomentSpec ap d3 (3 - d3)).toInt
    let sum := satAddInt (satAddInt (satAddInt c0 c1) c2) c3
    let pm := effPmax ap
    let pm2 := satMulInt pm pm
    let pm3 := satMulInt pm2 pm
    let baseCap := satMulInt pm3 sum
    let has0 := d0 == 0 || d1 == 0 || d2 == 0 || d3 == 0
    let has1 := d0 == 1 || d1 == 1 || d2 == 1 || d3 == 1
    let has2 := d0 == 2 || d1 == 2 || d2 == 2 || d3 == 2
    let has3 := d0 == 3 || d1 == 3 || d2 == 3 || d3 == 3
    let isStrict := has0 && has1 && has2 && has3
    let cap1 :=
      if ap.pmax.toInt > 1 ∧ isStrict = true then
        min baseCap (satAddInt sum (k4DupExcSpec ap))
      else baseCap
    if ap.pmax == 1 && ap.is_antisym && isStrict then
      min ap.c3_sum.toInt cap1
    else cap1

/-- Every entry of a 4-cycle direction vector `s` is a valid binary direction (`0` = OUT, `1` = IN). -/
def ValidDirVec (s : Vector I64 4) : Prop :=
  (s[0] = 0 ∨ s[0] = 1) ∧ (s[1] = 0 ∨ s[1] = 1) ∧ (s[2] = 0 ∨ s[2] = 1) ∧ (s[3] = 0 ∨ s[3] = 1)

/-- Convert a valid direction `I64` (`0` or `1`) to `Nat` in `{0, 1}`. -/
def dirBit (x : I64) : Nat := if x == 0 then 0 else 1

/-- Complement of a binary direction bit (`0 ↦ 1`, `1 ↦ 0`). -/
def flipBit (b : Nat) : Nat := 1 - b

/-- Safe 3D lookup into `ap.c4_sub1` at binary indices. -/
def c4Sub1At (ap : Ambi_Edge_Profile) (p q r : Nat) : Int :=
  if hp : p < 2 then
    if hq : q < 2 then
      if hr : r < 2 then (((ap.c4_sub1[p]'hp)[q]'hq)[r]'hr).toInt
      else 0
    else 0
  else 0

/-- Safe 4D lookup into `ap.c4_case2` at binary indices. -/
def c4Case2At (ap : Ambi_Edge_Profile) (p q s2 s3 : Nat) : Int :=
  if hp : p < 2 then
    if hq : q < 2 then
      if hs2 : s2 < 2 then
        if hs3 : s3 < 2 then ((((ap.c4_case2[p]'hp)[q]'hq)[s2]'hs2)[s3]'hs3).toInt
        else 0
      else 0
    else 0
  else 0

/-- Exact integer-level specification of `ambi.odin:ambi_c4_rot_bound` on binary `s`. -/
def ambiC4RotBoundSpec (ap : Ambi_Edge_Profile) (s0 s1 s2 s3 : I64) : Int :=
  let b0 := dirBit s0
  let b1 := dirBit s1
  let b2 := dirBit s2
  let b3 := dirBit s3
  let p1 := flipBit b0
  let q1 := flipBit b3
  let p4 := b3
  let q4 := b0
  let r3 := flipBit b2
  let r2 := flipBit b1
  let sub1a := c4Sub1At ap p1 q1 b1
  let sub1b := c4Sub1At ap p4 q4 r3
  let c2_b  := c4Case2At ap p1 q1 b1 b2
  let c2_d  := c4Case2At ap p4 q4 r3 r2
  satAddInt (satAddInt sub1a sub1b) (min c2_b c2_d)

/-- Exact integer-level specification of `ambi.odin:ambi_c4_bound` on binary `s`. -/
def ambiC4BoundSpec (ap : Ambi_Edge_Profile) (s : Vector I64 4) : Int :=
  let r0 := ambiC4RotBoundSpec ap s[0] s[1] s[2] s[3]
  let r1 := ambiC4RotBoundSpec ap s[1] s[2] s[3] s[0]
  let r2 := ambiC4RotBoundSpec ap s[2] s[3] s[0] s[1]
  let r3 := ambiC4RotBoundSpec ap s[3] s[0] s[1] s[2]
  satAddInt (satAddInt (satAddInt r0 r1) r2) r3

/-- Exact specification of `ambi.odin:ambi_tri_pair_bound`. -/
def ambiTriPairBoundSpec (ap : Option Ambi_Edge_Profile) (r1 r2 : I64) : I64 :=
  match ap with
  | none => Int64.ofInt i64MaxInt
  | some p =>
    if h1 : 0 ≤ r1.toInt ∧ r1.toInt < 4 then
      if h2 : 0 ≤ r2.toInt ∧ r2.toInt < 4 then
        (p.tri_pair[r1.toInt.toNat]'(by omega))[r2.toInt.toNat]'(by omega)
      else Int64.ofInt i64MaxInt
    else Int64.ofInt i64MaxInt

/-- Cyclic left-shift of a 4-edge direction vector `[s0, s1, s2, s3] ↦ [s1, s2, s3, s0]`. -/
def rotDirVec4 (s : Vector I64 4) : Vector I64 4 :=
  #v[s[1], s[2], s[3], s[0]]

/-- Witness profile for invalid degree-sum / invalid chord orientation bug proofs. -/
def bugWitnessProfile : Ambi_Edge_Profile :=
  { pmax := 1, has_self_loops := false, is_antisym := false,
    s20_f := 100, s11 := 50, s02_f := 0,
    s30_f := 100, s21_f := 100, s12_f := 100, s03_f := 0 }

end TinyQueryVerified.Stage30AmbiSpec
