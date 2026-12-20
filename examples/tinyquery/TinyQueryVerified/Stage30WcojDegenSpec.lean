import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import TinyQueryVerified.Stage30WcojDegenCaptured

/-!
# Stage 30 / Stage 31 Track 3 Specification — `uop/extras/wcoj_degen.odin`

Formal post-fix specifications for:
1. Captured pure sequential procedures in patched `wcoj_degen.odin`:
   - `degen_chk_add` & `degen_chk_mul` (checked `i64` arithmetic with sticky overflow flag)
   - `degen_cols_match` (`[]i64` column equality: length check before `raw_data` fast path + `slice.equal`, fixing W1)
   - `degen_extract_self_join` (self-join pattern extractor returning `Degen_Self_Join` by value, guarding empty `atoms` and short `cols`, eliminating W2/W3/W4a/W4b)
2. Mathematical reference semantics & post-fix overflow soundness for the parallel Chiba–Nishizeki
   counting kernels (`build_degen_graph`, `try_degen_self_join_count`, `degen_count_winged_c4`,
   `free_join_degen_triangle_faq`):
   - Degeneracy-oriented triangle counting (directed 3-cycle & transitive FF, with self-loops)
   - Degree-2 triangle-wing absorption & max-anchored 2-hop wedge weighted 4-cycle counting
   - Transitive `K4` 24-permutation factorization
   - Checked per-worker reduction certificate (W5)
   - Saturating counting semiring homomorphism `min (·) i64MaxNat` (W6)
   - `build_degen_graph` signed `i32` bound invariant `m ≤ i32Max / 2` (W7)
-/

namespace TinyQueryVerified.Stage30WcojDegenSpec

open LeadinTrusted
open TinyQueryVerified.Stage30WcojDegenCaptured

-- ============================================================
-- 1. Separation-heap validity helpers
-- ============================================================

/-- Live writable single-byte boolean cell at `p` in `h`. -/
def validBoolPtr (h : SepHeap) (p : Ptr) : Prop :=
  0 ≤ p.offset.toInt ∧
  p.offset.toInt + 1 ≤ i64MaxInt ∧
  ∃ blk, h p.alloc = some blk ∧
    p.offset.toInt + 1 ≤ (blk.size : Int)

/-- Valid live `[]i64` slice `(p, n)` in `h` with no 64-bit byte-offset overflow. -/
def validI64Slice (h : SepHeap) (p : Ptr) (n : I64) : Prop :=
  0 ≤ n.toInt ∧
  0 ≤ p.offset.toInt ∧
  p.offset.toInt + n.toInt * 8 ≤ i64MaxInt ∧
  ∃ blk, h p.alloc = some blk ∧
    p.offset.toInt + n.toInt * 8 ≤ (blk.size : Int)

/-- Valid nullable `[]i64` slice `(optPtr, n)` in `h`: either `nil` with length 0,
or a live backing block covering `n` little-endian `i64` elements. -/
def validOptI64Slice (h : SepHeap) (s : Option Ptr × I64) : Prop :=
  match s.1 with
  | none => s.2.toInt = 0
  | some p => validI64Slice h p s.2

-- ============================================================
-- 2. Finite-sum helpers (pure Nat / Int, zero Mathlib)
-- ============================================================

/-- `∑_{i=0}^{n-1} f i` over `Nat`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

/-- `∑_{i=0}^{n-1} f i` over `Int`. -/
def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

/-- Safe lookup `ed[x][y]` in `Vector (Vector I8 8) 8` (returns `0` if out of range). -/
def edgeDirAt (ed : Vector (Vector I8 8) 8) (x y : Nat) : I8 :=
  if hx : x < 8 then
    if hy : y < 8 then (ed[x]'hx)[y]'hy else (0 : I8)
  else (0 : I8)

/-- Safe lookup `deg[v]` in `Vector I64 8` (returns `0` if out of range). -/
def degAt (deg : Vector I64 8) (v : Nat) : I64 :=
  if hv : v < 8 then deg[v]'hv else (0 : I64)

/-- Indicator `1` if `ed[x][y] ≠ 0`, else `0`. -/
def edgePresent (ed : Vector (Vector I8 8) 8) (x y : Nat) : Nat :=
  if edgeDirAt ed x y != (0 : I8) then 1 else 0

/-- Indicator `1` if `ed[x][y] == 1`, else `0`. -/
def edgeOut (ed : Vector (Vector I8 8) 8) (x y : Nat) : Nat :=
  if edgeDirAt ed x y == (1 : I8) then 1 else 0

-- ============================================================
-- 3. `degen_extract_self_join` contracts (post-fix W2/W3/W4)
-- ============================================================

/-- Minimal well-formed precondition for patched `degen_extract_self_join`:
slice lengths fit in `i64` and every atom's column slices are valid in `h`.
NO assumptions are needed on `n_vars`, non-empty `atoms`, `len(cols[k]) ≥ n_rows`,
output buffer aliasing, or pre-zeroed output buffers! -/
def extractPrecond (h : SepHeap) (atoms : OdinSlice Free_Join_Atom) : Prop :=
  (atoms.size : Int) ≤ i64MaxInt ∧
  ∀ (i : Nat) (hi : i < atoms.size),
    let a := atoms[i]
    (a.vars.size : Int) ≤ i64MaxInt ∧
    (a.cols.size : Int) ≤ i64MaxInt ∧
    ∀ (j : Nat) (hj : j < a.cols.size),
      validOptI64Slice h a.cols[j]

/-- Graph-theoretic postcondition guaranteed by `degen_extract_self_join` whenever `ok = true`:
anti-symmetric oriented simple graph on `0..<n_vars` stored by value in `sj : Degen_Self_Join`,
with exact per-vertex `tot_deg`/`out_deg`, handshaking (`∑ tot_deg = 2 * |E|`),
out-degree conservation (`∑ out_deg = |E|`), and simple-graph edge bound `|E| ≤ 28 = C(8, 2)`. -/
def extractGraphPost (n_vars n_edges : Nat) (sj : Degen_Self_Join) : Prop :=
  (∀ (x y : Nat) (hx : x < 8) (hy : y < 8),
    let d := (sj.edge_dir[x]'hx)[y]'hy
    (d = (0 : I8) ∨ d = (1 : I8) ∨ d = (-1 : I8)) ∧
    (sj.edge_dir[y]'hy)[x]'hx = -d ∧
    (x = y → d = (0 : I8)) ∧
    ((x ≥ n_vars ∨ y ≥ n_vars) → d = (0 : I8))) ∧
  (∀ (v : Nat) (hv : v < 8),
    let td := sumNat 8 (fun u => edgePresent sj.edge_dir v u)
    let od := sumNat 8 (fun u => edgeOut sj.edge_dir v u)
    sj.tot_deg[v]'hv = Int64.ofInt (td : Int) ∧
    sj.out_deg[v]'hv = Int64.ofInt (od : Int) ∧
    od ≤ td ∧
    (v < n_vars → td < n_vars) ∧
    (v ≥ n_vars → td = 0)) ∧
  sumNat 8 (fun v => sumNat 8 (fun u => edgeOut sj.edge_dir v u)) = n_edges ∧
  sumNat 8 (fun v => sumNat 8 (fun u => edgePresent sj.edge_dir v u)) = 2 * n_edges ∧
  n_edges ≤ 28

-- ============================================================
-- 4. Mathematical models of Chiba–Nishizeki, Winged-C4 & K4 kernels
-- ============================================================

/-- Exact SQL bag homomorphism count of directed 3-cycle `x -> y -> z -> x`. -/
def exactTriDir (n : Nat) (f : Nat → Nat → Nat) : Nat :=
  sumNat n fun x => sumNat n fun y => sumNat n fun z => f x y * f y z * f z x

/-- Exact SQL bag homomorphism count of transitive (FF) triangle `x -> y, x -> z, y -> z`. -/
def exactTriFF (n : Nat) (f : Nat → Nat → Nat) : Nat :=
  sumNat n fun x => sumNat n fun y => sumNat n fun z => f x y * f x z * f y z

/-- Chiba–Nishizeki upward-oriented directed 3-cycle counter (`wcoj_degen.odin`):
self-loop triples `(a,a,a)` + 2-vertex self-loop pairs `(a < b)` + 3-vertex triples `(a < b < c)`. -/
def degenTriDir (n : Nat) (f : Nat → Nat → Nat) : Nat :=
  sumNat n fun a =>
    let sa := f a a
    sa * sa * sa +
    (sumNat n fun b =>
      if a < b then
        let sb := f b b
        3 * sa * f a b * f b a + 3 * sb * f a b * f b a
      else 0) +
    (sumNat n fun b =>
      if a < b then
        sumNat n fun c =>
          if b < c then
            3 * (f a b * f b c * f c a + f b a * f c b * f a c)
          else 0
      else 0)

/-- Chiba–Nishizeki upward-oriented transitive (FF) triangle counter (`wcoj_degen.odin`). -/
def degenTriFF (n : Nat) (f : Nat → Nat → Nat) : Nat :=
  sumNat n fun a =>
    let sa := f a a
    sa * sa * sa +
    (sumNat n fun b =>
      if a < b then
        let sb := f b b
        let fab := f a b
        let fba := f b a
        sa * (fab * fab + fab * fba + fba * fba) +
        sb * (fba * fba + fba * fab + fab * fab)
      else 0) +
    (sumNat n fun b =>
      if a < b then
        sumNat n fun c =>
          if b < c then
            let fab := f a b; let fba := f b a
            let fac := f a c; let fca := f c a
            let fbc := f b c; let fcb := f c b
            fab * fac * (fbc + fcb) +
            fba * fbc * (fac + fca) +
            fca * fcb * (fab + fba)
          else 0
      else 0)

/-- Directed edge lookup with orientation flag `dir = false` (`u -> v`) or `true` (`v -> u`). -/
def dirEdge (f : Nat → Nat → Nat) (dir : Bool) (u v : Nat) : Nat :=
  if dir then f v u else f u v

/-- Single degree-2 wing triangle weight `T_w(u, v)` absorbed onto directed edge `(u, v)`. -/
def wingWeight (n : Nat) (f : Nat → Nat → Nat) (d0 d1 : Bool) (u v : Nat) : Nat :=
  sumNat n fun w => dirEdge f d0 u w * dirEdge f d1 v w

/-- Exact SQL bag count of a weighted 4-cycle `(v0, v1, v2, v3)` with edge weights `W0..W3`. -/
def exactWeightedC4 (n : Nat) (W0 W1 W2 W3 : Nat → Nat → Nat) : Nat :=
  sumNat n fun v0 => sumNat n fun v1 => sumNat n fun v2 => sumNat n fun v3 =>
    W0 v0 v1 * W1 v1 v2 * W2 v2 v3 * W3 v3 v0

/-- Max-anchored 2-hop wedge weighted 4-cycle counter:
for each anchor `a`, counts unique-maximum `c < a` wedges (`r = 0..3`) plus opposite-vertex
coincidences (`v0 = v2 = a` and `v1 = v3 = a`). -/
def degenWeightedC4 (n : Nat) (W0 W1 W2 W3 : Nat → Nat → Nat) : Nat :=
  sumNat n fun a =>
    let uniqueMax :=
      sumNat a fun c =>
        (sumNat a fun b => W0 a b * W1 b c) * (sumNat a fun d => W3 d a * W2 c d) +
        (sumNat a fun b => W1 a b * W2 b c) * (sumNat a fun d => W0 d a * W3 c d) +
        (sumNat a fun b => W2 a b * W3 b c) * (sumNat a fun d => W1 d a * W0 c d) +
        (sumNat a fun b => W3 a b * W0 b c) * (sumNat a fun d => W2 d a * W1 c d)
    let opp02 := (sumNat a fun b => W0 a b * W1 b a) * (sumNat a fun d => W2 a d * W3 d a)
    let opp13 := (sumNat a fun b => W1 a b * W2 b a) * (sumNat a fun d => W3 a d * W0 d a)
    uniqueMax + opp02 + opp13

/-- Exact SQL bag count of a House query (4-cycle with one degree-2 triangle wing `w` on edge `(v0, v1)`). -/
def exactHouse (n : Nat) (f : Nat → Nat → Nat) (s0 s1 s2 s3 d0 d1 : Bool) : Nat :=
  sumNat n fun v0 => sumNat n fun v1 => sumNat n fun v2 => sumNat n fun v3 => sumNat n fun w =>
    dirEdge f s0 v0 v1 * dirEdge f s1 v1 v2 * dirEdge f s2 v2 v3 * dirEdge f s3 v3 v0 *
    dirEdge f d0 v0 w * dirEdge f d1 v1 w

/-- All 24 permutations of `{0, 1, 2, 3}` (for exact transitive `K4` count). -/
def perms4 : List (Nat × Nat × Nat × Nat) :=
  [ (0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
    (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
    (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
    (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0) ]

/-- Direct sum over all 24 permutations for transitive `K4` on 4x4 multiplicity matrix `M`. -/
def exactK4Matrix (M : Nat → Nat → Nat) : Nat :=
  (perms4.map fun (x0, x1, x2, x3) =>
    M x0 x1 * M x0 x2 * M x0 x3 * M x1 x2 * M x1 x3 * M x2 x3).foldl (· + ·) 0

/-- Factored `K4` formula:
`∑_{x0} (∏_{y≠x0} M x0 y) * ∑_{x1≠x0} M x1 z0 * M x1 z1 * (M z0 z1 + M z1 z0)`. -/
def factoredK4Matrix (M : Nat → Nat → Nat) : Nat :=
  sumNat 4 fun x0 =>
    let p0 :=
      (if 0 ≠ x0 then M x0 0 else 1) *
      (if 1 ≠ x0 then M x0 1 else 1) *
      (if 2 ≠ x0 then M x0 2 else 1) *
      (if 3 ≠ x0 then M x0 3 else 1)
    let s1 := sumNat 4 fun x1 =>
      if x1 = x0 then 0
      else
        let rem := ([0, 1, 2, 3].filter fun z => z ≠ x0 && z ≠ x1)
        match rem with
        | [z0, z1] => M x1 z0 * M x1 z1 * (M z0 z1 + M z1 z0)
        | _ => 0
    p0 * s1

-- ============================================================
-- 5. Post-fix overflow models (W5, W6, W7) & concrete witness
-- ============================================================

/-- Checked non-negative `i64` fold matching `free_join_degen_triangle_faq`'s post-parallel
`part_tot` reduction via `degen_chk_add`. Returns `(tot_cnt, overflowed)`. -/
def checkedSumPartTot : List I64 → I64 × Bool
  | [] => ((0 : I64), false)
  | x :: xs =>
    let (acc, ov) := checkedSumPartTot xs
    let s := acc.toInt + x.toInt
    let o := s > i64MaxInt || s < i64MinInt
    (Int64.ofInt s, ov || o)

/-- Exact mathematical `Int` sum of a list of `I64` values. -/
def exactListSumInt : List I64 → Int
  | [] => 0
  | x :: xs => exactListSumInt xs + x.toInt

/-- `i64MaxInt` as a `Nat` (`2^63 - 1 = 9_223_372_036_854_775_807`). -/
def i64MaxNat : Nat := 9223372036854775807

/-- Saturating non-negative addition matching `uop.sat_add` on `[0, max(i64)]`. -/
def satAddNat (a b : Nat) : Nat := min (a + b) i64MaxNat

/-- Saturating non-negative multiplication matching `uop.sat_mul` on `[0, max(i64)]`. -/
def satMulNat (a b : Nat) : Nat := min (a * b) i64MaxNat

/-- Concrete 1-edge heap for verifying value-isolated extraction on `witnessAtom01`. -/
def witnessHeap1Edge : SepHeap :=
  fun k =>
    if k = 10 then                                          -- col u = [100]
      some (writeU64Block (Array.replicate 8 (0 : U8)) 0 (100 : U64))
    else if k = 11 then                                     -- col v = [200]
      some (writeU64Block (Array.replicate 8 (0 : U8)) 0 (200 : U64))
    else none

/-- Concrete 1-edge query atom `E(0, 1)` over `witnessHeap1Edge`. -/
def witnessAtom01 : Free_Join_Atom := {
  vars := #[(0 : I64), (1 : I64)],
  cols := #[(some ⟨10, (0 : I64)⟩, (1 : I64)), (some ⟨11, (0 : I64)⟩, (1 : I64))],
  n_rows := (1 : I64)
}

end TinyQueryVerified.Stage30WcojDegenSpec
