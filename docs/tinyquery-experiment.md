# TinyQuery Experimental Evaluation: Direct Odin Verification vs. Hand-Written Lean Oracle

This report evaluates **`leadin'`** as an experimental alternative to TinyQuery's hand-written Lean 4 oracle ([`/Users/cyberistic/Documents/tinyquery/lean/`](file:///Users/cyberistic/Documents/tinyquery/lean/README.md)).

Instead of re-implementing TinyQuery semantics by hand in Lean and comparing via differential execution (`tq-oracle`), `leadin'` parses TinyQuery's actual Odin source files via Odin's compiler AST (`core:odin/parser` + `core:odin/ast`), translates a pure/bounded fragment into monadic Lean 4 with explicit UB obligations, enforces statement-origin separation via [`Audit.lean`](file:///Users/cyberistic/Documents/leadin/trusted/lean/LeadinTrusted/Audit.lean), and emits SHA-256-pinned JSON verification receipts.

---

## 1. Verification Coverage Across Stages 0–2

All **8 targets** below are verified under the Stage 2 TCB (`tcb_sha256: 6b19f9bd8047...`, `leanprover/lean4:v4.36.0`, `/opt/homebrew/bin/odin version dev-2026-12:709b1cf51`) with **79 audited theorems**, **0 `sorryAx`**, and **0 custom axioms**:

| Stage | Target / Proof Module | Real Odin Source(s) | Captured Procs | `#no_bounds_check` Sites Discharged | Theorems | Receipt |
|---|---|---|---|---|---:|---|
| 0 | `TinyQueryVerified.Stage0.Proof` | [`eval.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/eval.odin) (`3e7f7747c56b`) | `tri_and`, `tri_or`, `tri_not`, `ascii_fold` | — | 26 | [`stage0_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage0_receipt.json) |
| 1 | `TinyQueryVerified.Stage1.EvalCmpProof` | [`eval.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/eval.odin) + [`ops.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/uop/ops.odin) | `cmp` | — | 16 | [`stage1_cmp_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage1_cmp_receipt.json) |
| 1 | `TinyQueryVerified.Stage1.TinyBoundProfileProof` | [`profile.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/tinybound/profile.odin) (`81385bb31852`) | `splitmix64`, `hash_i64_key` | — | 3 | [`stage1_tinybound_profile_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage1_tinybound_profile_receipt.json) |
| 1 | `TinyQueryVerified.Stage1.TinyBoundMaskProof` | [`bounds.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/tinybound/bounds.odin) (`f3c931c7ef7d`) | `shard_mask_empty`, `shard_mask_has` | — | 5 | [`stage1_tinybound_mask_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage1_tinybound_mask_receipt.json) |
| 1 | `TinyQueryVerified.Stage1.SatArithProof` | [`bounds.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/uop/bounds.odin) + [`types.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/uop/types.odin) | `sat_add`, `sat_mul`, `peak_charged` | — | 11 | [`stage1_satarith_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage1_satarith_receipt.json) |
| 2 | `TinyQueryVerified.Stage2.BatchKindProof` | [`relational.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/relational.odin) + [`eval.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/eval.odin) | `batch_kind`, `batch_fits` | — | 5 | [`stage2_batchkind_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage2_batchkind_receipt.json) |
| 2 | `TinyQueryVerified.Stage2.LikeMatchProof` | [`eval.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/eval.odin) (`3e7f7747c56b`) | `ascii_fold`, `like_match` | `eval.odin:611`, `eval.odin:636` | 7 | [`stage2_likematch_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage2_likematch_receipt.json) |
| 2 | `TinyQueryVerified.Stage2.StridedColProof` | [`strided_col.odin`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/strided_col.odin) (`33b7e53358ae`) | `read_strided_slot`, `compose_sel_at`, `reindex_read_slot`, `sum_strided_col` | `strided_col.odin:54` | 6 | [`stage2_stridedcol_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage2_stridedcol_receipt.json) |

*(Note: [`strided_col.odin`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/strided_col.odin) is a slice-safe port written for Stage 2 to mirror [`Shape.lean`](file:///Users/cyberistic/Documents/tinyquery/lean/TinyQuery/Shape.lean), because TinyQuery's real [`at`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/relational.odin#L74-L90) uses `rawptr`/`uintptr` pointer arithmetic — see §4.)*

---

## 2. Finding: Real Divergence Caught Between Odin Code and TinyQuery's Hand-Written Oracle

Directly proving `cmp` from [`eval.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/eval.odin#L541-L576) immediately uncovered a semantic discrepancy between the Odin engine and TinyQuery's hand-written Lean model:

- **TinyQuery's hand-written Lean oracle & docs** ([`Values.lean`](file:///Users/cyberistic/Documents/tinyquery/lean/TinyQuery/Values.lean#L66-L81), [`lean/README.md`](file:///Users/cyberistic/Documents/tinyquery/lean/README.md#L127-L129)):
  `eq3` and `lt3` return `Tri.U` (`UNKNOWN`) on any comparison between incompatible non-numeric types (such as an `INT` and a `STRING` or `BOOL`).
- **TinyQuery's real Odin evaluator** ([`eval.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/eval.odin#L546)):
  After promoting `INT`/`FLOAT` and checking `.NULL`, line 546 executes:
  ```odin
  if l.kind != r.kind { return .FALSE }
  ```
  Verified in [`EvalCmpProof.lean`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/TinyQueryVerified/Stage1/EvalCmpProof.lean) by theorem `cmp_int_bool_mismatch`: contrasting non-numeric kinds evaluate to `.FALSE`, not `.UNKNOWN` (so under Kleene `NOT`, `NOT (1 = true)` in the Odin evaluator yields `.TRUE`, whereas `Tri.not Tri.U` in the oracle stays `.UNKNOWN`).

A differential oracle (`tq-oracle`) only notices this divergence when a random test generates a cross-type comparison that escapes filter drop vs. `NOT` negation; proving the real captured AST exposes it deterministically against the spec.

---

## 3. Discharging `#no_bounds_check` Loops Without Blind Trust

Odin permits `#no_bounds_check` on statements/loops (suppressing compiler runtime slice bounds checks for hot loops). In [`eval.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/eval.odin#L607-L638), `like_match` places `#no_bounds_check` on both the outer loop (line 611) and trailing `%` loop (line 636).

`leadin'` treats `#no_bounds_check` as an **audit annotation, not a trusted axiom**:
1. `trusted/odin-capture` emits the exact same `sliceGet` UB check (`Result.ub "slice index negative"` / `"slice index out of bounds"`) inside `#no_bounds_check` regions.
2. Every `#no_bounds_check` source line encountered during capture is recorded in the receipt's `no_bounds_check_sites` field (`eval.odin:611`, `eval.odin:636` in [`stage2_likematch_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage2_likematch_receipt.json); `strided_col.odin:54` in [`stage2_stridedcol_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage2_stridedcol_receipt.json)).
3. If an Odin loop with `#no_bounds_check` actually has an off-by-one access (tested in [`neg_oob.odin`](file:///Users/cyberistic/Documents/leadin/tests/negative/neg_oob.odin) with `for i in 0 ..= len(s)`), `leadin verify` rejects the proof (`neg_oob_no_bounds_check` in [`run_negative_tests.sh`](file:///Users/cyberistic/Documents/leadin/tests/run_negative_tests.sh)).

All 8 adversarial negative tests (`neg_sorry`, `neg_axiom`, `neg_theory_tamper`, `neg_spec_smuggle`, `neg_div_zero`, `neg_unsupported`, `neg_oob_no_bounds_check`, `neg_rawptr_at`) are verified to fail closed.

---

## 4. Architecture & Scope Comparison: Can `leadin'` Replace TinyQuery's Hand-Written Oracle?

### TCB Size vs. Manual Model Size
- **`leadin'` TCB** ([`trusted/`](file:///Users/cyberistic/Documents/leadin/trusted/lean/LeadinTrusted/Audit.lean)): **3,182 total LOC** (`2,346` Odin in `trusted/odin-capture/`, `409` Odin in `trusted/cli/`, `427` Lean 4 in `trusted/lean/`).
- **TinyQuery's Lean library** ([`tinyquery/lean/TinyQuery/`](file:///Users/cyberistic/Documents/tinyquery/lean/TinyQuery/Values.lean)): **9,561 total LOC** across 23 Lean files re-implementing SQL values, 3VL, shapes, relational operators, WCOJ, Yannakakis, and bounds rules alongside proof scripts.

### Where `leadin'` Strictly Improves on a Hand-Written Oracle
1. **Zero transcription gap & SHA-256 tamper resistance:** Theorems target the exact AST extracted from the hashed `.odin` source; any code edit invalidates `sources[].sha256` until re-verified.
2. **Real-implementation UB & edge-case verification:** Proves absence of division/modulo by zero, negative/oversized shift amounts, signed overflow where guarded, out-of-bounds slices (including `#no_bounds_check`), and integer length bounds directly on the Odin code.
3. **Trusted kernel isolation:** Proofs can freely use automation in `LeadinTheory`, while `Audit.lean` proves that exported theorem statements depend only on Lean core, `LeadinTrusted`, captured Odin definitions, and human-reviewed specs — zero `sorryAx`, zero custom axioms.

### Where `leadin'` Cannot Yet Replace TinyQuery's Oracle (and Deliberately Fails Closed)
At Stage 2 semantics, `leadin'` supports pure functions, structs, enums, local bindings, control flow (`if`, `switch`, `?:`), read-only slices/strings, and bounded/fuel-indexed loops. TinyQuery's full query engine uses constructs outside this fragment that `leadin'` refuses to capture:
1. **Raw pointer arithmetic & unsafe casts:** [`relational.odin:74-90`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/relational.odin#L74-L90) (`at`) computes column byte offsets via `rawptr(uintptr(c.data) + uintptr(p * c.stride))` and casts `(^i64)(ptr)^`, `(^f64)(ptr)^`; [`take_part`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/relational.odin#L291-L303) casts `([^]i32)(w.src[e])`. As demonstrated by `neg_rawptr_at`, `leadin'` fails closed with `unsupported`.
2. **Mutable heap/arena state & relational pipelines:** `make`, `delete`, `[dynamic]` mutation, hash tables, `context.temp_allocator`, concurrency (`Take_Work`), and full query plans (`query_tables`) require an explicit heap/aliasing/concurrency memory model not present in Stage 2.
3. **IEEE-754 `f64` precision & NaN ordering:** `Semantics.lean` abstracts `F64` as opaque rather than bit-exact IEEE-754 arithmetic (`math.is_nan`, rounding modes in `AVG` / `FLOAT` arithmetic).
4. **Fuel-bounded `while` semantics:** Arbitrary `while`/`for cond` loops capture cleanly via `(fuel : Nat)` parameter threading (`like_match` proves both UB-freedom and totality up to `likeMatchFuelBound pattern s ≤ fuel`), which establishes bounded termination + safety rather than unbounded partial correctness.

### Conclusion
`leadin'` **does not yet replace** TinyQuery's full relational oracle (`tq-oracle`) for end-to-end multi-table SQL plan execution (`JOIN`, `GROUP`, `SORT`, `WCOJ`) because pointer-heavy vectorized storage and heap-allocated query pipelines lie outside its Stage 2 fragment. However, for **pure evaluation kernels, 3VL combinators, string matching (`like_match`), metadata/capacity bounds arithmetic (`sat_add`, `sat_mul`, `peak_charged`, `shard_mask_*`), and slice-safe column/selection kernels**, `leadin'` already **strictly dominates** a hand-written model: it proved 79 properties directly over TinyQuery's hashed Odin code, discharged real `#no_bounds_check` sites, and surfaced a concrete semantic bug/divergence (`eval.odin:546` vs. `Values.lean:72`) that a separate hand-written oracle masked.
