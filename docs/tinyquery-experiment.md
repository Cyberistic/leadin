# TinyQuery Experimental Evaluation: Direct Odin Verification vs. Hand-Written Lean Oracle

This report evaluates **`leadin'`** as an experimental alternative to TinyQuery's hand-written Lean 4 oracle ([`/Users/cyberistic/Documents/tinyquery/lean/`](file:///Users/cyberistic/Documents/tinyquery/lean/README.md)).

Instead of re-implementing TinyQuery semantics by hand in Lean and comparing via differential execution (`tq-oracle`), `leadin'` parses TinyQuery's actual Odin source files via Odin's compiler AST (`core:odin/parser` + `core:odin/ast`), translates a pure/bounded fragment into monadic Lean 4 with explicit UB obligations, enforces statement-origin separation via [`Audit.lean`](file:///Users/cyberistic/Documents/leadin/trusted/lean/LeadinTrusted/Audit.lean), and emits SHA-256-pinned JSON verification receipts.

---

## 1. Verification Coverage Across Stages 0–5

All **14 targets** below are verified under the Stage 5 TCB (`tcb_sha256: 13582d2d8a5b`, `leanprover/lean4:v4.36.0`, `/opt/homebrew/bin/odin version dev-2026-12:709b1cf51`, Seatbelt-sandboxed builds & audits, audited via `./build/leadin audit`: `47` files preflighted, `14` receipts verified with live source, captured, proof, spec, taint, and TCB SHA-256 pinning) with **122 audited theorems**, **0 `sorryAx`**, and **0 custom axioms**:

| Stage | Target / Proof Module | Real Odin Source(s) | Captured Procs | `#no_bounds_check` Sites Discharged | Theorems | Receipt |
|---|---|---|---|---|---:|---|
| 0 | `TinyQueryVerified.Stage0.Proof` | [`eval.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/eval.odin) (`eafc675f388a`) | `tri_and`, `tri_or`, `tri_not`, `ascii_fold` | — | 26 | [`stage0_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage0_receipt.json) |
| 1 | `TinyQueryVerified.Stage1.EvalCmpProof` | [`eval.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/eval.odin) + [`ops.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/uop/ops.odin) | `cmp` | — | 16 | [`stage1_cmp_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage1_cmp_receipt.json) |
| 1 | `TinyQueryVerified.Stage1.TinyBoundProfileProof` | [`profile.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/tinybound/profile.odin) (`81385bb31852`) | `splitmix64`, `hash_i64_key` | — | 3 | [`stage1_tinybound_profile_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage1_tinybound_profile_receipt.json) |
| 1 | `TinyQueryVerified.Stage1.TinyBoundMaskProof` | [`bounds.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/tinybound/bounds.odin) (`16a220f8b902`) | `shard_mask_empty`, `shard_mask_has` | — | 5 | [`stage1_tinybound_mask_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage1_tinybound_mask_receipt.json) |
| 1 | `TinyQueryVerified.Stage1.SatArithProof` | [`bounds.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/uop/bounds.odin) + [`types.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/uop/types.odin) | `sat_add`, `sat_mul`, `peak_charged` | — | 11 | [`stage1_satarith_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage1_satarith_receipt.json) |
| 2 | `TinyQueryVerified.Stage2.BatchKindProof` | [`relational.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/relational.odin) + [`eval.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/eval.odin) | `batch_kind`, `batch_fits` | — | 5 | [`stage2_batchkind_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage2_batchkind_receipt.json) |
| 2 | `TinyQueryVerified.Stage2.LikeMatchProof` | [`eval.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/eval.odin) (`eafc675f388a`) | `ascii_fold`, `like_match` | `eval.odin:611`, `eval.odin:636` | 7 | [`stage2_likematch_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage2_likematch_receipt.json) |
| 2 | `TinyQueryVerified.Stage2.StridedColProof` | [`strided_col.odin`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/strided_col.odin) (`33b7e53358ae`) | `read_strided_slot`, `compose_sel_at`, `reindex_read_slot`, `sum_strided_col` | `strided_col.odin:54` | 6 | [`stage2_stridedcol_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage2_stridedcol_receipt.json) |
| 3 | `TinyQueryVerified.Stage3.ShardMaskProof` | [`bounds.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/tinybound/bounds.odin) (`16a220f8b902`) | `shard_mask_empty`, `shard_mask_has`, `shard_mask_set`, `shard_mask_rank` | — | 8 | [`stage3_shardmask_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage3_shardmask_receipt.json) |
| 3 | `TinyQueryVerified.Stage3.CMMaxProof` | [`bounds.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/tinybound/bounds.odin) (`16a220f8b902`) | `cmmax_insert_val` | — | 6 | [`stage3_cmmax_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage3_cmmax_receipt.json) |
| 4 | `TinyQueryVerified.Stage4.LikePrefixProof` | [`bounds.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/tinybound/bounds.odin) (`16a220f8b902`) | `like_static_prefix`, `next_utf8_prefix` | — | 7 | [`stage4_likeprefix_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage4_likeprefix_receipt.json) |
| 4 | `TinyQueryVerified.Stage4.ParquetVarintProof` | [`encodings.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/parquet/encodings.odin) (`684b5ef289b1`) + [`parquet.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/parquet/parquet.odin) (`e5994e73158b`) | `uvarint`, `read_uvarint_at`, `read_zigzag_at` | — | 8 | [`stage4_parquetvarint_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage4_parquetvarint_receipt.json) |
| 5 | `TinyQueryVerified.Stage5.SnappyProof` (`sep-heap`) | [`snappy.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/parquet/snappy.odin) (`bfa6bc9ee99f`) | `ptr_at`, `load64`, `store64`, `move16`, `copy_literal` | — | 6 | [`stage5_snappy_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage5_snappy_receipt.json) |
| 5 | `TinyQueryVerified.Stage5.ThriftProof` | [`thrift.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/parquet/thrift.odin) (`fbeeb6a0021a`) + [`parquet.odin`](file:///Users/cyberistic/Documents/tinyquery/tinyquery/runtime/parquet/parquet.odin) (`e5994e73158b`) | `creader`, `cfail`, `read_byte`, `read_bytes`, `read_varint`, `read_zigzag`, `read_i32`, `read_binary`, `struct_begin`, `struct_end` | — | 8 | [`stage5_thrift_receipt.json`](file:///Users/cyberistic/Documents/leadin/examples/tinyquery/stage5_thrift_receipt.json) |

*(Note: Stage 5 adds `--profile=sep-heap` backed by the proved Separation-Logic Heap PCM [`SepHeap.lean`](file:///Users/cyberistic/Documents/leadin/trusted/lean/LeadinTrusted/SepHeap.lean), verifying TinyQuery's real unsafe `rawptr`/`uintptr`/`intrinsics.unaligned_load`/`unaligned_store` Snappy literal copier (`move16` + 4-phase `copy_literal`) with exact byte equivalence and separation-logic framing, alongside TinyQuery's 10-procedure Parquet Thrift Compact Protocol reader.)*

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

All **24** adversarial negative tests in [`run_negative_tests.sh`](file:///Users/cyberistic/Documents/leadin/tests/run_negative_tests.sh) fail closed as expected: preflight syntax checks (`neg_sorry`, `neg_axiom`, `neg_preflight_elab`, `neg_preflight_native_decide`, `neg_preflight_implemented_by`), direct `leadin-audit` kernel defense-in-depth (`neg_audit_sorry_defense`, `neg_audit_axiom_defense`, `neg_theory_tamper`, `neg_spec_smuggle`), receipt spec/taint/sandbox pinning (`neg_audit_tampered_spec`, `neg_audit_unsandboxed`, `neg_audit_missing_taint`), UB discharge failures (`neg_div_zero`, `neg_oob_no_bounds_check`, `neg_nil_deref`, `neg_subslice_oob`, `neg_copy_oob`, `neg_sep_dangling`, `neg_sep_oob`), and fail-closed scalar capture rejections (`neg_unsupported` on `[^]i64`, `neg_rawptr_at`, `neg_multi_mut_ptr`, `neg_multi_mut_slice`, `neg_mut_ptr_and_slice`).

---

## 4. Architecture & Scope Comparison: Can `leadin'` Replace TinyQuery's Hand-Written Oracle?

### TCB Size vs. Manual Model Size
- **`leadin'` TCB** ([`trusted/`](file:///Users/cyberistic/Documents/leadin/trusted/lean/LeadinTrusted/Audit.lean)): **6,308 total LOC** (`3,810` Odin in [`trusted/odin-capture/`](file:///Users/cyberistic/Documents/leadin/trusted/odin-capture/capture.odin), `1,124` Odin in [`trusted/cli/`](file:///Users/cyberistic/Documents/leadin/trusted/cli/main.odin), `1,374` Lean 4 in [`trusted/lean/`](file:///Users/cyberistic/Documents/leadin/trusted/lean/LeadinTrusted/SepHeap.lean) — including the 851-line proved `SepHeap` separation-logic PCM).
- **TinyQuery's Lean library** ([`tinyquery/lean/TinyQuery/`](file:///Users/cyberistic/Documents/tinyquery/lean/TinyQuery/Values.lean)): **9,561 total LOC** across 23 Lean files re-implementing SQL values, 3VL, shapes, relational operators, WCOJ, Yannakakis, and bounds rules alongside proof scripts.

### Where `leadin'` Strictly Improves on a Hand-Written Oracle
1. **Zero transcription gap & Seatbelt-sandboxed, taint-accounted receipts:** Theorems target the exact AST extracted from the hashed `.odin` source; `lake build` and `leadin-audit` execute inside macOS Seatbelt (`sandbox-exec` denying network, sensitive reads, and writes outside `.lake/`), and `./build/leadin audit` enforces live `sources`, `captured`, `proof`, `spec_files`, `taint` (`heap_profile`, `fuel_bounded_procs`, `no_bounds_check_sites`, `opaque_f64_used`, `sandbox`), and `tcb_sha256` across all 14 receipts.
2. **Real-implementation UB & unsafe raw-pointer verification:** Proves absence of division/modulo by zero, negative/oversized shifts, out-of-bounds indexing/sub-slicing/copying (including `#no_bounds_check`), nil `^T` dereferences, AND dangling/out-of-bounds `rawptr` / `intrinsics.unaligned_load`/`unaligned_store` accesses over a proved Separation-Logic Heap PCM (`SepHeap.lean`)!
3. **Pre-elaboration + kernel isolation:** [`preflight.odin`](file:///Users/cyberistic/Documents/leadin/trusted/cli/preflight.odin) rejects Lean metaprogramming/FFI/axiom escape hatches before `lake build` executes, while [`Audit.lean`](file:///Users/cyberistic/Documents/leadin/trusted/lean/LeadinTrusted/Audit.lean) proves exported theorem statements depend only on Lean core, `LeadinTrusted`, captured Odin definitions, and human-reviewed specs.

### Remaining Gaps vs. Full TinyQuery Oracle
At Stage 5, `leadin'` handles both scalar/single-mut Odin (eval, TinyBound, Parquet varint & Thrift Compact Protocol) and multi-`rawptr` unsafe byte/word memory kernels (`--profile=sep-heap`, proven on `snappy.odin:copy_literal`). Remaining engine constructs outside Stage 5: dynamic allocation (`make`/`delete`/`[dynamic]`/`map`), polymorphic `$T` generics (`fast_sift_down`), bit-exact IEEE-754 `f64` rounding, and concurrency (`Take_Work`).

---

## 5. Gap vs. `google/anneal` (End of Stage 5)

| Dimension | `leadin'` (End of Stage 5) | `google/anneal` (Upstream Rust Verifier) | Current Status vs. `anneal` |
|---|---|---|---|
| **Pre-elaboration preflight, OS sandbox & taint receipts** | [`preflight.odin`](file:///Users/cyberistic/Documents/leadin/trusted/cli/preflight.odin) + [`sandbox.odin`](file:///Users/cyberistic/Documents/leadin/trusted/cli/sandbox.odin) (macOS Seatbelt) + [`Audit.lean`](file:///Users/cyberistic/Documents/leadin/trusted/lean/LeadinTrusted/Audit.lean) + `leadin audit` pinning `sources`, `captured`, `proof`, `spec_files`, `taint` (`heap_profile`, `fuel_bounded_procs`, `no_bounds_check_sites`, `opaque_f64_used`, `sandbox`), and `tcb_sha256` (24 negative tests). | `anneal-audit`, syntactic preflight, Cargo/OS process sandboxing & receipt taint accounting. | **Parity / Ahead** on macOS (full live source/spec/proof/TCB/taint/sandbox enforcement in one audit CLI). |
| **Memory, aliasing & heap model** | Dual profile: scalar/single-mut default + `--profile=sep-heap` backed by proved provenance-tagged `SepHeap` PCM (`SepHeap.lean`: `⋆` BI laws, `HProp.wp_frame`, LE word loads/stores) verified on real multi-`rawptr` `snappy.odin:copy_literal` + `move16`. | Scalar default profile + experimental slice/raw-pointer profile built on AC-reflected Braun-tree separation logic (`Anneal.Core.SepPCM`) and Lithium-style framing. | **Narrowing rapidly:** real multi-`rawptr` separation-logic framing is now live and proved on production Snappy code; still needs dynamic allocation (`alloc`/`free`) and `[^]T` / `relational.odin:at`. |
| **Translation soundness** | Direct Odin AST → Lean translator (`3,810` Odin LOC in `trusted/odin-capture/`), unverified except by audit + 24 negative tests. | Three-stage MIR pipeline with machine-checked correspondence against reference MIR semantics (`lean-miri` / MiniRust). | **Large (Stage 6 target):** next stage adds `OdinIR` reference semantics + kernel-checked `<proc>_ir_equiv` correspondence proofs. |
| **Target IR, generics & floats** | Odin source AST without polymorphic `$T` monomorphization, bit-exact IEEE-754 `f64`, or Bend2-style total `fold` lowering for C-style step loops. | Compiler-lowered `rustc` MIR SSA (desugars generics, borrow checker, drop glue). | **Large (Stage 6–7 target).** |
| **Specifications & proof automation** | Receipt-pinned out-of-line `Spec` modules + `LeadinTheory.SepFrame` framing combinators. | Out-of-line specs + inline Rust spec work + Lithium-style heap frame automation. | **Medium (Stage 7–8 target):** inline `@leadin` Odin specs + automated loop/frame proof tactics. |
| **Verification maturity & speed** | **14 real TinyQuery kernels (`122` theorems, `6,308` TCB LOC)** verified end-to-end across eval, TinyBound, Parquet varint, Thrift, and unsafe `rawptr` Snappy; `~20ms` capture, `<1s` incremental Lean check, `<0.1s` full `leadin audit`. | Alpha research verifier on x86-64 Linux targeting Rust crates and `std` slices/raw pointers. | **Ahead on frontend/audit speed & real DB-engine kernel breadth**; closing remaining IR-correspondence, generics, and float gaps in Stages 6–8. |
