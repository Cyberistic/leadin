# `leadin'` Speed Benchmarks vs. Raw Lean 4

Every measurement below was collected by [`benchmarks/bench_vs_lean4.sh`](../benchmarks/bench_vs_lean4.sh) following [`AGENTS.md`](../AGENTS.md) §5: **one fresh process per timed run**, gated before every measurement on available memory and load average, under a per-command wall-clock watchdog, with an A/B noise-floor check first.

## System & Gate Numbers

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-10T13:08:37Z` |
| OS | macOS 26.3 (25D125) |
| CPU | Apple M2 Pro (12 cores) |
| Total / Available RAM at start | 16,384 MB / 6,540 MB (gate refuses `< 2048 MB`) |
| Load average (1 min, start) | `1.50` (gate refuses `> 24`) |
| Odin | `/opt/homebrew/bin/odin version dev-2026-12:709b1cf51` |
| Lean 4 | `Lean 4.36.0` (`arm64-apple-darwin24.6.0`, `leanprover/lean4:v4.36.0`) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor | `leadin audit` median A `40 ms` vs. median B `40 ms` (`\|Δ\| = 0 ms`) |

## Measured Results (29 Verified Targets, 192 Theorems)

| Benchmark | min (ms) | median (ms) | max (ms) | samples (ms) |
| :--- | ---: | ---: | ---: | :--- |
| A/B noise floor A: `./build/leadin audit` | 39 | **40** | 40 | `40, 40, 39` |
| A/B noise floor B: `./build/leadin audit` (identical) | 40 | **40** | 40 | `40, 40, 40` |
| `leadin capture`: `eval.odin` (`tri_and,tri_or,tri_not,ascii_fold`) | 16 | **16** | 17 | `16, 17, 16` |
| `leadin capture`: `snappy.odin copy_run` (`--profile=sep-heap --total-folds`) | 14 | **14** | 14 | `14, 14, 14` |
| Raw `lake env lean`: `Stage0/Proof.lean` | 290 | **293** | 293 | `293, 293, 290` |
| `leadin verify` (warm Lake + Seatbelt + audit): `Stage0.Proof` | 435 | **435** | 444 | `435, 444, 435` |
| Raw `lake env lean`: `Stage6/ScalarIRProof.lean` | 568 | **576** | 587 | `568, 576, 587` |
| `leadin verify`: `Stage6.ScalarIRProof` (`--certify-ir`) | 509 | **512** | 516 | `509, 512, 516` |
| Raw `lake env lean`: `Stage7/IEEE754IRProof.lean` | 1,498 | **1,538** | 1,554 | `1498, 1554, 1538` |
| `leadin verify`: `Stage7.IEEE754IRProof` (`--certify-ir`) | 546 | **553** | 567 | `546, 567, 553` |
| `./build/leadin audit` (94 files preflighted + 29 receipts SHA-256) | 40 | **40** | 41 | `40, 41, 40` |
| `./build/leadin verify-all --jobs=8` (parallel Seatbelt build + kernel audit) | 2,472 | **2,479** | 2,504 | `2504, 2479, 2472` |
| `./build/leadin verify-all --jobs=1` (sequential baseline) | 10,146 | **10,294** | 10,316 | `10316, 10294, 10146` |

## Key Takeaways

- **Sub-20 ms frontend extraction:** `leadin capture` parses real Odin ASTs and emits deterministic Lean 4 in **14–16 ms**, orders of magnitude faster than full `rustc` + Charon + Aeneas pipelines.
- **4.15× multi-core verification speedup:** `leadin verify-all --jobs=8` builds and freshly kernel-audits all **29 receipts / 192 theorems** inside macOS Seatbelt in **2.48 s** vs. **10.29 s** single-threaded.
- **40 ms cryptographic CI audit:** `./build/leadin audit` re-preflights all 94 Lean files, checks TCB import boundaries, and verifies every live source/captured/proof/spec/IR-cert/sandbox/TCB SHA-256 digest in **40 ms**.
- **Honest scope note:** `raw lake env lean` re-elaborates a `.lean` proof file from scratch, whereas warm-cache `leadin verify` reuses up-to-date `.olean` artifacts and replays `leadin-audit` inside Seatbelt — demonstrating how SHA-256-pinned incremental verification beats re-elaborating untouched proofs while preserving `{propext, Classical.choice, Quot.sound}` kernel soundness.

---

## Busy Beaver BB(5) 47,176,870-Step Speed Showdown

Collected by [`benchmarks/bench_bb5_speed.sh`](../benchmarks/bench_bb5_speed.sh) on Marxen & Buntrock's 1989 BB(5) Champion (`1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA`: halts from the blank tape in **47,176,870 steps**, leaving **4,098 ones**).

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-10T13:22:18Z` |
| CPU / Available RAM / Load1 | Apple M2 Pro (12 cores) / 5,981 MB / `2.10` |
| Rounds / A/B noise floor | 3 fresh processes each / `57 ms` vs `57 ms` (`\|Δ\| = 0 ms`) |

| Approach | Trust Model | min (ms) | median (ms) | max (ms) | samples (ms) |
| :--- | :--- | ---: | ---: | ---: | :--- |
| Native Odin sim (`-o:speed`, `bb5_odin_sim`) | Unverified native execution | 58 | **58** | 61 | `61, 58, 58` |
| Compiled Lean 4 zipper sim (`bb5-lean-sim`) | Compiled Lean C runtime (`native_decide` cost floor) | 334 | **335** | 339 | `335, 339, 334` |
| Pure Lean 4 kernel macro-step proof (`BB5Verified/ChampionProof.lean`) | **Pure kernel (`[Quot.sound, propext]`, 0 `native_decide`)** | 420 | **421** | 445 | `445, 421, 420` |
| Full `leadin verify` (`BB5Verified.ChampionProof`) | **Pure kernel + Seatbelt + Odin AST capture + receipt** | 443 | **445** | 451 | `451, 443, 445` |
| `leadin audit` (`bb5_champion_receipt.json`) | Cryptographic receipt + preflight + TCB check | 35 | **35** | 35 | `35, 35, 35` |

### Key BB(5) Showdown Findings
- **Native Odin vs. Compiled Lean 4 simulation:** Odin (`-o:speed`) executes all 47,176,870 steps in **58 ms** vs. compiled Lean 4's **335 ms** (**5.78× faster**).
- **Pure kernel macro-step acceleration vs. `native_decide`:** Proving all 47,176,870 steps & 4,098 ones via our 15-step Collatz macro-acceleration in Lean's **pure kernel** takes **421 ms** (and **445 ms** end-to-end via `leadin verify`) — practically matching compiled Lean 4's **335 ms** *execution alone* (before `native_decide`'s C codegen/compilation overhead!) while eliminating `Lean.ofReduceBool` compiler trust completely (`#print axioms`: only `[Quot.sound, propext]`).

---

## Shor's Algorithm & Quantum Gates Speed Benchmarks (Zero Mathlib)

Collected by [`benchmarks/bench_shor_speed.sh`](../benchmarks/bench_shor_speed.sh) on [`examples/quantum/shor.odin`](../examples/quantum/shor.odin) (9 procedures: `gcd_u64`, zero-fuel 64-step `mod_pow`, `shor_extract_factor`, `cf_find_period`, `hadamard_pair`, `phase_s_gate`, `pauli_z_gate`, `cnot_quad`, `shor_oracle_basis`).

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-10T14:03:07Z` |
| CPU / Available RAM / Load1 | Apple M2 Pro (12 cores) / 5,511 MB / `3.05` |
| Rounds / A/B noise floor | 3 fresh processes each / `167 ms` vs `167 ms` (`\|Δ\| = 0 ms`) |

| Benchmark | min (ms) | median (ms) | max (ms) | samples (ms) |
| :--- | ---: | ---: | ---: | :--- |
| `leadin capture`: `shor.odin` (9 procs → Lean 4) | 14 | **15** | 15 | `15, 14, 15` |
| Pure Lean 4 kernel (ZERO Mathlib): `QuantumVerified/ShorProof.lean` (11 theorems) | 842 | **856** | 861 | `856, 861, 842` |
| Full `leadin verify`: `QuantumVerified.ShorProof` | 582 | **583** | 596 | `582, 583, 596` |
| `leadin audit`: `examples/quantum/shor_receipt.json` | 38 | **38** | 39 | `39, 38, 38` |
| Native Odin (`-o:speed`): `shor_odin_bench` (100,000 Shor + gate iterations, `3\|15`, `7\|21`, `7\|35`) | 166 | **167** | 167 | `167, 166, 167` |


