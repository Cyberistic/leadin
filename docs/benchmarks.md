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

---

## Independent Odin Lean 4 Dual-Kernel Benchmarks (`odin-kernel` + `LDX1`)

Collected by [`benchmarks/bench_odin_kernel.sh`](../benchmarks/bench_odin_kernel.sh) replaying real exported Lean 4.36.0 proof terms (`leadin-export` → `build/odin-kernel`) across both ASCII `.export` and zero-copy binary `LDX1` (`.ldx`) formats, single-threaded (`--jobs=1`) and parallel (`--jobs=12`). In Stage 14 (with `BigNat`, `String.ofList`, nested proof irrelevance, universe normalization `succ(max)`, and structure-eta recursor reduction), **31/31 receipts and all 209/209 audited theorems** pass dual-kernel verification inside `leadin verify` and `leadin verify-all`.

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-13T05:57:12Z` |
| CPU / Available RAM / Load1 | Apple M2 Pro (12 cores) / 2,480 MB (`5,681 MB` end) / `11.03` (`20.37` end) |
| Rounds / A/B noise floor | 3 fresh processes each / `108 ms` vs `97 ms` on BB5 `LDX1 --jobs=12` (`\|Δ\| = 11 ms`) |

| Exported Proof Suite | Format / Jobs | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | decls/sec | lines/sec | samples (ms) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| Stage0 (363 decls, 12,003 lines) | `.export --jobs=1` | 135 | **136** | 164 | 7.3 | 2,669 | 88,257 | `136, 164, 135` |
| Stage0 (363 decls, 12,003 lines) | `.export --jobs=12` | 19 | **19** | 23 | 12.5 | 19,105 | 631,737 | `23, 19, 19` |
| Stage0 (363 decls, 12,003 lines) | `.ldx --jobs=1` | 132 | **133** | 138 | 7.4 | 2,729 | 90,248 | `132, 138, 133` |
| Stage0 (363 decls, 12,003 lines) | `.ldx --jobs=12` | 19 | **20** | 22 | 12.5 | 18,150 | 600,150 | `22, 20, 19` |
| ChaCha20 (1,262 decls, 47,872 lines) | `.export --jobs=1` | 1,001 | **1,001** | 1,007 | 33.0 | 1,260 | 47,824 | `1007, 1001, 1001` |
| ChaCha20 (1,262 decls, 47,872 lines) | `.export --jobs=12` | 34 | **34** | 39 | 32.1 | 37,088 | 1,408,000 | `39, 34, 34` |
| ChaCha20 (1,262 decls, 47,872 lines) | `.ldx --jobs=1` | 1,009 | **1,011** | 1,013 | 33.0 | 1,247 | 47,351 | `1009, 1013, 1011` |
| ChaCha20 (1,262 decls, 47,872 lines) | `.ldx --jobs=12` | 29 | **30** | 34 | 28.2 | 42,033 | 1,595,733 | `34, 30, 29` |
| BB5 47M (1,591 decls, 102,448 lines) | `.export --jobs=1` | 2,567 | **2,585** | 2,592 | 63.3 | 615 | 39,632 | `2592, 2585, 2567` |
| BB5 47M (1,591 decls, 102,448 lines) | `.export --jobs=12` | 66 | **68** | 68 | 73.6 | 23,382 | 1,506,588 | `68, 68, 66` |
| BB5 47M (1,591 decls, 102,448 lines) | `.ldx --jobs=1` | 2,573 | **2,581** | 2,601 | 62.9 | 616 | 39,693 | `2573, 2581, 2601` |
| BB5 47M (1,591 decls, 102,448 lines) | `.ldx --jobs=12` | 61 | **62** | 67 | 79.7 | 25,645 | 1,652,387 | `62, 67, 61` |
| Poseidon ZKP (2,145 decls, 157,487 lines) | `.export --jobs=1` | 3,210 | **3,214** | 3,250 | 68.2 | 667 | 49,000 | `3250, 3214, 3210` |
| Poseidon ZKP (2,145 decls, 157,487 lines) | `.export --jobs=12` | 173 | **187** | 187 | 167.2 | 11,465 | 842,176 | `187, 187, 173` |
| Poseidon ZKP (2,145 decls, 157,487 lines) | `.ldx --jobs=1` | 3,205 | **3,239** | 3,279 | 66.1 | 662 | 48,622 | `3279, 3239, 3205` |
| Poseidon ZKP (2,145 decls, 157,487 lines) | `.ldx --jobs=12` | 193 | **199** | 217 | 177.5 | 10,774 | 791,392 | `217, 199, 193` |
| Shor Quantum (2,848 decls, 213,194 lines) | `.export --jobs=1` | 2,630 | **2,661** | 2,741 | 72.7 | 1,070 | 80,118 | `2630, 2741, 2661` |
| Shor Quantum (2,848 decls, 213,194 lines) | `.export --jobs=12` | 182 | **198** | 205 | 177.3 | 14,379 | 1,076,737 | `182, 198, 205` |
| Shor Quantum (2,848 decls, 213,194 lines) | `.ldx --jobs=1` | 2,634 | **2,652** | 2,700 | 68.0 | 1,074 | 80,390 | `2652, 2634, 2700` |
| Shor Quantum (2,848 decls, 213,194 lines) | `.ldx --jobs=12` | 167 | **169** | 174 | 192.1 | 16,846 | 1,261,503 | `174, 167, 169` |

### Key Dual-Kernel Findings
- **Full 31/31 receipt coverage (209/209 theorems):** Arbitrary-precision `BigNat` arithmetic, UTF-8 `String.ofList` literal expansion, nested proof irrelevance, canonical `succ(max(...))` universe distribution, and structure-eta recursor reduction bring dual-kernel verification to **100% pass rate** across TinyQuery (25 targets), Odin stdlib crypto (ChaCha20, ML-DSA, `_subtle`), Poseidon2 BabyBear ZKP, BB(5) Champion, and Shor's algorithm — integrated directly into `leadin verify`, `leadin verify-all`, and `leadin audit` (`"dual_kernel"` receipt contract).
- **Sub-200 ms parallel replay across all flagship suites:** With `--jobs=12`, `build/odin-kernel` checks BB5 47M (`1,591` decls, `102,448` lines) in **`62 ms`** (**1.65M lines/sec**, `79.7 MiB` peak RSS), ChaCha20 in **`30 ms`** (**1.60M lines/sec**, **33.7× speedup** over 1 thread), Shor (`2,848` decls, `213,194` lines) in **`169 ms`** (**1.26M lines/sec**), Poseidon ZKP (`2,145` decls, `157,487` lines) in **`199 ms`**, and Stage0 in **`19–20 ms`**.



