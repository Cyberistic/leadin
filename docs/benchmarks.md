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

## Independent Odin Lean 4 Dual-Kernel Benchmarks (`odin-kernel` + `LDX1`, Stage 15 Hardened)

Collected by [`benchmarks/bench_odin_kernel.sh`](../benchmarks/bench_odin_kernel.sh) replaying real exported Lean 4.36.0 proof terms (`leadin-export` → hardened `build/odin-kernel`) across both ASCII `.export` and zero-copy binary `LDX1` (`.ldx`) formats, single-threaded (`--jobs=1`) and parallel (`--jobs=12`). Stage 15 hardens `odin-kernel` (anti-shadowing/no-duplicates, O(|DAG|) topological acyclicity, universe-parameter scoping, canonical `propext`/`Classical.choice`/`Quot.sound` checking, non-nil definitions/theorems, `.Theorem` in `Prop`, `Prop -> Type` projection guard, constructor strict positivity including nested inductives + universe bounds, and recursor rule/K-flag/subsingleton large-elim/RHS checking) while maintaining **31/31 receipts and 209/209 audited theorems** passing dual-kernel verification inside `leadin verify` and `leadin verify-all`.

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-13T06:49:17Z` |
| OS | macOS 26.3 (25D125) |
| CPU / Available RAM / Load1 | Apple M2 Pro (12 cores) / 7,525 MB (`3,099 MB` end) / `14.21` (`12.34` end) |
| Rounds / A/B noise floor | 3 fresh processes each / `63 ms` vs `65 ms` on BB5 `LDX1 --jobs=12` (`\|Δ\| = 2 ms`) |

| Exported Proof Suite | Format / Jobs | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | decls/sec | lines/sec | samples (ms) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| Stage0 (363 decls, 12,003 lines) | `.export --jobs=1` | 132 | **136** | 137 | 7.1 | 2,669 | 88,257 | `136, 132, 137` |
| Stage0 (363 decls, 12,003 lines) | `.export --jobs=12` | 18 | **19** | 20 | 13.7 | 19,105 | 631,737 | `20, 19, 18` |
| Stage0 (363 decls, 12,003 lines) | `.ldx --jobs=1` | 130 | **130** | 138 | 7.1 | 2,792 | 92,331 | `138, 130, 130` |
| Stage0 (363 decls, 12,003 lines) | `.ldx --jobs=12` | 15 | **17** | 17 | 14.3 | 21,353 | 706,059 | `17, 15, 17` |
| ChaCha20 (1,262 decls, 47,872 lines) | `.export --jobs=1` | 1,059 | **1,060** | 1,073 | 32.7 | 1,190 | 45,162 | `1060, 1073, 1059` |
| ChaCha20 (1,262 decls, 47,872 lines) | `.export --jobs=12` | 32 | **33** | 36 | 34.8 | 38,212 | 1,450,667 | `33, 36, 32` |
| ChaCha20 (1,262 decls, 47,872 lines) | `.ldx --jobs=1` | 1,039 | **1,041** | 1,075 | 34.1 | 1,211 | 45,987 | `1041, 1039, 1075` |
| ChaCha20 (1,262 decls, 47,872 lines) | `.ldx --jobs=12` | 29 | **33** | 33 | 34.8 | 38,212 | 1,450,667 | `33, 33, 29` |
| BB5 47M (1,591 decls, 102,448 lines) | `.export --jobs=1` | 2,647 | **2,661** | 2,677 | 64.1 | 598 | 38,500 | `2661, 2647, 2677` |
| BB5 47M (1,591 decls, 102,448 lines) | `.export --jobs=12` | 67 | **70** | 71 | 81.4 | 22,714 | 1,463,543 | `71, 67, 70` |
| BB5 47M (1,591 decls, 102,448 lines) | `.ldx --jobs=1` | 2,652 | **2,658** | 2,662 | 63.5 | 598 | 38,543 | `2662, 2658, 2652` |
| BB5 47M (1,591 decls, 102,448 lines) | `.ldx --jobs=12` | 55 | **58** | 61 | 82.7 | 27,414 | 1,766,345 | `55, 61, 58` |
| Poseidon ZKP (2,145 decls, 157,487 lines) | `.export --jobs=1` | 3,397 | **3,426** | 3,563 | 68.8 | 626 | 45,968 | `3397, 3426, 3563` |
| Poseidon ZKP (2,145 decls, 157,487 lines) | `.export --jobs=12` | 185 | **196** | 236 | 189.3 | 10,939 | 803,505 | `236, 185, 196` |
| Poseidon ZKP (2,145 decls, 157,487 lines) | `.ldx --jobs=1` | 3,574 | **3,580** | 3,620 | 68.3 | 599 | 43,991 | `3580, 3620, 3574` |
| Poseidon ZKP (2,145 decls, 157,487 lines) | `.ldx --jobs=12` | 184 | **214** | 224 | 190.9 | 10,019 | 735,921 | `214, 224, 184` |
| Shor Quantum (2,848 decls, 213,194 lines) | `.export --jobs=1` | 2,953 | **3,061** | 3,076 | 61.1 | 930 | 69,648 | `3076, 2953, 3061` |
| Shor Quantum (2,848 decls, 213,194 lines) | `.export --jobs=12` | 206 | **224** | 276 | 195.7 | 12,710 | 951,759 | `276, 206, 224` |
| Shor Quantum (2,848 decls, 213,194 lines) | `.ldx --jobs=1` | 2,990 | **3,014** | 3,569 | 70.7 | 945 | 70,735 | `3569, 3014, 2990` |
| Shor Quantum (2,848 decls, 213,194 lines) | `.ldx --jobs=12` | 177 | **180** | 188 | 191.1 | 15,817 | 1,184,411 | `188, 177, 180` |

### Stage 15 End-to-End Batch `verify-all` & `audit` Benchmarks (31 Receipts, 209 Theorems, 8,297 Decls)

With the RC=1 in-place LDX1 exporter ([`Export.lean`](../trusted/lean/LeadinTrusted/Export.lean)), single-pass `auditBatch` ([`Audit.lean`](../trusted/lean/LeadinTrusted/Audit.lean)), and batched `leadin-audit --batch --export-ldx` → hardened `odin-kernel` in [`verify-all.odin`](../trusted/cli/verify_all.odin), full dual-kernel `verify-all` drops from `25.71 s` (Stage 14) to **3.94 s** (`--jobs=12`):

| Gate | Observed Value |
| :--- | :--- |
| CPU / Available RAM / Load1 | Apple M2 Pro (12 cores) / `5,361 MB` start (`5,047 MB` end) / `12.43` start (`17.54` end) |
| Rounds / A/B noise floor | 3 fresh processes each / `4,083 ms` (`5954, 4057, 4083`) vs `4,302 ms` (`4293, 4302, 4428`) on `verify-all --jobs=8` (`\|Δ\| = 219 ms`) |

| Suite Command | min (ms) | median (ms) | max (ms) | samples (ms) |
| :--- | ---: | ---: | ---: | :--- |
| `./build/leadin verify-all --jobs=12` (batch Seatbelt Lean build + `auditBatch` + LDX1 union export + `odin-kernel`) | 3,838 | **3,941** | 3,959 | `3959, 3838, 3941` |
| `./build/leadin verify-all --jobs=8` (same, 8 kernel threads; A/B medians `4,083–4,302 ms`) | 4,760 | **5,020** | 8,196 | `5020, 8196, 4760` |
| `./build/leadin audit` (102 Lean files preflighted + 31 receipts SHA-256) | 37 | **38** | 38 | `38, 37, 38` |

### Key Dual-Kernel Findings
- **Full 31/31 receipt coverage (209/209 audited theorems):** Arbitrary-precision `BigNat` arithmetic, UTF-8 `String.ofList` literal expansion, nested proof irrelevance, canonical `succ(max(...))` universe distribution, and structure-eta recursor reduction bring dual-kernel verification to **100% pass rate** across TinyQuery (25 targets), Odin stdlib crypto (ChaCha20, ML-DSA, `_subtle`), Poseidon2 BabyBear ZKP, BB(5) Champion, and Shor's algorithm — integrated directly into `leadin verify`, `leadin verify-all`, and `leadin audit` (`"dual_kernel"` receipt contract) and self-tested across **36 adversarial kernel checks** (`2 ms`).
- **6.5× faster end-to-end dual-kernel `verify-all` (3.94 s median):** Batching all 31 proof modules into one `Lean.importModules`, one O(|env|) `auditBatch`, one RC=1 in-place `LDX1` union export (`15.8 MB` / `8,297` decls), and one parallel `odin-kernel` check cuts full dual-kernel `verify-all` from `25.71 s` (Stage 14) to **`3.94 s`** (`build=149 ms`, `audit_export=1,805 ms`, `odin_kernel=1,897 ms`).
- **Sub-200 ms parallel replay across all flagship suites:** With `--jobs=12`, hardened `build/odin-kernel` checks Stage0 `LDX1` in **`17 ms`**, ChaCha20 in **`33 ms`** (**1.45M lines/sec**, **31.5× speedup** over 1 thread), BB5 47M (`1,591` decls, `102,448` lines) in **`58 ms`** (**1.77M lines/sec**, `82.7 MiB` peak RSS), Shor (`2,848` decls, `213,194` lines) in **`180 ms`** (**1.18M lines/sec**), and Poseidon ZKP in **`196–214 ms`**.

---

## Stage 16: Official Odin `core:crypto` SHA-256 & Curve25519 Field51 (33 Receipts, 233 Theorems, 9,129 Decls)

Stage 16 adds two unmodified official Odin standard-library cryptographic targets — **Target 32 (`CryptoVerified.SHA256Proof`)** over `core:crypto/sha2/sha2.odin` + `sha256_impl_hw_gen.odin` (10 theorems; `odin-kernel` replays `2,848` decls / `1,363` theorems) and **Target 33 (`CryptoVerified.Curve25519Proof`)** over `core:crypto/_fiat/field_curve25519/field51.odin` + `fiat.odin` under `--profile=sep-heap` with full pointer-aliasing and frame soundness (14 theorems; `odin-kernel` replays `3,890` decls / `2,254` theorems) — bringing the full dual-kernel corpus to **33/33 receipts, 233/233 theorems, and 9,129 union declarations** (`0 sorry`, `0 custom axioms`, `0 native_decide`).

Measured per [`AGENTS.md`](../AGENTS.md) §5 (fresh OS process per timed run, pre-run `vm_stat` + `load1` gate, per-run wall-clock watchdog, 3 interleaved A/B noise-floor rounds first):

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-13T10:01Z` |
| OS / CPU | macOS 26.3 (25D125) / Apple M2 Pro (12 cores) |
| Available RAM at gate | `9,627–10,202 MB` (gate refuses `< 2,048 MB`) |
| Load average (1 min) at gate | `20.55–23.04` (gate refuses `> 24.0`) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor (identical `./build/leadin audit`) | med A `46.7 ms` (`55.1, 46.3, 46.7`) vs. med B `46.2 ms` (`46.8, 46.2, 45.6`), `Δ = -0.5 ms (-1.1%)`, peak RSS `14.5 MB` |

| Suite Command | min (ms) | median (ms) | max (ms) | Peak RSS (MB) | samples (ms) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `./build/leadin audit` (108 files preflighted + 33 receipts SHA-256; internal audit `39 ms`) | 46.1 | **46.3** | 47.2 | 14.5 | `46.3, 46.1, 47.2` |
| `./build/leadin verify-all --jobs=12` (33 receipts, 233 theorems, 9,129 union decls; median round: `build=152 ms`, `audit_export=2,633 ms`, `odin_kernel=12,020 ms`) | 14,313.7 | **14,906.7** | 15,309.3 | 2,828.0 | `15309.3, 14906.7, 14313.7` |

- **Per-target dual-kernel receipt stats:** `sha256_receipt.json` replays `2,848` decls / `1,363` theorems; `curve25519_receipt.json` replays `3,890` decls / `2,254` theorems (`leadin verify` cold rebuild + dual-kernel replay: `25,964 ms`). The heavier `odin-kernel` time in the 33-target union (`12.02 s` vs. `1.90 s` in Stage 15) is dominated by Curve25519's 255-bit modular field multiplication/squaring and 32-byte pack/unpack proof terms in `SepHeap`.

---

## Stage 17: Official Odin `core:crypto` Poly1305 & X25519 (35 Receipts, 285 Theorems, 10,356 Decls)

Stage 17 adds two more unmodified official Odin standard-library cryptographic targets — **Target 34 (`CryptoVerified.Poly1305Proof`)** over `core:crypto/_fiat/field_poly1305/{field4344.odin,field.odin}` + `_fiat/fiat.odin` under `--profile=sep-heap --total-folds` (21 theorems over the radix-$2^{44}/2^{43}$ field mod $p = 2^{130} - 5$ with pointer-aliasing & frame soundness; `odin-kernel` replays `3,818` decls / `2,244` theorems) and **Target 35 (`CryptoVerified.X25519Proof`)** over `core:crypto/x25519/x25519.odin` (`_scalar_bit`, `_scalarmult`) + `core:crypto/_fiat/field_curve25519/{field.odin,field51.odin}` + `_fiat/fiat.odin` under `--profile=sep-heap --total-folds --mono=T=^field.Tight_Field_Element` (31 theorems: all field primitives, 250-bit addition-chain `fe_carry_sqrt_ratio_m1`, Fermat/Euler `fe_carry_inv`, Monocypher-to-RFC-7748 ladder step equivalence, full 255-iteration constant-time Montgomery ladder `_scalarmult` with 16-slot stack zeroization & frame soundness, and end-to-end RFC 7748 §5.2 Test Vector 1; `odin-kernel` replays `4,677` decls / `2,864` theorems) — plus `--profile-ms=<N>` per-declaration profiling and stall diagnostics in `trusted/odin-kernel/`, bringing the full dual-kernel corpus to **35/35 receipts, 285/285 theorems, and 10,356 union declarations** (`0 sorry`, `0 custom axioms`, `0 native_decide`).

Measured per [`AGENTS.md`](../AGENTS.md) §5 (fresh OS process per timed run, pre-run `vm_stat` + `load1` gate, per-run wall-clock watchdog, 3 interleaved A/B noise-floor rounds first):

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-14T17:30–17:35Z` |
| OS / CPU | macOS 26.3 (25D125) / Apple M2 Pro (12 cores) |
| Available RAM at gate | `5,211–7,652 MB` (gate refuses `< 2,048 MB`) |
| Load average (1 min) at gate | `21.13–23.9` (gate refuses `> 24.0`; enforced between `verify-all` rounds) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor (identical `./build/leadin audit`) | med A `31.2 ms` (`93.9, 31.2, 30.1`) vs. med B `29.4 ms` (`39.7, 29.4, 28.4`), `Δ = -1.7 ms (-5.6%)`, peak RSS `16.0 MiB` |

| Suite Command | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | samples (ms) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `./build/leadin audit` (114 files preflighted + 35 receipts SHA-256; internal audit `20 ms`) | 27.9 | **28.4** | 30.1 | 16.0 | `30.1, 27.9, 28.4` |
| `./build/leadin verify-all --jobs=12` (35 receipts, 285 theorems, 10,356 union decls; median round: `build=436 ms`, `audit_export=5,587 ms`, `odin_kernel=12,738 ms`) | 18,682.9 | **18,889.1** | 21,370.8 | 2,838.2 | `21370.8, 18889.1, 18682.9` |

- **Per-target dual-kernel receipt stats:** `poly1305_receipt.json` replays `3,818` decls / `2,244` theorems (`leadin verify`: `3.34 s` warm); `x25519_receipt.json` replays `4,677` decls / `2,864` theorems (`leadin verify`: `14.23 s` warm, `18.88 s` fresh build). Adding 52 new theorems and 1,227 union declarations across Poly1305 and full 255-bit X25519 added only **`0.72 s`** to `odin-kernel`'s median parallel replay (`12.74 s` vs. `12.02 s` in Stage 16), aided by `--profile-ms` bottleneck profiling.

---

## Stage 18: AEAD (`Poly1305Mac` + `ChaCha20-Poly1305` / `XChaCha20-Poly1305`), `Ed25519` (+ Stdlib Bug Proof), `ESVerified` (`tc39/test262`), & `odin-kernel` 5.1× Speedup (39 Receipts, 379 Theorems, 14,378 Decls)

Stage 18 integrates four independently verified tracks across the full dual-kernel pipeline (`0 sorry`, `0 custom axioms`, `0 native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only):

- **Track 1 — Poly1305 MAC & ChaCha20-Poly1305 / XChaCha20-Poly1305 AEAD (`CryptoVerified.Poly1305MacProof` + `CryptoVerified.ChaCha20Poly1305Proof`, 35 theorems):**
  - **Target 36 (`poly1305_mac_receipt.json`, 12 theorems):** Full streaming `core:crypto/poly1305/poly1305.odin` (`init`, `_blocks`, `update`, chunk-invariant streaming equivalence, `final`, `sum`, `verify`, `reset`) + RFC 8439 §2.5.2 `sum`/`verify`/forged-tag rejection (`odin-kernel`: `4,769` decls / `2,985` theorems; `leadin verify`: `3,480 ms` warm).
  - **Target 37 (`chacha20poly1305_receipt.json`, 23 theorems):** Unmodified `core:crypto/chacha20poly1305/chacha20poly1305.odin` + `chacha20/{chacha20,chacha20_impl}.odin` + `_chacha20/chacha20.odin` + `_chacha20/ref/chacha20_ref.odin` + `poly1305` + `field_poly1305` + `fiat.odin` (`_validate_common_slice_sizes`, `init`, `init_xchacha`, `reset`, `_chacha20.{init,seek,check_counter_limit,reset}`, `ref.{quarter_round,hchacha20,stream_blocks}`, `_update_mac_pad16`, end-to-end ChaCha20-Poly1305 & XChaCha20-Poly1305 seal/open/roundtrip/forged-tag rejection, RFC 8439 §2.3.2 block / §2.4.2 encrypt / §2.8.2 seal-open-forged vectors, and `draft-irtf-cfrg-xchacha` §2.2.1 HChaCha20 subkey vector; `odin-kernel`: `6,374` decls / `4,290` theorems; `leadin verify`: `11,168 ms` warm).
- **Track 2 — Ed25519 Twisted Edwards Curve (`ed25519_receipt.json`, `CryptoVerified.Ed25519Proof`, 34 theorems):** All 17 standalone procedures of unmodified official Odin `core:crypto/_edwards25519/edwards25519.odin` (46 procedures captured transitively with `field_curve25519/{field.odin,field51.odin}` + `fiat.odin` under `--profile=sep-heap --mono=T=^field.Tight_Field_Element`), proving extended-coordinate twisted Edwards group laws mod $2^{255}-19$, `ge_*` heap/frame specs, small-order vectors, RFC 8032 basepoint encode/decode round-trip, and **`ed25519_ge_bytes_noncanonical_bug_spec`** — a machine-checked counterexample proving a real bug in unmodified official Odin stdlib `edwards25519.odin:183` where `ge_bytes` on an unreduced $-0$ limb representation emits non-canonical sign-bit encoding `0100...0080`, which `ge_set_bytes` subsequently rejects (`odin-kernel`: `6,013` decls / `3,681` theorems; `leadin verify`: `5,220 ms` warm).
- **Track 3 — `odin-kernel` Replay & Crypto Proof Term Optimization (`-234` net LOC, 5.14× faster 35-target replay):** 32-bit hash-tagged `HT_U32_Slot` open-addressing tables with `#force_inline` lookups and `hash_mix` avalanche, per-declaration `unfold_cache` for polymorphic `delta_unfold` and single-rule recursor templates, `whnf_cache` fast paths in `whnf_ctor_view`/`.Proj`/`whnf_core`, unified arg-stack `whnf_core` eliminating throwaway intermediate `k_app_spine` interning during beta/zeta/proj/iota/delta reduction, `.BVar` fast-path in `instantiate_rec`/`instantiate_rev_rec`, and deduplicated/factored `Curve25519Proof`/`X25519Proof`/`Poly1305Proof` limb helpers (`-642` LOC in `X25519Proof.lean`). On the 35-target Stage 17 baseline (`10,356 -> 10,073` union decls, `30.13 -> 25.75 MiB` LDX1), `odin-kernel --jobs=12` drops **5.14×** (`12,488 ms -> 2,428 ms`) and total `verify-all --jobs=12` drops **3.03×** (`16,968.1 ms -> 5,602.1 ms`, peak RSS `2,727.0 -> 1,782.2 MiB`).
- **Track 4 — `ESVerified` ECMAScript ECMA-262 Core (`es_core_receipt.json`, `ESVerified.Proof`, 25 theorems + 545/545 `tc39/test262` assertions):** 23 Odin procedures in `examples/es/es_core.odin` covering IEEE-754 `es_is_nan`/`es_is_zero`, ECMA-262 §6.1.6.1.13 `Number::equal`, §7.2.10 `SameValue` & §7.2.11 `SameValueZero` equivalence relations/hierarchy, §7.1.6–§7.1.12 `ToUint32`/`ToInt32`/`ToUint16`/`ToInt16`/`ToUint8`/`ToInt8`/`ToUint8Clamp` round-half-to-even conversions, §6.1.6.1.2 & §6.1.6.1.17–22 bitwise/shift ops, and §11.1.4 UTF-16 surrogate pair bijection & `CodePointAt` (`odin-kernel`: `3,484` decls / `1,915` theorems; `leadin verify`: `1,684 ms` warm), differentially tested against **545/545** curated official `tc39/test262` @ `e4a5a93b463b` assertions under `odin -o:none` and `odin -o:speed` ([`tests/differential/run_es_test262.sh`](../tests/differential/run_es_test262.sh)).

Measured per [`AGENTS.md`](../AGENTS.md) §5 (fresh OS process per timed run, pre-run `vm_stat` + `load1` gate, per-run process-group RSS cap + wall-clock watchdog, 3 interleaved A/B noise-floor rounds on two identical copies of `./build/leadin` first):

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-15T20:16:33Z–20:17:29Z` |
| OS / CPU | macOS 26.3 (25D125) / Apple M2 Pro (12 cores) |
| Available RAM at gate | `6,133–6,762 MB` (gate refuses `< 2,048 MB`) |
| Load average (1 min) at gate | `5.35–8.06` (gate refuses `> 24.0`) |
| Watchdog caps | Process-group RSS cap `8,192 MiB`; wall timeout `60 s` (`audit`), `600 s` (`verify-all`) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor (identical `./build/leadin audit` copies) | med A `31.9 ms` (`746.3, 31.9, 30.3`, round 1 cold codesign cache) vs. med B `30.6 ms` (`680.5, 30.3, 30.6`), `Δ = +1.2 ms`, peak RSS `19.6 MiB` |

| Suite Command | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | samples (ms) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `./build/leadin audit` (127 files preflighted + 39 receipts SHA-256; internal audit `24 ms`, unified `tcb_sha256=538f045c77af`) | 29.8 | **30.0** | 30.4 | 19.5 | `30.0, 30.4, 29.8` |
| `./build/leadin verify-all --jobs=12` (39 receipts, 379 theorems, 14,378 union decls; median round: `build=509 ms`, `audit_export=5,308 ms`, `odin_kernel=11,807 ms`) | 16,892.4 | **17,752.8** | 19,655.9 | 2,257.6 | `16892.4, 17752.8, 19655.9` |

- **Scaling takeaway:** Despite expanding the dual-kernel corpus by **+4 targets (`35 -> 39`), +94 audited theorems (`285 -> 379`, +33.0%), and +4,022 union declarations (`10,356 -> 14,378`, +38.8%)** — including full 255-bit Ed25519 twisted Edwards arithmetic, streaming Poly1305 MAC, full ChaCha20-Poly1305 / XChaCha20-Poly1305 AEAD, and ECMA-262 float/UTF-16 proofs — end-to-end `verify-all --jobs=12` finishes **faster** than Stage 17 (`17,752.8 ms` vs. `18,889.1 ms` median; `odin_kernel` `11,807 ms` vs. `12,738 ms`) while cutting peak RSS by **20.5%** (`2,257.6 MiB` vs. `2,838.2 MiB`).

---

## Stage 19: Unmodified TinyQuery Deep Verification (`uop`, `temporal`, `s3/sigv4`, `schema`, Parquet `DELTA_BINARY_PACKED` & `Zstd` + 11 Machine-Checked Bug Counterexamples) (46 Receipts, 487 Theorems, 18,751 Decls)

Stage 19 integrates four independently verified tracks targeting unmodified production TinyQuery Odin modules across the full dual-kernel pipeline (`0 sorry`, `0 custom axioms`, `0 native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only, **0-byte unintended drift** across all 46 `*Captured.lean` files, `36/36` `odin-kernel --self-test`, `36/36` adversarial negative tests, and `545/545` `tc39/test262` differential assertions):

- **Track 1 — TinyQuery Parquet Zstd (`stage19_zstd_receipt.json`, `TinyQueryVerified.Stage19ZstdProof`, 27 theorems, 13 procs):** Unmodified `runtime/parquet/zstd.odin` + `parquet.odin` (`highest_bit_u32`, `zstd_u16le`, `load_u64_le`, `fwd_peek`, `rev_refill`, `rev_read_fast`, `rev_read`, `rev_init`, `fse_build_rle`, `fse_build`, `fse_read_table`, `huff_build`, `huff_read_table`; `odin-kernel`: `4,941` decls / `3,088` theorems). Universally proves both `#no_bounds_check` sites safe (`zstd.odin:155` `rev_refill`, `zstd.odin:332` zero-fuel Kraft `↔` soundness/completeness for `huff_build`) and proves **3 real bugs in unmodified `zstd.odin:196,213`** where `fse_build` accepts `log ∈ {1, 3}` with even `step ∈ {4, 8}`, trapping `pos = 0` while passing `pos != 0` (`fse_build_log1_stale_corruption_bug`, `fse_build_log1_shift_ub_bug`, `fse_build_log3_shift_ub_bug`).
- **Track 2 — TinyQuery Parquet `DELTA_BINARY_PACKED` (`stage19_delta_receipt.json`, `TinyQueryVerified.Stage19DeltaProof`, 18 theorems, 7 procs):** Unmodified `runtime/parquet/encodings.odin` + `parquet.odin` under `--profile=sep-heap` (`uvarint`, `read_uvarint_at`, `read_zigzag_at`, `load_u64_le`, `load_u64_padded`, `read_bits_u64`, `decode_delta_binary_packed_raw`; 3 `#no_bounds_check` sites `encodings.odin:36,81,85`; `odin-kernel`: `4,928` decls / `3,108` theorems). Proves full `i64`/`i32` encode/decode round-trip, heap framing, `is_i32` wraparound, and **4 real bugs in unmodified `encodings.odin`**:
  1. `decode_delta_bug_neg_block_size_subslice_ub` (`encodings.odin:52-56,77`: `block_size_u = 2^64-8` → `mini_bytes = -1` → `.ub "slice low > high"`),
  2. `decode_delta_bug_neg_block_size_wrap_bypass` (`encodings.odin:52-56,81-94`: `block_size_u = 0xC000000000000000` → `emitted` wraps mod `2^64`, returning `true` with stale untouched `out[1]`),
  3. `decode_delta_bug_mul_overflow_oob_read` (`encodings.odin:40,75-85`: `block_size = 0x7bdef7bdef7bdef8`, `bw = 62` → `vals_per_mini * 62 ≡ +16`, bypassing check → `#no_bounds_check` `mini[15]` OOB read),
  4. `decode_delta_bug_mul_overflow_silent_corrupt` (`encodings.odin:75-94`: `block_size = 2^61`, `bw = 64` → `2^61 * 64 ≡ 0`, silently fabricating `[42, 52, 62]` from 0 payload bytes).
- **Track 3 — TinyQuery `uop/{dpccp,fingerprint,canonical}` (35 theorems, 7 procs across 3 receipts):**
  - `stage19_dpccp_receipt.json` (`Stage19DpccpProof`, 11 theorems, `3,111` decls / `1,637` theorems): `uop/dpccp.odin:dpccp_neighbors` exact neighbor bitmask, UB-freedom, disjointness, monotonicity/antimonotonicity, union/empty/singleton/full-exclusion, and nil trap.
  - `stage19_fingerprint_receipt.json` (`Stage19FingerprintProof`, 13 theorems, `2,389` decls / `1,131` theorems): `uop/fingerprint.odin:{hash_str,hash_u64}` + `core:hash/hash.odin:fnv64a` streaming/append composition, step injectivity, delimiter separation, lo/hi split, and golden vectors.
  - `stage19_canonical_receipt.json` (`Stage19CanonicalProof`, 11 theorems, `2,853` decls / `1,482` theorems): `uop/canonical.odin:{decimal_rescale,trim_decimal,less_side}` + `uop/ops.odin` idempotence, golden vectors, and **3 real bugs in unmodified `canonical.odin:49-51`** (`decimal_rescale_negative_bound_bypass_bug`, `decimal_rescale_negative_signed_overflow_bug` flipping `-340282366920938463463374607431 * 10^9` to `+768211456`, and `decimal_rescale_scale_diff_overflow_bug` wrapping `2^62 - (-2^62)` to 0 iterations).
- **Track 4 — TinyQuery `runtime/temporal/temporal.odin` (100%) & `runtime/s3/sigv4.odin` + `schema/schema.odin` (28 theorems, 10 procs across 2 receipts):**
  - `stage19_temporal_receipt.json` (`Stage19TemporalProof`, 13 theorems, `3,242` decls / `1,881` theorems): all 6/6 procedures in `temporal.odin` (`is_digit`, `is_digits`, `is_date`, `is_time`, `is_zero_offset`, `normalize_timestamp`), proving exact normalization, canonical shape, non-matching preservation, and idempotence.
  - `stage19_sigv4_receipt.json` (`Stage19Sigv4Proof`, 15 theorems, `3,737` decls / `2,298` theorems): `sigv4.odin:{parse_amz_unix,trim_header_val,find_hdr}` + `schema.odin:days_from_civil`, proving Howard Hinnant Gregorian civil-days equivalence, header normalization idempotence/size bound, and **the invalid-calendar bug (`schema_days_from_civil_invalid_date_bug`, `parse_amz_unix_invalid_calendar_bug`)** where `sigv4.odin:200-207` + `schema.odin:205-208` discard the error from `datetime.components_to_ordinal`, silently mapping invalid dates (`19000229T000000Z`, `20230229T000000Z`, `20240431T000000Z`) to `(-62135683200, true)` (`0000-12-31`), plus leap-second collision `19700101T235960Z -> (86400, true)`.

Measured per [`AGENTS.md`](../AGENTS.md) §5 (fresh OS process per timed run, pre-run `vm_stat` + `load1` gate, per-run process-group RSS cap + wall-clock watchdog, 3 interleaved A/B noise-floor rounds on two identical copies of `./build/leadin` first):

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-15T23:13:09Z–2026-12-15T23:16:19Z` |
| OS / CPU | macOS 26.3 (25D125) / Apple M2 Pro (12 cores) |
| Available RAM at gate | `2,618–3,138 MB` (gate refuses `< 2,048 MB`) |
| Load average (1 min) at gate | `11.25–13.34` (gate refuses `> 24.0`) |
| Watchdog caps | Process-group RSS cap `8,192 MiB`; wall timeout `60 s` (`audit`), `600 s` (`verify-all`) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor (identical `./build/leadin audit` copies) | med A `254.0 ms` (`774.6, 254.0, 248.1`, round 1 cold codesign cache) vs. med B `250.6 ms` (`681.8, 250.6, 240.0`), `Δ = +3.4 ms`, peak RSS `22.9 MiB` |

| Suite Command | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | samples (ms) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `./build/leadin audit` (148 files preflighted + 46 receipts SHA-256; internal audit `101–119 ms`, unified `tcb_sha256=24004da5de52`) | 213.1 | **231.0** | 239.3 | 23.7 | `239.3, 213.1, 231.0` |
| `./build/leadin verify-all --jobs=12` (46 receipts, 487 theorems, 18,751 union decls; median round: `build=450 ms`, `audit_export=19,999 ms`, `odin_kernel=39,462 ms`, internal `total=60,289 ms`) | 59,570.0 | **60,481.4** | 66,759.3 | 1,295.4 | `66759.3, 60481.4, 59570.0` |

- **Scaling & load note:** Adding **+7 TinyQuery targets (`39 -> 46`), +108 audited theorems (`379 -> 487`, +28.5%), and +4,373 union declarations (`14,378 -> 18,751`, +30.4%)** — including heavy `SepHeap` Parquet `DELTA_BINARY_PACKED` (`4,928` decls) and Zstd/Huffman/FSE (`4,941` decls) proof terms — runs end-to-end dual-kernel `verify-all --jobs=12` in **`60.48 s` median** under elevated box load (`load1 = 11.25–13.34`, `avail = 2.6–3.1 GB`), while keeping peak process-group RSS at just **`1,295.4 MiB`** (well below the `8,192 MiB` cap).

---

## Stage 20: All 11 Stage 19 TinyQuery Bugs Patched & Proved Fixed + 8 New TinyQuery Targets (`uop`, `s3/xml`, `parquet/footer_bounds`, `schema/admit`, `parquet/columns`, `parquet/thrift`) + `cur_loop_post` TCB Soundness Fix (54 Receipts, 601 Theorems, 20,769 Decls)

Stage 20 integrates four independently verified tracks across the full dual-kernel pipeline (`0 sorry`, `0 custom axioms`, `0 native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only, **0-byte unintended code drift** across all 54 `*Captured.lean` files — only the expected `encodings.odin` source-hash header refresh on `Stage4/ParquetVarintCaptured.lean` & `Stage9/ReadBitsCaptured.lean`, `36/36` `odin-kernel --self-test`, `36/36` adversarial negative tests, and `545/545` `tc39/test262` differential assertions), alongside a TCB soundness fix in `trusted/odin-capture/` (`cur_loop_post` save/restore so `continue` inside C-style `for init; cond; post` executes `fs.post` before `LoopStep.cont`), fail-closed `.OPAQUE` unread `map`/`[dynamic]` struct fields, erased `context.{allocator,temp_allocator}` default parameters, sequential enum discriminants, `ci.is_string` local const lowering, fixed-array range loops, and pure stdlib models (`strings.{index,last_index,last_index_byte,has_prefix,contains_any,write_bytes}`, `strconv.parse_u64`, `utf8.encode_rune`, `rune`/`u64ToI32`):

- **Track 1 — All 11 Stage 19 TinyQuery Bugs Patched & Upgraded to Machine-Checked Fix-Correctness Proofs (4 upgraded receipts, 76 theorems, `+5` net theorems, `-656` net LOC):**
  - `stage19_zstd_receipt.json` (`Stage19ZstdProof`, 30 theorems, `4,931` decls / `3,083` theorems): `fse_build` now enforces RFC 8878 `[5, 9]` accuracy log, `len(norm) <= 256`, `c >= -1`, `total + int(c) <= size`, and `total == size`; proves odd coprime step and upgrades all 3 `log ∈ {1, 3}` bugs to `fse_build_{log1_stale_corruption,log1_shift_ub,log3_shift_ub}_fixed`.
  - `stage19_delta_receipt.json` (`Stage19DeltaProof`, 18 theorems, `4,833` decls / `3,043` theorems): `decode_delta_binary_packed_raw` validates header bounds in `u64` and checks overflow-free `vals_per_mini / 8 > (len(data) - pos^) / w` before computing `mini_bytes`; **`safeHeaderRange` completely deleted** from `decode_delta_eq_ref` & both `i64`/`i32` roundtrips (`-611` LOC), and all 4 bugs upgraded to `decode_delta_fix_*`.
  - `stage19_canonical_receipt.json` (`Stage19CanonicalProof`, 12 theorems, `2,995` decls / `1,590` theorems): `decimal_rescale` computes exact unsigned `u64(to) - u64(from)` and checks symmetric `max_pre` before `out *= 10`; proves **unconditional universal signed exactness** `decimal_rescale_exact` over all `(u : I128, from_, to : I64)` and upgrades all 3 overflow/bound-bypass bugs to `*_fixed`.
  - `stage19_sigv4_receipt.json` (`Stage19Sigv4Proof`, 16 theorems, `3,711` decls / `2,271` theorems): adds `schema.days_from_civil_checked` checking `int(err) != 0` from `datetime.components_to_ordinal` and checks it in `parse_amz_unix`; proves universal `parse_amz_unix_rejects_non_calendar` (full iff with `isAmzValidCalendar`), rejecting `19000229T000000Z`, `20230229T000000Z`, and `20240431T000000Z`.
- **Track 2 — TinyQuery `uop/{cse,join_elim,prune}.odin` (3 new receipts, 48 theorems, 17 procs):**
  - `stage20_cse_receipt.json` (`Stage20CseProof`, 13 theorems, `2,697` decls / `1,410` theorems): `is_pure_func`, `is_core_agg`, `is_ident_name` exactness, case-insensitivity, length bounds, and disjointness.
  - `stage20_join_elim_receipt.json` (`Stage20JoinElimProof`, 21 theorems, `2,828` decls / `1,510` theorems): `split_alias`, `scan_parts`, `has_alias_prefix`, `has_alias_ref`, `count_cols`, `name_prefix`, `table_name`, `table_alias`, and `strings_has_prefix` — plus **machine-checked bugs/counterexamples in unmodified `join_elim.odin`**: `scan_parts` vs `table_alias` divergence on `"f() AS t(a)"`, lowercase `"orders as o"` unsplit, `has_alias_prefix(".id", "") = true`, and `has_alias_ref` case-sensitivity undercount (`"C.id"`), string-literal false positive (`"'c.id'"`), and trailing-dot (`"c."`).
  - `stage20_prune_receipt.json` (`Stage20PruneProof`, 14 theorems, `2,593` decls / `1,362` theorems, 1 `#no_bounds_check` site certified at `strings.odin:616`): `name_matches` equivalence & cross-table collision (`"t1.id" ~ "t2.id"`), `order_key` non-idempotence (`"x ASC DESC"`) & lowercase/`NULLS LAST` unstripped, `last_segment`, `is_star`, and `strings_has_suffix`.
- **Track 3 — TinyQuery `runtime/s3/xml.odin` & `runtime/parquet/footer_bounds.odin` (2 new receipts, 26 theorems, 8 procs):**
  - `stage20_s3_xml_receipt.json` (`Stage20S3XmlProof`, 18 theorems, `3,804` decls / `2,117` theorems): `xml_escape`, `xml_unescape`, universal `xml_unescape (xml_escape s) = s` round-trip, `xml_next_tag` termination/shrink, `strip_etag_quotes`, `parse_s3_error`, `xml_is_truncated` — plus **machine-checked bugs in unmodified `xml.odin`**: `xml_unescape` (`xml.odin:41-43`) accepting non-XML `+`/`_` & UTF-16 surrogates, `strip_etag_quotes` (`xml.odin:94-98`) non-idempotent on 3 classes, and 5 `xml_next_tag` (`xml.odin:75-89`) parser flaws (garbage `<Code/foo>`, attribute `>` truncation, nested same-name break, `</Code >` rejection, XML comment spoofing).
  - `stage20_footer_bounds_receipt.json` (`Stage20FooterBoundsProof`, 8 theorems, `3,010` decls / `1,652` theorems): `single_parquet_scan_path` exactness/glob-rejection (`*`/`?`/`[`) & `find_leaf_index` first-match spec — plus **edge cases at `footer_bounds.odin:234-242,:291`** (asymmetric whitespace, uppercase `READ_PARQUET`, and `AS t` aliases).
- **Track 4 — TinyQuery `schema/admit.odin`, `runtime/parquet/columns.odin` + `eval`, & `runtime/parquet/thrift.odin` (3 new receipts, 35 theorems, 15 procs):**
  - `stage20_admit_receipt.json` (`Stage20AdmitProof`, 9 theorems, `1,810` decls / `849` theorems): `key_kind_name`, `table_rewrite_bytes` + **real signed `i64` multiplication overflow bug at `admit.odin:78`** bypassing `max_rewrite_bytes` budget & SQLite `a.rewrite_bytes > 0` dedup (`rows=2^57 => -2^63`, `rows=2^58 => 0`, `10^12 * 10^7 => -8446744073709551616`).
  - `stage20_columns_receipt.json` (`Stage20ColumnsProof`, 11 theorems, `2,608` decls / `1,332` theorems): `widen_vector_kind` commutative/idempotent lattice laws, `eval_last_segment`, and `ref_reads`.
  - `stage20_thrift_core_receipt.json` (`Stage20ThriftCoreProof`, 15 theorems, `3,723` decls / `2,063` theorems): all 10 `CReader` core procs (`creader`, `cfail`, `read_byte`, `read_bytes`, `read_varint`, `read_zigzag`, `read_i32`, `read_binary`, `struct_begin`, `struct_end`) + **2 real bugs in unmodified `thrift.odin:37-50`**: `read_bytes` signed `r.pos + n` overflow bypassing truncation to trigger `.ub "slice low > high"` via a 9-byte `read_binary` attacker payload (`#[0xff]*8 ++ #[0x7f]`), and `read_varint` 10th-byte silent high-bit truncation (`#[0x80]*9 ++ #[0x02] => (0, .None)`).

Measured per [`AGENTS.md`](../AGENTS.md) §5 (fresh OS process per timed run, pre-run `vm_stat` + `load1` gate, per-run process-group RSS cap + wall-clock watchdog, 3 interleaved A/B noise-floor rounds on two identical copies of `./build/leadin` first):

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-16T03:55:42Z–2026-12-16T03:56:50Z` |
| OS / CPU | macOS 26.3 (25D125) / Apple M2 Pro (12 cores) |
| Available RAM at gate | `5,099–5,909 MB` (gate refuses `< 2,048 MB`) |
| Load average (1 min) at gate | `5.12–8.15` (gate refuses `> 24.0`) |
| Watchdog caps | Process-group RSS cap `8,192 MiB`; wall timeout `60 s` (`audit`), `600 s` (`verify-all`) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor (identical `./build/leadin audit` copies) | med A `48.5 ms` (`621.3, 48.5, 42.9`, round 1 cold codesign cache) vs. med B `42.8 ms` (`313.1, 42.8, 42.5`), `Δ = +5.6 ms`, peak RSS `25.4 MiB` |

| Suite Command | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | samples (ms) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `./build/leadin audit` (172 files preflighted + 54 receipts SHA-256; internal audit `35–38 ms`, unified `tcb_sha256=f1cb73561afc`) | 41.6 | **42.5** | 45.3 | 25.3 | `45.3, 41.6, 42.5` |
| `./build/leadin verify-all --jobs=12` (54 receipts, 601 theorems, 20,769 union decls; median round: `build=419 ms`, `audit_export=10,755 ms`, `odin_kernel=10,974 ms`, internal `total=22,301 ms`) | 20,294.8 | **22,329.8** | 23,130.8 | 2,150.0 | `23130.8, 22329.8, 20294.8` |

- **Scaling takeaway:** Across **54 verified receipts, 601 audited theorems (+114 over Stage 19, +23.4%), and 20,769 union declarations (+2,018, +10.8%)**, full end-to-end Seatbelt Lean audit + LDX1 union export + parallel `odin-kernel --jobs=12` replay completes in **`22.33 s` median** (`odin_kernel` alone `10.97 s` for 20,769 decls) with `2,150.0 MiB` peak RSS, while cryptographic CI `./build/leadin audit` preflights all 172 Lean files and verifies all 54 SHA-256 receipts in **`42.5 ms` median** (`36 ms` internal).

---

## Stage 21: All 4 Stage 20 TinyQuery Bugs Patched & Proved Fixed + 9 New TinyQuery Targets (`wcoj`, `wcoj_order`, `hive`, `migrate`, `ddl`, `placement`, `scheduler`, `capability`, `keys`) (63 Receipts, 705 Theorems, 22,893 Decls)

Stage 21 integrates four independently verified tracks across the full dual-kernel pipeline (`0 sorry`, `0 custom axioms`, `0 native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only, **0-byte unintended code drift** across all 63 `*Captured.lean` files — only the expected `thrift.odin` patch refresh on `Stage5/ThriftCaptured.lean` & `Stage5/ThriftProof.lean`, `36/36` `odin-kernel --self-test`, `36/36` adversarial negative tests, and `545/545` `tc39/test262` differential assertions), alongside fail-closed TCB extensions in `trusted/lean/LeadinTrusted/Semantics.lean` and `trusted/odin-capture/` (`U128` 128-bit unsigned arithmetic/casts, read-only `[dynamic]T` struct fields with `readonly_dyn = true`, left-to-right `hoist_mut_expr` for `Selector_Expr` and non-mutating `Call_Expr` arguments, `lean_ident` in `make_lean_name`, `strconv.parse_i64`, `odinHexDecodeSequence`, read-only `[E]string`/`[E1][E2]string` enum tables, labeled `break <label>`, `odinString{Contains,ToUpper,Join,Concatenate}`, `slice.contains`, non-nullable slice compound literals, unread scalar `^T`/`[]^T` struct fields as `.OPAQUE` + `== nil`/`!= nil`, and loop-return bool `decide` wrapping):

- **Track 1 — Stage 20 TinyQuery Bugfixes Patched & Upgraded to Machine-Checked Fix-Correctness Proofs (4 upgraded Stage 20 receipts, 62 theorems + `Stage5/ThriftProof` refreshed on patched `thrift.odin`, 8 theorems):**
  - `stage20_admit_receipt.json` (`Stage20AdmitProof`, 8 theorems, `2,334` decls / `1,176` theorems): `schema/admit.odin:table_rewrite_bytes` saturates positively at `max(i64)`; proves universal `table_rewrite_bytes_exact_saturating`, universal overflow-free `table_rewrite_bytes_monotone`, and `table_rewrite_bytes_overflow_saturates_fix`.
  - `stage20_thrift_core_receipt.json` (`Stage20ThriftCoreProof`, 15 theorems, `3,804` decls / `2,139` theorems) & `stage5_thrift_receipt.json` (`Stage5.ThriftProof`, 8 theorems, `2,930` decls / `1,497` theorems): `runtime/parquet/thrift.odin` uses overflow-free `read_bytes` bounds and rejects 10th-byte `read_varint` overflow (`shift == 63 && b > 1`); proves universal `read_bytes_no_ub`, `read_bytes_signed_overflow_rejected_fix`, `read_varint_rejects_overflow_10th_byte`, and `read_binary_truncated_and_overflow_rejected_fix`.
  - `stage20_join_elim_receipt.json` (`Stage20JoinElimProof`, 21 theorems, `2,978` decls / `1,623` theorems): `uop/join_elim.odin` guards empty `alias` and trailing-dot `"c."`, matches ASCII case-insensitively in `has_alias_ref`, and aligns `scan_parts` with `table_name`/`table_alias`; proves `scan_parts_agrees_with_table_alias`, universal `has_alias_prefix_empty_false`, unconditional `has_alias_prefix_implies_ref`, and `has_alias_ref_case_and_trailing_dot_fix`.
  - `stage20_s3_xml_receipt.json` (`Stage20S3XmlProof`, 18 theorems, `3,839` decls / `2,145` theorems): `runtime/s3/xml.odin` rejects non-XML `'+'`/`'_'`/`0`/surrogates/`> 0x10FFFF` in `xml_unescape` and requires `'>'` immediately after `'/'` in `xml_next_tag`; proves `xml_unescape_rejects_non_xml_numeric_and_surrogates`, preserves universal `xml_unescape_xml_escape_roundtrip`, and proves `xml_next_tag_rejects_slash_in_name`.
- **Track 2 — TinyQuery WCOJ Bounds & Shard-Masked L1 (`uop/wcoj.odin`, `tinybound/wcoj_order.odin`, 2 new receipts, 32 theorems, 9 procs):**
  - `stage21_wcoj_receipt.json` (`Stage21WcojProof`, 19 theorems, `2,842` decls / `1,576` theorems): `isqrt_u128`, `isqrt`, `agm_bound_triangle` (unconditionally exact & symmetric across all `i64`), `uf_find_int` forest & path-halving invariants + **real bugs proved**: `isqrt_u128(2) = 2` (`4 > 2`, non-monotone `isqrt_u128(2) > isqrt_u128(3)`), `isqrt(n) = n` for `n < 0`, and 3 `uf_find_int` OOB `.ub` bugs (`x < 0`, `x >= len(parent)`, corrupt `parent[cur]`).
  - `stage21_wcoj_order_receipt.json` (`Stage21WcojOrderProof`, 13 theorems, `3,624` decls / `2,003` theorems): `shard_mask_rank`, `shard_cell_at`, `shard_masked_l1` saturation exactness/monotonicity/overflow-freedom (`2 * i64MaxInt` safe) + negative-fallback early-return and corrupt-profile OOB witnesses.
- **Track 3 — TinyQuery Hive Partitions, Schema Migration & DDL (`schema/{hive,migrate,ddl}.odin`, 3 new receipts, 28 theorems, 11 procs):**
  - `stage21_hive_receipt.json` (`Stage21HiveProof`, 11 theorems, `2,763` decls / `1,426` theorems): `hive_decode`, `hive_value_type`, `hive_merge_type` semilattice laws + **real bugs proved**: `hive_decode` `'+' -> ' '` corruption & non-idempotence (`"+42" -> " 42"`, demoting `.INT` to `.TEXT`), and `hive_value_type` accepting `'_'` digit separators (`"2024_01"` as `.INT`).
  - `stage21_migrate_receipt.json` (`Stage21MigrateProof`, 12 theorems, `2,843` decls / `1,472` theorems): `safe_widening` partial order, `find_col`, `key_eq`, `find_key`, `index_eq`, `find_index` + **real bugs proved**: lossy `safe_widening` edges (`BIGINT -> FLOAT` at `2^53 + 1`, `DECIMAL -> FLOAT`, `BYTES -> TEXT`), `key_eq` asymmetry on duplicate columns & case sensitivity, and `index_eq` non-transitivity via empty `name == ""` wildcard.
  - `stage21_ddl_receipt.json` (`Stage21DdlProof`, 5 theorems, `2,582` decls / `1,279` theorems): all 60 `(Type_, dial_Dialect)` `ddl_type` entries, ASCII non-emptiness, injectivity/collisions, and `is_single_pk_col`.
- **Track 4 — TinyQuery Placement, Scheduler, Capability & Keys (`placement/placement.odin`, `uop/{scheduler,keys}.odin`, `codegen/capability.odin`, 4 new receipts, 45 theorems, 11 procs):**
  - `stage21_placement_receipt.json` (`Stage21PlacementProof`, 9 theorems, `1,563` decls / `711` theorems): `pulls` exactness, monotonicity, `budget.bytes <= 0` unlimited boundary, negative `stated` bypass, and `budget.ops` independence.
  - `stage21_scheduler_receipt.json` (`Stage21SchedulerProof`, 10 theorems, `2,709` decls / `1,426` theorems): `order_cross_count` exactness/bounds/monotonicity + 70-node/extreme-ID UB-freedom, `order_before` strict total order + **real bug proved**: `order_cross_count` empty-slice `order[1:]` `.ub "slice low > high"` panic.
  - `stage21_capability_receipt.json` (`Stage21CapabilityProof`, 8 theorems, `2,639` decls / `1,366` theorems): `has_nulls_order` exactness/case-insensitivity + **real bugs proved**: substring false positives (`"my_nulls first_col"`, `"'NULLS FIRST'"`) and multi-space/tab whitespace false negatives (`"x NULLS  FIRST"`, `"x NULLS\tLAST"`).
  - `stage21_keys_receipt.json` (`Stage21KeysProof`, 18 theorems, `3,232` decls / `1,669` theorems): `qual_matches`, `column_matches`, `column_belongs_to`, `column_belongs_to_any`, `covers_key`, `column_ref`, `is_const` + **real bugs proved**: `covers_key` vacuous empty-key match, self-join tautology (`t.id = t.id`), trailing-dot RHS (`t.id = o.`), and empty-prefix / schema-qualified asymmetry.

Measured per [`AGENTS.md`](../AGENTS.md) §5 (fresh OS process per timed run, pre-run `vm_stat` + `load1` gate, per-run process-group RSS cap + wall-clock watchdog, 3 interleaved A/B noise-floor rounds on two identical copies of `./build/leadin` first):

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-16T07:12:13Z–2026-12-16T07:13:23Z` |
| OS / CPU | macOS 26.3 (25D125) / Apple M2 Pro (12 cores) |
| Available RAM at gate | `5,050–5,641 MB` (gate refuses `< 2,048 MB`) |
| Load average (1 min) at gate | `3.53–7.02` (gate refuses `> 24.0`) |
| Watchdog caps | Process-group RSS cap `8,192 MiB`; wall timeout `60 s` (`audit`), `600 s` (`verify-all`) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor (identical `./build/leadin audit` copies, sha256 `6d25ba80cf1ccefb`) | med A `44.9 ms` (`479.1, 44.9, 44.5`, round 1 cold codesign cache) vs. med B `44.2 ms` (`312.6, 44.1, 44.2`), `Δ = +0.7 ms`, peak RSS `27.9 MiB` |

| Suite Command | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | samples (ms) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `./build/leadin audit` (199 files preflighted + 63 receipts SHA-256; internal audit `38–41 ms`, unified `tcb_sha256=12f1d93321e0`) | 44.2 | **44.3** | 47.2 | 27.8 | `47.2, 44.3, 44.2` |
| `./build/leadin verify-all --jobs=12` (63 receipts, 705 theorems, 22,893 union decls; median round: `build=407 ms`, `audit_export=9,927 ms`, `odin_kernel=12,238 ms`, internal `total=22,657 ms`) | 22,306.7 | **22,671.1** | 23,577.6 | 2,210.0 | `22671.1, 23577.6, 22306.7` |

- **Scaling takeaway:** Expanding the dual-kernel corpus by **+9 TinyQuery targets (`54 -> 63`), +104 audited theorems (`601 -> 705`, +17.3%), and +2,124 union declarations (`20,769 -> 22,893`, +10.2%)** keeps end-to-end Seatbelt Lean audit + LDX1 export + parallel `odin-kernel --jobs=12` replay virtually flat at **`22.67 s` median** (`+1.5%` over Stage 20's `22.33 s`; `2,210.0 MiB` peak RSS), while cryptographic CI `./build/leadin audit` preflights all 199 Lean files and verifies all 63 SHA-256 receipts in **`44.3 ms` median** (`38 ms` internal).

---

## Stage 22: All 5 Stage 21 TinyQuery Bugs Patched & Proved Fixed + 6 New TinyQuery Targets (`bson`, `trie_hash`, `parquet_plain`, `mongo_group`, `mongo_pipeline`, `s3/table`) + `hoist_mut_expr` `.Transmute` TCB Soundness Fix (69 Receipts, 810 Theorems, 25,219 Decls)

Stage 22 integrates four independently verified tracks across the full dual-kernel pipeline (`0 sorry`, `0 custom axioms`, `0 native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only, `36/36` `odin-kernel --self-test`, `36/36` adversarial negative tests, and `545/545` `tc39/test262` differential assertions), alongside fail-closed TCB extensions and a soundness fix in `trusted/lean/LeadinTrusted/Semantics.lean` and `trusted/odin-capture/{types,capture,emit}.odin`:
- **`hoist_mut_expr` `.Transmute` soundness fix (`trusted/odin-capture/capture.odin`):** guards `n.tok.kind != .Transmute` before value-converting casts so `transmute` inside hoisted expressions is never mis-lowered as a numeric value cast.
- **Backed explicit-valued enums & `f64` bitcasts:** `structure` + `.raw` zero-init + `.raw` `switch` matching (fail-closed in `Enum_Table`, `sep-heap` struct fields, and `--certify-ir`) plus `u64BitsToF64` / `f64ToI64` (`pinfo.uses_f64 = true` tracked across all cast paths).
- **String & literal lowering:** `odinStringToLower` (fail-closed on non-ASCII), restricted constant-format sequential string-only `fmt.tprintf` (`{0}..{k}` → `odinStringConcatenate`, fail-closed on `%`/non-string/unreferenced/reordered args), string-literal default parameters, positional non-empty `[?]T{e0,...,ek}` inferred-length fixed-array compound literals (`resolve_comp_lit_type`, fail-closed on empty/keyed `[?]T{}`), and Lean 4 reserved keywords `"local"` and `"meta"` in `lean_ident`.

All 69 receipts were refreshed against live `/Users/cyberistic/Documents/tinyquery/` under the unified `tcb_sha256=10d652325580` (adapting `Stage1.SatArithProof` to live `peak_charged`'s `p.unbounded || p.bytes == max(i64)` guard, `Stage3.CMMaxProof` to live `CMMax_Sketch.submask`/`has_submask`, dropping the 2 dead `key_kind_name` theorems from `Stage20Admit` after upstream replaced it with `KEY_KIND_NAME`, and upgrading `Stage20Prune` to prove live `order_key_case_and_nulls_fixed`):

- **Track 1 — All 5 Buggy Stage 21 TinyQuery Targets Patched & Upgraded to Machine-Checked Fix-Correctness Proofs (5 upgraded receipts, 73 theorems, `+3` net theorems):**
  - `stage21_wcoj_receipt.json` (`Stage21WcojProof`, 18 theorems, `2,865` decls / `1,587` theorems): `uop/wcoj.odin` patches `isqrt_u128` (`n < 4 => 1`), `isqrt` (`n <= 0 => 0`), and fuel-free bounds-checked `uf_find_int` returning `-1` on OOB/corrupt/cycle; proves unconditional `isqrt_u128_exact`/`bounds`/`monotone`, `isqrt_exact_nonneg`/`nonpos_zero`, and fuel-free `uf_find_int_no_ub`/`oob_returns_neg1`/`root_and_invariants`/`oob_and_corrupt_fixed`.
  - `stage21_scheduler_receipt.json` (`Stage21SchedulerProof`, 11 theorems, `2,709` decls / `1,426` theorems): `uop/scheduler.odin:order_cross_count` guards `len(order) <= 1`; proves `order_cross_count_empty_zero` and unconditional `order_cross_count_exact`/`no_ub`/`bounds`/`zero_iff_connected`/`monotone_edges`.
  - `stage21_keys_receipt.json` (`Stage21KeysProof`, 19 theorems, `3,257` decls / `1,686` theorems): `uop/keys.odin` rejects empty keys, self-tautologies, and trailing/empty dot edges; proves unconditional scope isolation, `covers_key_empty_keys_rejected`, `covers_key_self_tautology_rejected`, and `covers_key_self_join_and_parser_edges_fixed`.
  - `stage21_hive_receipt.json` (`Stage21HiveProof`, 11 theorems, `2,965` decls / `1,577` theorems): `runtime/parquet/hive.odin` preserves literal `'+'` in RFC 3986 `hive_decode` and enforces strict `-?[0-9]+` in `hive_value_type`; proves `hive_decode_preserves_plus_fixed`, `hive_value_type_exact`, and universal `hive_value_type_rejects_underscores`.
  - `stage21_migrate_receipt.json` (`Stage21MigrateProof`, 14 theorems, `2,821` decls / `1,463` theorems): `schema/schema.odin:key_eq` upgraded to symmetric case-insensitive set equality; proves full equivalence relation (`key_eq_refl`/`key_eq_symm`/`key_eq_trans`) + `key_eq_duplicate_cols_and_case_fixed`.
- **Track 2 — TinyQuery MongoDB BSON Binary Wire Decoder (`stage22_bson_receipt.json`, `Stage22BsonProof`, 7 procs, 19 theorems, `4,094` decls / `2,330` theorems):**
  - Unmodified `runtime/mongo/bson.odin` (`read_i32`, `read_i64`, `read_f64`, `bson_elem`, `bson_find`, `bson_int`, `bson_text`): proves LE decode exactness & encode round-trip, `bson_elem` progress/bounds/underlength payload rejection/round-trip, `bson_find`/`bson_int`/`bson_text` exactness & round-trip + **4 real bugs proved**:
    1. `bug_bson_elem_pos_signed_overflow_ub` (`bson.odin:40`: universal `pos ∈ {max(i64)-1, max(i64)}` signed `pos + 2` overflow → `.ub "slice index out of bounds"`),
    2. `bug_bson_text_missing_nul_silent_truncation` (`bson.odin:53-55,99`: missing trailing `0x00` check silently truncates `"ab"` to `"a"`),
    3. `bug_bson_find_ignores_doc_header_and_eoo` (`bson.odin:76`: ignores bogus length header `0xdeadbeef` and missing `0x00` EOO),
    4. `bug_bson_find_aborts_on_valid_regex_elem` (`bson.odin:48-68`: aborts scan on spec-valid `Kind.Regex` `0x0b`, hiding subsequent `"x"=42`).
- **Track 3 — TinyQuery WCOJ Trie-Hashing & Parquet PLAIN/Batch Helpers (2 new receipts, 22 procs, 53 theorems, 10 real bugs):**
  - `stage22_trie_hash_receipt.json` (`Stage22TrieHashProof`, 6 procs, 23 theorems, `3,121` decls / `1,631` theorems, 1 `#no_bounds_check` site): unmodified `uop/extras/wcoj.odin` (`splitmix64`, `trie_hash`, `pow2_cap`, `yk_hash1`, `yk_hashn`, `yk_key_eq_n`). Proves **full 64-bit bijectivity of `splitmix64`** (`left_inv`/`right_inv`/`bijective`), `trie_hash` key bijectivity & parent injectivity + cross-parent collision, `yk_hash1`/`yk_hashn` exactness/injectivity, `yk_key_eq_n` & `pow2_cap` safe specs + **4 real bugs proved**: `pow2_cap` universal infinite loop for `2^61 < n < 2^62`, silent undersizing returning `8` for `n >= 2^62`, negative wraparound infinite loop at `n = -2^62 - 1`, and `yk_key_eq_n` `#no_bounds_check` negative-index OOB on `slot = 0xffffffffffffffff`.
  - `stage22_parquet_plain_receipt.json` (`Stage22ParquetPlainProof`, 16 procs, 30 theorems, `4,291` decls / `2,426` theorems, 1 `#no_bounds_check` site): unmodified `runtime/parquet/batch.odin` + `parquet.odin`/`thrift.odin`/`eval/eval.odin` (`chunk_has_nulls`, `vector_rows`, `vector_kind`, `supported_codec`, `data_page_info`, `chunk_span`, `chunk_range`, `scan_plain_strs`, `safe_pack_groups`, `sel_upper_bound`, `snappy_peek_u32`, `u32le`, `i32le`, `u64le`, `i64le`, `big_endian_i128`) + **6 real bugs proved**: `big_endian_i128` universal UB on every negative 16-byte decimal (`i128(1) << 128`), `chunk_span` signed `start + n` overflow, `scan_plain_strs` negative `start = -1` & `p + 4` overflow OOB, `safe_pack_groups` div-by-zero on `bw = 0`, and `sel_upper_bound` `#no_bounds_check` negative `lo = -2` OOB.
- **Track 4 — TinyQuery MongoDB Renderer & S3 Table Helpers (3 new receipts, 20 procs, 32 theorems):**
  - `stage22_mongo_group_receipt.json` (`Stage22MongoGroupProof`, 6 procs, 10 theorems, `2,916` decls / `1,543` theorems): unmodified `renderer/mongo_group.odin` (`parse_agg`, `is_call_text`, `is_aggregate_name`, `uop_split_alias`, `strings_has_suffix`) + real bugs (`"COUNT(a) + SUM(b)"` misparse, trailing-space asymmetry, `"COUNT(DISTINCT\tx)"` tab miss, `"COUNT()"` empty col, `"COUNT(DISTINCT )"`).
  - `stage22_mongo_pipe_receipt.json` (`Stage22MongoPipeProof`, 9 procs, 11 theorems, `2,893` decls / `1,538` theorems): unmodified `renderer/mongo_pipeline.odin` (`qualifier`, `correlation_sides`, `col_key`, `projected_name`) + real bugs (case-sensitive `sub_alias` reversing remote/local on `"SUB.id"="id"`, leading/trailing/multi-dot & empty-alias edge cases, compositional `projected_name("COUNT(t.id) ") = "id) "`).
  - `stage22_s3_table_receipt.json` (`Stage22S3TableProof`, 5 procs, 11 theorems, `3,027` decls / `1,565` theorems): unmodified `runtime/s3/table.odin` (`parse_mode_and_format`, `infer_content_type` all 26 extensions, `valid_segment_value`, `check_accept`, `strings_has_suffix`) + real edge cases/bugs (BLOB mode accepting `"parquet"`/`"csv"`, `.DATASET` leak on error, `"tsv"`/`"jsonl"`/`"ndjson"` mismatch, dotfile `".png"`/`"dir/.json"`, `"a..b"` over-rejection, whitespace-only `check_accept`).

Measured per [`AGENTS.md`](../AGENTS.md) §5 (fresh OS process per timed run, pre-run `vm_stat` + `load1` gate, per-run process-group RSS cap + wall-clock watchdog, 3 interleaved A/B noise-floor rounds on two identical copies of `./build/leadin` first):

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-17T07:18:24Z–2026-12-17T07:20:56Z` |
| OS / CPU | macOS 26.3 (25D125) / Apple M2 Pro (12 cores) |
| Available RAM at gate | `2,243–5,685 MB` (gate refuses `< 2,048 MB`) |
| Load average (1 min) at gate | `10.86–22.32` (gate refuses `> 24.0`; deferred round 3 once at `25.52`) |
| Watchdog caps | Process-group RSS cap `8,192 MiB`; wall timeout `60 s` (`audit`), `600 s` (`verify-all`) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor (identical `./build/leadin audit` copies, sha256 `fe83b6a47723c23f`) | med A `128.7 ms` (`1201.0, 128.7, 115.9`, internal `472, 69, 54 ms`, round 1 cold codesign cache) vs. med B `67.5 ms` (`390.0, 62.1, 67.5`, internal `66, 49, 50 ms`), wall `Δ = +61.2 ms` (elevated background load `10.86`), peak RSS `31.6 MiB` |

| Suite Command | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | samples (ms) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `./build/leadin audit` (217 files preflighted + 69 receipts SHA-256; internal audit `50–52 ms`, unified `tcb_sha256=10d652325580`) | 66.8 | **102.8** | 116.1 | 30.7 | `66.8, 116.1, 102.8` |
| `./build/leadin verify-all --jobs=12` (69 receipts, 810 theorems, 25,219 union decls; median round: `build=521 ms`, `audit_export=14,004 ms`, `odin_kernel=13,552 ms`, internal `total=28,289 ms`) | 27,503.0 | **28,349.1** | 36,567.9 | 2,306.0 | `27503.0, 28349.1, 36567.9` |

- **Scaling takeaway:** Expanding the dual-kernel corpus by **+6 TinyQuery targets (`63 -> 69`), +105 net audited theorems (`705 -> 810`, +14.9%), and +2,326 union declarations (`22,893 -> 25,219`, +10.2%)** completes full Seatbelt Lean audit + LDX1 union export + parallel `odin-kernel --jobs=12` replay in **`28.35 s` median** (`odin_kernel` alone `13.55 s` for 25,219 decls, `2,306.0 MiB` peak RSS — well under the `8,192 MiB` cap) even under elevated box load (`load1 = 10.86–22.32`), while cryptographic CI `./build/leadin audit` preflights all 217 Lean files and verifies all 69 SHA-256 receipts in **`50 ms` internal** (`102.8 ms` wall median).

---

## Stage 23: All 6 Stage 22 TinyQuery Targets Patched & Proved Fixed + 7 New TinyQuery Targets (`catalog`, `mysql`, `clickhouse`, `s3_dsn`, `sqlite_pull`, `parse_select`, `migrate_sql`) + Stage 23 TCB Extensions (76 Receipts, 871 Theorems, 27,699 Decls)

Stage 23 integrates four independently verified tracks across the full dual-kernel pipeline (`0 sorry`, `0 custom axioms`, `0 native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only, `36/36` `odin-kernel --self-test`, `36/36` adversarial negative tests, and `545/545` `tc39/test262` differential assertions), alongside fail-closed TCB extensions in `trusted/lean/LeadinTrusted/Semantics.lean` and `trusted/odin-capture/{types,capture,emit}.odin`:
- **Pure string & slice stdlib primitives (`Semantics.lean` + `capture.odin`):** `odinStringTrimRightSpace`, `odinStringReplaceAll` (matching Odin `core:strings.replace` `was_allocation`, fail-closed `.ub` on empty `old`/overflow), `odinStringTrimLeft` (fail-closed on non-ASCII cutset), and `odinSliceBinarySearchString` (exact mirror of `core:slice.binary_search_by`, fail-closed on `arr.size > i64MaxInt`).
- **Unified trailing variadic `..T` parameters (`Proc_Param.is_variadic`):** pure non-polymorphic sole trailing `..T` parameters lowered to `OdinSlice T` and packed at callsites as `(#[...] : (OdinSlice T))`, rejecting `..any`, defaults, pointer/heap/opaque element types, named args, and spread `..` arguments.
- **Local & global lowering + distinct-scope `mut` alpha-renaming:** pure non-capturing local procedures (`local_pure_procs`), local immutable 1D `[Enum]string` tables, distinct-scope `let mut` local alpha-renaming (`emitted_mut_locals` + `Local_Info.lean_name` + `local_lean_name` across all loop state/folds, heap ptr extractors, `load64`, and statement/expression sites), read-only package-level `string`/`[]string` globals checked across all parsed files (including `copy()` mutation rejection), compile-time const string `+` folding, `fmt.aprintf` and pure repeated/reordered `{k}` `fmt.tprintf`/`aprintf` placeholders, top-level `defer delete(str)` and `defer strings.builder_destroy(&local)` no-ops, and `defer delete_key(&ctx.visiting_procs, key)`.

All **76 receipts** were freshly verified and pinned under the single unified `tcb_sha256=01b7d600e9c3` (including live `parquet.odin` SHA-256 updates across all 6 pre-existing Parquet receipts; `0` unintended semantic drift across all 76 `*Captured.lean` files):

- **Track 1 — All 6 Stage 22 TinyQuery Targets Patched (`110/110` Odin tests) & Upgraded to Machine-Checked Fix-Correctness Proofs (6 upgraded receipts, 49 procs, 102 theorems, `-2` net theorems):**
  - `stage22_bson_receipt.json` (`Stage22BsonProof`, 7 procs, 19 theorems, `4,252` decls / `2,460` theorems): `runtime/mongo/bson.odin` fixes `pos + 2` overflow, `Kind.Regex` `0x0b` element skipping, trailing `0x00` NUL check in `bson_text`, and doc-header length + `0x00` EOO validation in `bson_find`.
  - `stage22_trie_hash_receipt.json` (`Stage22TrieHashProof`, 6 procs, 21 theorems, `3,202` decls / `1,698` theorems): `uop/extras/wcoj.odin` eliminates all `pow2_cap` infinite-loop/undersize wraparound ranges and guards `yk_key_eq_n` negative/OOB slots while preserving full 64-bit `splitmix64` bijectivity.
  - `stage22_parquet_plain_receipt.json` (`Stage22ParquetPlainProof`, 16 procs, 30 theorems, `4,346` decls / `2,476` theorems): `runtime/parquet/{batch,parquet}.odin` fixes `big_endian_i128` UB on negative 16-byte decimals, `chunk_span`/`scan_plain_strs` overflow/negative-start OOB, `safe_pack_groups` `bw == 0` div-by-zero, and `sel_upper_bound` negative-`lo` OOB.
  - `stage22_mongo_group_receipt.json` (`Stage22MongoGroupProof`, 6 procs, 10 theorems, `3,002` decls / `1,610` theorems): `renderer/mongo_group.odin` enforces balanced-paren `parse_agg`, whitespace trimming, tab-safe `DISTINCT`, and non-empty column validation.
  - `stage22_mongo_pipe_receipt.json` (`Stage22MongoPipeProof`, 9 procs, 11 theorems, `3,018` decls / `1,632` theorems): `renderer/mongo_pipeline.odin` fixes case-insensitive `sub_alias` matching in `correlation_sides`, strict dot/alias validation in `qualifier`, and trimmed `projected_name`.
  - `stage22_s3_table_receipt.json` (`Stage22S3TableProof`, 5 procs, 11 theorems, `3,088` decls / `1,604` theorems): `runtime/s3/table.odin` enforces strict BLOB vs. DATASET mode/format validation, zero-value error return, dotfile extension handling, and whitespace-aware `check_accept`.
- **Track 2 — TinyQuery Catalog, MySQL & ClickHouse Dialect Helpers (3 new receipts, 21 procs, 18 theorems, +15 real bugs):**
  - `stage23_catalog_receipt.json` (`Stage23CatalogProof`, 6 procs, 7 theorems, `2,949` decls / `1,511` theorems): unmodified `runtime/catalog/catalog.odin` + `schema/schema.odin` — proves **MySQL backslash-escape SQL injection** (`esc_sql_str "\' OR 1=1 -- "` → `"\'' OR 1=1 -- "` breaking out of MySQL string literals in `columns_sql`), NUL-byte `0x00` passthrough, case-sensitive/untrimmed `null_flag`, unsigned/mediumint `.TEXT` collapse, and `constraint_kind` case-sensitivity / dummy `.PRIMARY` on `"FOREIGN KEY"`.
  - `stage23_mysql_receipt.json` (`Stage23MysqlProof`, 5 procs, 5 theorems, `3,195` decls / `1,671` theorems): unmodified `runtime/mysql/mysql.odin` + `core:strings` — proves `base_type` strips `" unsigned"` before `" zerofill"` (breaking MySQL 8.0+ `"int unsigned zerofill"` / `"float unsigned zerofill"`), `"DOUBLE PRECISION"` & `"int signed"`/`"int\tunsigned"` rejection, lowercase-only classifiers, and `typed_script "SELECT 1;;"` embedding trailing `;`.
  - `stage23_clickhouse_receipt.json` (`Stage23ClickhouseProof`, 10 procs, 6 theorems, `2,927` decls / `1,537` theorems): unmodified `runtime/clickhouse/clickhouse.odin` + `schema/schema.odin` + `core:strings` — proves `unwrap_type` unbalanced-paren bugs, `column_from_catalog` misreporting `nullable=false` on canonical `"LowCardinality(Nullable(Int32))"`, `Float64`/`DateTime64(3)`/`Bool` collapsed to `.TEXT`, `is_timestamp_type "DateTimeBogus" = true`, and `translate` corrupting `CONTEXT -> CONString` & dropping single-line `ENGINE = Memory`.
- **Track 3 — TinyQuery S3/R2 DSN Parsing & SQLite Pull-Query SQL Generation (2 new receipts, 15 procs, 23 theorems):**
  - `stage23_s3_dsn_receipt.json` (`Stage23S3DsnProof`, 5 procs, 13 theorems, `3,561` decls / `1,930` theorems): unmodified `runtime/s3/{http_os,sigv4}.odin` — proves **universal lossless round-trip** `sigv4_uri_encode >>= sigv4_uri_decode = .ok s` for all byte arrays and both `encode_slash` flags + **high-impact bugs**: `split_uri_key` breaking ALL `http://`/`https://` MinIO/R2/S3 URIs, arbitrary-scheme acceptance (`ftp://`), double-slash key leak, `?`/`#frag` mishandling, `full_s3_key` universal nil-deref UB & double-slash bug, `is_retryable_status` omitting HTTP `408`, and `sigv4.uri_decode` `%00` NUL / `%0d%0a` CRLF injection & malformed escape passthrough.
  - `stage23_sqlite_pull_receipt.json` (`Stage23SqlitePullProof`, 10 procs, 10 theorems, `3,384` decls / `1,881` theorems): unmodified `runtime/sqlite/columns.odin` + `renderer/shared.odin` + `dialect/dialect.odin` + `uop/types.odin` — proves **critical OR/AND precedence bug in `pull_query_range`** (`narrow="a = 1 OR b = 2"` emits `WHERE a = 1 OR b = 2 AND rowid BETWEEN ?1 AND ?2` without parentheses, duplicating rows across morsels), double `AS` in `pull_query_where`, SQL injection & unquoted special/reserved identifiers, `quote_table` paren bypass, whitespace-only alias/predicate, case-sensitive `" AS "` split, and `?1` param collision.
- **Track 4 — TinyQuery `parse_select` & `migrate_sql` (2 new receipts, 19 procs, 22 theorems):**
  - `stage23_parse_select_receipt.json` (`Stage23ParseSelectProof`, 15 procs, 11 theorems, `3,321` decls / `1,746` theorems): unmodified `renderer/parse_select.odin` + helpers — proves `split_order_suffix` non-idempotence/trailing-space/double-space/empty-body/reversed-clause bugs, `simple_column` accepting `"."`/`"123"`/`"3.14"`, `parser_agg_call` unbalanced parens & padding rejection, `window_keyword` missing SQL:2011 `EXCLUDE`/`TIES`/`OTHERS`/`NO`, and case-sensitive `window_for`.
  - `stage23_migrate_sql_receipt.json` (`Stage23MigrateSqlProof`, 4 procs, 11 theorems, `2,938` decls / `1,424` theorems): unmodified `schema/migrate_sql.odin` + helpers — proves `constraint_name` & `index_name` underscore/cross-table/FK-ref/empty-cols collisions & whitespace-only override bypass, and `sqlite_needs_rebuild` blank-default bypass, missed `auto_increment`, `DROP_COLUMN` always false, mixed-case table mismatch, and `DROP_TABLE`/`CREATE_TABLE` boundary blindness.

Measured per [`AGENTS.md`](../AGENTS.md) §5 (fresh OS process per timed run, pre-run `vm_stat` + `load1` gate, per-run process-group RSS cap + wall-clock watchdog, 3 interleaved A/B noise-floor rounds on two identical copies of `./build/leadin` first):

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-17T17:24:49Z–2026-12-17T17:26:30Z` |
| OS / CPU | macOS 26.3 (25D125) / Apple M2 Pro (12 cores) |
| Available RAM at gate | `2,583–3,328 MB` (gate refuses `< 2,048 MB`) |
| Load average (1 min) at gate | `2.90–5.94` (gate refuses `> 24.0`) |
| Watchdog caps | Process-group RSS cap `8,192 MiB`; wall timeout `60 s` (`audit`), `600 s` (`verify-all`) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor (identical `./build/leadin audit` copies, sha256 `310ab299a587723b`) | med A `95.9 ms` (`503.7, 91.0, 95.9`, internal `194, 55, 56 ms`, round 1 cold codesign cache) vs. med B `94.4 ms` (`350.9, 90.4, 94.4`, internal `56, 53, 55 ms`, round 1 cold codesign cache), wall `Δ = +1.5 ms`, peak RSS `33.7 MiB` |

| Suite Command | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | samples (ms) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `./build/leadin audit` (238 files preflighted + 76 receipts SHA-256; internal audit `52–58 ms`, unified `tcb_sha256=01b7d600e9c3`) | 90.1 | **90.1** | 90.5 | 34.1 | `90.1, 90.5, 90.1` |
| `./build/leadin verify-all --jobs=12` (76 receipts, 871 theorems, 27,699 union decls; median round: `build=281 ms`, `audit_export=14,300 ms`, `odin_kernel=13,830 ms`, internal `total=28,528 ms`) | 28,187.7 | **28,566.7** | 33,553.1 | 1,658.4 | `28566.7, 28187.7, 33553.1` |

- **Scaling takeaway:** Expanding the dual-kernel corpus by **+7 TinyQuery targets (`69 -> 76`), +61 net audited theorems (`810 -> 871`, +7.5%), and +2,480 union declarations (`25,219 -> 27,699`, +9.8%)** keeps end-to-end Seatbelt Lean audit + LDX1 export + parallel `odin-kernel --jobs=12` replay essentially flat at **`28.57 s` median** (`+0.8%` over Stage 22's `28.35 s`; `odin_kernel` alone `13.83 s` for `27,699` decls; `1,658.4 MiB` peak RSS — well under the `8,192 MiB` cap), while cryptographic CI `./build/leadin audit` preflights all `238` Lean files and verifies all `76` SHA-256 receipts in **`55 ms` internal** (`90.1 ms` wall median).

---

## Stage 24: All 7 Stage 23 TinyQuery Targets Patched & Proved Fixed + 9 New TinyQuery Targets (`rel_sort`, `oracle`, `tq`, `plan_cache`, `guard`, `rewrite`, `sql`, `statfile`, `json`) + Stage 24 TCB Extensions (85 Receipts, 931 Theorems, 29,801 Decls)

Stage 24 integrates four independently verified tracks across the full dual-kernel pipeline (`0 sorry`, `0 custom axioms`, `0 native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only, `36/36` `odin-kernel --self-test`, `36/36` adversarial negative tests, and `545/545` `tc39/test262` differential assertions), alongside fail-closed TCB extensions in `trusted/lean/LeadinTrusted/Semantics.lean` and `trusted/odin-capture/{types,capture}.odin`:
- **Decimal & hex formatting (`Semantics.lean` + `capture.odin`):** `odinFormatNatDigits` + `odinFormatI64` for plain `.I64` args in `fmt.tprintf`/`fmt.aprintf` and `strings.write_i64`, plus `odinHexDigitLower` + `odinU64ToHexLower16` for `{k:016x}` `.U64` placeholders in `fmt.tprintf` (enforcing consistent placeholder format across repeated references and failing closed on unsupported specs/types).
- **Sequential enum casts & pure stdlib primitives (`Semantics.lean` + `capture.odin`):** `lower_enum_cast_source` lowering unbacked sequential `ENUM -> scalar int` casts to exhaustive `match` expressions (fail-closed on non-sequential variants); `odinStringFieldsIterator` for `strings.fields_iterator` strictly restricted to 2-LHS decl (`len(vd.names) == 2`) and 2-LHS assign (`len(asgn.lhs) == 2`); 1-arg base-0 `strconv.parse_u64` (`odinStrconvParseU64MaybePrefixed`); and `slice.linear_search` (`odinSliceLinearSearch`, rejecting `f64`/opaque element types).
- **Single-mut `^strings.Builder` & value-mode local `[dynamic]T` (`types.odin` + `capture.odin`):** `^strings.Builder` single-mut parameter support for `strings.write_{byte,string,bytes,i64}` (rejecting by-value `strings.Builder` params/returns and nil-dereferencing via `derefMut`), and local `[dynamic]T` (`Odin_Type.is_dyn`) 2-arg `append(&v, x)` / `append(&local.field, x)` with `defer delete(dyn)` and top-level dead inline `delete(dyn)` strictly guarded by `is_proc_body && loop_depth == 0` and no subsequent/deferred references (rejecting dynamic array params/returns, spread `..`, and `readonly_dyn` mutations on params/pointers).

All **85 receipts** were freshly verified and pinned under the single unified `tcb_sha256=883f7a8e3f83` (`0`-byte capture diff across all `85/85` `*Captured.lean` files under the unified TCB):

- **Track 1 — All 7 Stage 23 TinyQuery Targets Patched (`128/128` Odin tests across 11 affected suites + 7 new regression tests) & Upgraded to Machine-Checked Fix-Correctness Proofs (7 upgraded receipts, 57 procs, 63 theorems, `+0` net theorems):**
  - `stage23_catalog_receipt.json` (`Stage23CatalogProof`, 6 procs, 7 theorems, `2,939` decls / `1,495` theorems): `runtime/catalog/catalog.odin` strips NUL bytes and doubles `\` and `'` in `esc_sql_str` (eliminating MySQL backslash SQLi + NUL truncation), trims CI `"YES"` in `information_schema_column`, and trims CI `constraint_kind` with distinct `.FOREIGN`.
  - `stage23_mysql_receipt.json` (`Stage23MysqlProof`, 5 procs, 5 theorems, `3,223` decls / `1,691` theorems): `runtime/mysql/mysql.odin` trims all trailing `; \t\r\n` in `typed_script`, strips `zerofill` before `unsigned`/`signed` + handles tabs & `"double precision"` in `base_type`, and adds trimmed CI `is_int_type`/`is_float_type`.
  - `stage23_clickhouse_receipt.json` (`Stage23ClickhouseProof`, 12 procs, 6 theorems, `3,088` decls / `1,652` theorems): `runtime/clickhouse/clickhouse.odin` enforces balanced-paren non-empty `strip_wrapper` in `unwrap_type`, handles `LowCardinality(Nullable(...))` in `is_nullable_type`, and enforces strict `DateTime`/`DateTime64` matching in `is_timestamp_type`.
  - `stage23_s3_dsn_receipt.json` (`Stage23S3DsnProof`, 5 procs, 13 theorems, `3,609` decls / `1,967` theorems): `runtime/s3/http_os.odin` guards `db == nil` and trims trailing `/` in `full_s3_key`, and restricts `split_uri_key` to `s3`/`r2`/`http`/`https` with HTTP/HTTPS path-style `/bucket/key`, `#frag` stripping, dangling `?` removal, and leading `/` trim while preserving universal lossless `sigv4_uri_encode`/`sigv4_uri_decode` round-trip.
  - `stage23_sqlite_pull_receipt.json` (`Stage23SqlitePullProof`, 10 procs, 10 theorems, `3,376` decls / `1,886` theorems): `runtime/sqlite/columns.odin` trims and parenthesizes `({0}) AND {1}` in `pull_query_range` (eliminating OR/AND morsel row duplication) and uses `uop.split_alias` in `pull_query_where`.
  - `stage23_parse_select_receipt.json` (`Stage23ParseSelectProof`, 15 procs, 11 theorems, `3,478` decls / `1,868` theorems): `renderer/{shared,parse_select}.odin` fixes `split_order_parts` whitespace/tab/empty-body handling, validates dot-separated SQL identifier segments in `simple_column` (universally disjoint from `is_all_digits`), enforces balanced non-empty parens in `parser_agg_call`, and switches `window_for` to `strings.equal_fold`.
  - `stage23_migrate_sql_receipt.json` (`Stage23MigrateSqlProof`, 4 procs, 11 theorems, `2,964` decls / `1,441` theorems): `schema/migrate_sql.odin:sqlite_needs_rebuild` matches `op.table` case-insensitively, trims `default`, and checks `auto_increment`.
- **Track 2 — TinyQuery Eval Sort, Oracle & Query Builder (3 new receipts, 18 procs, 24 theorems):**
  - `stage24_rel_sort_receipt.json` (`Stage24RelSortProof`, 6 procs, 9 theorems, `3,693` decls / `1,963` theorems, 1 `#no_bounds_check` at `strings.odin:616`): unmodified `runtime/eval/rel_sort.odin` + helpers — proves non-float total preorder (`order_cmp`) & strict weak order (`cell_order_less`) + **real bugs**: NaN and finite `> 2^53` INT/FLOAT rounding collisions violate SWO transitivity of incomparability (`cell_order_less_float_swo_violations`), and `find_col_or_pos` accepts `"+1"`/`"_1"`/`"1_0"`, resolves wrong qualifiers `"wrong.id"`/`".id"`, matches `""` against `"t."`, and silently falls back to position `1` on ambiguous `"t.1"`/`"u.1"`.
  - `stage24_oracle_receipt.json` (`Stage24OracleProof`, 3/3 pure procs, 7 theorems, `2,499` decls / `1,254` theorems): unmodified `oracle/oracle.odin` — proves `verify_claim` soundness/completeness/implication hierarchy, `record` monotonicity/commutativity, and full injectivity of `summary` via `odinFormatI64` + **real bugs**: universal negative `row_count < 0` silently `.PASS`es `.AT_MOST_ONE`, universal `record none c = .ub "nil pointer dereference"`, `record` signed `i64` wraparound `i64MaxInt -> i64MinInt`, and empty-reason formatting leaks.
  - `stage24_tq_builder_receipt.json` (`Stage24TqBuilderProof`, 9/9 pure procs, 8 theorems, `2,481` decls / `1,229` theorems): unmodified `tq/tq.odin` — proves constructors, `ref_alias`/`ref_name`/`qualified`/`order`, `has_column`, and `validate` exactness + **real bugs**: case-sensitive `has_column`/`validate`, empty table/column names & whitespace-only aliases passing `validate` (emitting `"."`/`". DESC"`/`"users AS    "`), duplicate cols, unquoted delimiter collisions, and raw SQLi aliases passing `validate`.
- **Track 3 — TinyQuery Plan Cache, Guard & Rewrite (3 new receipts, 8 procs, 20 theorems):**
  - `stage24_plan_cache_receipt.json` (`Stage24PlanCacheProof`, 2 procs, 7 theorems, `2,630` decls / `1,380` theorems): unmodified `engine/plan_cache.odin` — proves `parse_table_hash`/`parse_flag_hash` exactness, round-trip, and malformed rejection + **real bugs**: 1-arg base-0 `strconv.parse_u64` accepting `0x`/`0o`/`0b`/`0z`/`+`/`_` while rejecting `0X`, space-containing SQL table names failing permanently, non-zero partial return leaks on `ok=false`, and `\t`/`\r`/UTF-8 NBSP delimiters.
  - `stage24_guard_receipt.json` (`Stage24GuardProof`, 3 procs, 8 theorems, `3,158` decls / `1,549` theorems): unmodified `engine/guard.odin` — proves `default_guard_policy`, `normalize_guard_policy` idempotence/bounds, and `is_timeout_error` + **real bugs**: universal IEEE-754 `NaN` passthrough on all 4 float fields (`margin`, `min_seconds`, `budget_mult`, `drift_mult`) and `+Inf` passthrough on `min_seconds`/`budget_mult`/`drift_mult` poisoning deadlines & disabling drift eviction, case-sensitive `is_timeout_error` missing `"STATEMENT TIMEOUT"`/`"Statement Timeout"`/`"Maximum Statement Execution"`/`"Execution Time Exceeded"`, and raw substring false positive on `"syntax error near statement timeout"`.
  - `stage24_rewrite_receipt.json` (`Stage24RewriteProof`, 3 procs, 5 theorems, `3,412` decls / `1,730` theorems): unmodified `uop/rewrite.odin` + helpers — proves `controls`, `col_prefix`, and `ref_index` exactness + **real bugs**: `controls` returning `true` for `window=0, honors=true` on `rows ≤ 0` and unreachable `window=i64MaxInt, honors=false`, `col_prefix` splitting on first dot breaking 3-part `"public.users.id"`, trailing-dot `"t."`, whitespace `" .id"`/`" t.id"`, case-sensitive `col_prefix`/`ref_index`, and duplicate/empty alias collisions.
- **Track 4 — TinyQuery SQL Emitter, Statfile Catalog & JSON Scanner (3 new receipts, 27 procs, 16 theorems):**
  - `stage24_sql_emit_receipt.json` (`Stage24SqlEmitProof`, 18 procs, 7 theorems, `3,163` decls / `1,683` theorems): unmodified `renderer/sql.odin` + helpers — proves `set_op_text`/`set_precedence`, `join_word`, `write_ident_list`, `write_unbounded_limit`/`offset_only_clause`, `strip_sort_qualifier`, and `cols_only_star_aggs` + **real bugs**: **unquoted SQLi** `"a; DROP TABLE t--"`, space/hyphen/`intersect`/`except`/empty identifiers emitted unquoted by `write_ident_list`, `strip_sort_qualifier` corrupting `"LOWER(t.a) DESC" -> "a) DESC"`, `"3.14 DESC" -> "14 DESC"`, and `"t.a. DESC" -> " DESC"`, `cols_only_star_aggs` missing lowercase `as` & spaced `COUNT( * )`, and negative offsets emitted verbatim.
  - `stage24_statfile_receipt.json` (`Stage24StatfileProof`, 4 procs, 4 theorems, `3,362` decls / `1,708` theorems): unmodified `statfile/catalog.odin` + helpers — proves `fnv64a`/`hash_str`, `sidecar_path`, and `unique_columns` + **real bugs**: empty `dir` producing root-relative `"/<hex>.stats"`, trailing-slash `dir` producing `"//"`, unnormalized `"./data.csv"` vs `"data.csv"` hashing to distinct sidecars, and `unique_columns` returning columns on `rows = -1`, ignoring `max_freq > 1`, and emitting empty/duplicate column names.
  - `stage24_json_scan_receipt.json` (`Stage24JsonScanProof`, 5 procs, 5 theorems, `2,648` decls / `1,328` theorems): unmodified `runtime/json/json.odin` + `eval.odin` — proves `merge_shape` semilattice, `promote`, `starts_object`, `scan`, and `nesting_exceeds` + **real bugs**: **CRITICAL universal bypass in `nesting_exceeds` returning `(0, false)` on EVERY `{`-prefixed JSON input of any depth and any `limit`** (including `{{{{{}}}}}` with `limit=1`), UTF-8 BOM breaking `starts_object` while silently passing `scan`, leading/trailing junk & concatenated arrays `[{}][{}]` accepted, mismatched `}`/`]` confusion, truncated strings & NDJSON accepted, unescaped `\n` inside JSON strings accepted, and missing commas `[{}{}]` / same-line NDJSON `{}{}` accepted.

Measured per [`AGENTS.md`](../AGENTS.md) §5 (fresh OS process per timed run, pre-run `vm_stat` + `load1` gate, per-run process-group RSS cap + wall-clock watchdog, 3 interleaved A/B noise-floor rounds on two identical copies of `./build/leadin` first):

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-17T19:51:46Z–2026-12-17T19:53:13Z` |
| OS / CPU | macOS 26.3 (25D125) / Apple M2 Pro (12 cores) |
| Available RAM at gate | `2,620–3,528 MB` (gate refuses `< 2,048 MB`) |
| Load average (1 min) at gate | `5.82–7.97` (gate refuses `> 24.0`) |
| Watchdog caps | Process-group RSS cap `8,192 MiB`; wall timeout `60 s` (`audit`), `600 s` (`verify-all`) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor (identical `./build/leadin audit` copies, sha256 `5570713177ab979b`) | med A `79.4 ms` (`585.4, 79.4, 69.8`, internal `213, 58, 57 ms`, round 1 cold codesign cache) vs. med B `79.3 ms` (`389.8, 79.3, 72.7`, internal `60, 59, 58 ms`, round 1 cold codesign cache), wall `Δ = +0.1 ms`, peak RSS `36.7 MiB` |

| Suite Command | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | samples (ms) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `./build/leadin audit` (265 files preflighted + 85 receipts SHA-256; internal audit `56–58 ms`, unified `tcb_sha256=883f7a8e3f83`) | 70.7 | **71.7** | 78.6 | 36.7 | `71.7, 70.7, 78.6` |
| `./build/leadin verify-all --jobs=12` (85 receipts, 931 theorems, 29,801 union decls; median round: `build=168 ms`, `audit_export=13,416 ms`, `odin_kernel=14,794 ms`, internal `total=28,548 ms`) | 28,037.8 | **28,624.1** | 28,710.4 | 1,646.5 | `28710.4, 28037.8, 28624.1` |

- **Scaling takeaway:** Expanding the dual-kernel corpus by **+9 TinyQuery targets (`76 -> 85`), +60 net audited theorems (`871 -> 931`, +6.9%), and +2,102 union declarations (`27,699 -> 29,801`, +7.6%)** keeps end-to-end Seatbelt Lean audit + LDX1 export + parallel `odin-kernel --jobs=12` replay virtually unchanged at **`28.62 s` median** (`+0.2%` over Stage 23's `28.57 s`; `odin_kernel` alone `14.79 s` for `29,801` decls; `1,646.5 MiB` peak RSS — well under the `8,192 MiB` cap), while cryptographic CI `./build/leadin audit` preflights all `265` Lean files and verifies all `85` SHA-256 receipts in **`57 ms` internal** (`71.7 ms` wall median).

---

## Stage 25: 1,000+ Dual-Kernel Theorem Milestone — 6 Stage 24 TinyQuery Targets Patched & Proved Fixed + 6 New TinyQuery Targets (`regexp`, `parquet/writer` ↔ `thrift`, `conformance`, `sqlite/morsel`, `graphviz`, `rel_join`) + Stage 25 TCB Extensions (91 Receipts, 1,016 Theorems, 32,007 Decls)

Stage 25 crosses the **1,000+ dual-kernel audited theorem milestone** by integrating four independently verified tracks across the full dual-kernel pipeline (`0 sorry`, `0 custom axioms`, `0 native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only, `36/36` `odin-kernel --self-test`, `36/36` adversarial negative tests, and `545/545` `tc39/test262` differential assertions), alongside fail-closed TCB extensions in `trusted/lean/LeadinTrusted/Semantics.lean` and `trusted/odin-capture/capture.odin`:
- **`U8` range loops, rune escapes & fail-closed fixed-array by-ref loops (`Semantics.lean` + `capture.odin`):** `rangeLoopNatU8` / `rangeLoopU8` / `rangeLoopU8Incl` avoiding `u8` wraparound at `hi = 255` via `Nat` counter; `'\f'`/`'\v'` in `parse_rune_byte`; and fail-closed fixed-array by-ref range loops (`for &w in p^` / `arr`) checking `derefMut` before the loop, always binding a fresh compiler temp `loop_idx := next_tmp(ctx, "idx")` for `rangeLoop`/`fixedGetI64`/`fixedSetI64`, and rejecting control flow, base-array aliasing, `&w`, and outer-local or body-declaration index shadowing.
- **Single-mut `^[dynamic]T` params, pure value-mode `append` & `I32 -> U8` cast (`capture.odin`):** Single-mut `^[dynamic]T` pointer parameters (still rejecting by-value `[dynamic]T` params/returns and `> 1` mut param), pure value-mode (`!ctx.sep_heap`) `append` on `ptr`/`&ptr.field` (via `derefMut`), left-to-right multi-element `append`, 2-arg non-nullable `..slice` spread, and bit-exact `I32 -> U8` (`i64ToU8 (i32ToI64 ...)`) cast.
- **Fail-closed scalar `size_of(<scalar-type>)` in constant expressions (`capture.odin`):** `parse_const_int_expr` handles `size_of(T)` strictly for bare fixed-width scalar type identifiers under Leadin's 64-bit Odin layout (`i8`/`u8`/`byte`/`bool` → 1, `i16`/`u16` → 2, `i32`/`u32`/`f32`/`rune` → 4, `i64`/`u64`/`int`/`uint`/`f64` → 8, `i128`/`u128` → 16; fail-closed on structs, pointers, slices, arrays, strings, expressions, and multi-arg calls), enabling live re-verification of `uop/extras/wcoj.odin:107` (`MAX_CAP :: 1 << (size_of(int) * 8 - 2)` in `Stage22TrieHashProof`).

All **91 receipts** (`85` existing + `6` new Stage 25 receipts) were freshly verified and pinned under the single unified `tcb_sha256=3711487ffa14` (`0` unintended code diffs across all `91/91` `*Captured.lean` files under the unified TCB):

- **Track 1 — 6 Stage 24 TinyQuery Targets Patched (`75/75` affected-suite + `40/40` eval Odin tests, `6/6` new `test_stage24_bugfixes.odin` with 0 leaks) & Upgraded to Machine-Checked Fix-Correctness Proofs (6 upgraded receipts, 24 procs, 41 theorems, `+1` net theorem):**
  - `stage24_json_scan_receipt.json` (`Stage24JsonScanProof`, 5 procs, 5 theorems, `2,669` decls / `1,337` theorems): `runtime/json/json.odin:nesting_exceeds` calls `scan(src, limit, 0, true)` — `json_scan_bugfixes` proves universal `{`- and `{{`-prefix nesting-depth detection and `nesting_exceeds_depth_exact`.
  - `stage24_oracle_receipt.json` (`Stage24OracleProof`, 3 procs, 7 theorems, `2,538` decls / `1,287` theorems): `conformance/oracle.odin` rejects `row_count < 0` with `.FAIL`, nil-guards `record(nil, ...)`, and saturates counter increments at `max(int)` (`oracle_bugfixes`).
  - `stage24_guard_receipt.json` (`Stage24GuardProof`, 3 procs, 8 theorems, `3,261` decls / `1,619` theorems): `engine/guard.odin` clamps `NaN`/`±Inf` on all 4 float policy fields to finite defaults and lowercases `is_timeout_error` (`guard_bugfixes`).
  - `stage24_rel_sort_receipt.json` (`Stage24RelSortProof`, 6 procs, 9 theorems, `3,728` decls / `1,991` theorems, 1 `#no_bounds_check` at `strings.odin:616`): `runtime/eval/rel_sort.odin:find_col_or_pos` enforces non-empty pure ASCII `'0'..'9'` digits before `strconv.parse_int(name, 10)`, rejecting `"+1"`/`"_1"`/`"1_0"` (`find_col_or_pos_bugfixes`).
  - `stage24_plan_cache_receipt.json` (`Stage24PlanCacheProof`, 3 procs, 8 theorems, `2,913` decls / `1,583` theorems): `engine/plan_cache.odin` introduces pure base-10 `parse_decimal_u64` rejecting `0x`/`0o`/`0b`/`0z`/`+`/`_` and zeroing all return values on `ok=false` (`parse_decimal_u64_exact`, `plan_cache_bugfixes`).
  - `stage24_statfile_receipt.json` (`Stage24StatfileProof`, 4 procs, 4 theorems, `3,656` decls / `1,925` theorems): `statfile/catalog.odin` eliminates leading `/` on empty `dir` and `//` on trailing-`/` `dir` in `sidecar_path`, and guards `rows <= 0`, empty `c.name`, and `max_freq ∉ [0, 1]` in `unique_columns` (`statfile_bugfixes`).
- **Track 2 — TinyQuery Custom Regexp Engine (1 new receipt, 17 procs, 32 theorems):**
  - `stage25_regexp_receipt.json` (`Stage25RegexpProof`, 17 procs, 32 theorems, `4,355` decls / `2,552` theorems, 1 `#no_bounds_check` at `regexp.odin:238`): unmodified `runtime/eval/regexp.odin` + `eval.odin` — proves `bset_{set,has,invert,has_high,disjoint,fold_ci,add_shorthand,step}`, `ascii_fold`, `fast_{lit_byte,is_escaped_lit,is_meta}`, `parse_brace_quant`, `parse_bracket_class`, `re_write_repl_caps`, `re_write_repl`, and `full_match_repl` + **real bugs proved**: `bset_step` `#no_bounds_check` OOB read UB & UTF-8 lead/continuation byte mis-stepping, `parse_brace_quant` rejecting valid `{0}`/`{0,0}`/`{255}` & lazy `{2}?`, `parse_bracket_class` rejecting `\n`/`\t`/`\r` & shorthand range endpoints `[a-\d]` + dirty-`ByteSet`-on-failure, and `re_write_repl*` unescaped `$$`, `\$1` expansion, and `n_caps > len(caps)` OOB slice read UB.
- **Track 3 — TinyQuery Parquet Thrift Compact Writer ↔ Cross-Module Reader Round-Trips (1 new receipt, 18 procs, 26 theorems):**
  - `stage25_parquet_writer_receipt.json` (`Stage25ParquetWriterProof`, 18 procs, 26 theorems, `4,272` decls / `2,475` theorems; pins both `Stage25ParquetWriterSpec.lean` & `Stage20ThriftCoreCaptured.lean`): unmodified `runtime/parquet/writer.odin` + `parquet.odin`/`thrift.odin` — proves all 18 writer/Snappy/header procs plus **cross-module Odin-to-Odin Writer ↔ Reader round-trips** (`Stage25ParquetWriterCaptured.w_*` ↔ `Stage20ThriftCoreCaptured.read_*` for varint, zigzag, i32, binary, Snappy header, and a 4-value heterogeneous stream `(u:U64, x:I64, y:I32, s:OdinString)` round-tripping end-to-end to exact EOF) + **3 real bugs proved**: universal `w_list_header` negative-count corruption (`count = -1` emits `0xf0|elem` with no varint), `w_field` `i32` delta wrap & `CReader.last: [32]i16` desync at `id = 40000`, depth-32/underflow OOB traps, and 32-bit header truncation collisions.
- **Track 4 — TinyQuery Conformance, Morsel Span, Graphviz & Join Target (4 new receipts, 16 procs, 26 theorems):**
  - `stage25_conformance_receipt.json` (`Stage25ConformanceProof`, 4 procs, 6 theorems, `2,316` decls / `1,162` theorems): unmodified `conformance/conformance.odin` — proves prefix-free `S<len>:<bytes>`, within-/cross-type injectivity, universal `'|'`-joined arbitrary-arity row-key injectivity even with `'|'`/`:`/NUL bytes, plus universal `canonical_str` `i64` length-overflow UB when `i64MaxInt - 20 ≤ v.size ≤ i64MaxInt`.
  - `stage25_morsel_span_receipt.json` (`Stage25MorselSpanProof`, 1 proc `sat_span`, 6 theorems, `2,245` decls / `1,137` theorems): unmodified `runtime/sqlite/morsel.odin` — proves unconditional exact saturating `top - base + 1` across all `I64 × I64`, monotonicity, translation/reflection, split laws, and zero signed-subtraction overflow immunity across `i64Min`/`i64Max`.
  - `stage25_graphviz_receipt.json` (`Stage25GraphvizProof`, 3 procs, 6 theorems, `2,306` decls / `1,069` theorems): unmodified `viz/graphviz.odin` + `uop/ops.odin` — proves `op_symbol` 18-op injectivity & unmapped ops, `node_color` valid 7-byte `#rrggbb` format & unreachable `#444444` fallback, and `stage_desc` 21-stage injectivity & case sensitivity.
  - `stage25_join_target_receipt.json` (`Stage25JoinTargetProof`, 8 procs, 8 theorems, `3,458` decls / `1,853` theorems, 1 `#no_bounds_check` at `strings.odin:616`): unmodified `runtime/eval/rel_join.odin` + helpers — proves `int_hash` full $2^{64}$ bijection, `pair_hash` per-arg bijectivity, `bloom_bits`, `sorted_bucket` `[0, 4096)` safety + unguarded `v < smin` wraparound bug to `-4096`, and **6 real `col_target` bugs** (universal `nouter < 0` / `nouter > len(pair)` OOB panics, inner-scope ambiguity, bare-vs-qualified outer shadowing inversion, duplicate exact match, empty `ref=""` matching `"t."`, and 3-part `"db.t.id"` mismatch).

Measured per [`AGENTS.md`](../AGENTS.md) §5 (fresh OS process per timed run, pre-run `vm_stat` + `load1` gate, per-run process-group RSS cap + wall-clock watchdog, 3 interleaved A/B noise-floor rounds on two identical copies of `./build/leadin` first):

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-17T22:14:52Z–2026-12-17T22:16:43Z` |
| OS / CPU | macOS 26.3 (25D125) / Apple M2 Pro (12 cores) |
| Available RAM at gate | `2,645–3,715 MB` (gate refuses `< 2,048 MB`) |
| Load average (1 min) at gate | `6.94–8.14` (gate refuses `> 24.0`) |
| Watchdog caps | Process-group RSS cap `8,192 MiB`; wall timeout `60 s` (`audit`), `600 s` (`verify-all`) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor (identical `./build/leadin audit` copies, sha256 `2ca3b0575ada1f75`) | med A `73.3 ms` (`898.1, 73.3, 68.8`, internal `240, 65, 62 ms`, round 1 cold codesign cache) vs. med B `71.9 ms` (`358.8, 71.9, 68.9`, internal `65, 64, 62 ms`, round 1 cold codesign cache), wall `Δ = +1.4 ms`, peak RSS `39.9 MiB` |

| Suite Command | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | samples (ms) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `./build/leadin audit` (283 files preflighted + 91 receipts SHA-256; internal audit `62–67 ms`, unified `tcb_sha256=3711487ffa14`) | 69.4 | **71.8** | 74.4 | 39.8 | `71.8, 74.4, 69.4` |
| `./build/leadin verify-all --jobs=12` (91 receipts, 1,016 theorems, 32,007 union decls; median round: `build=186 ms`, `audit_export=15,196 ms`, `odin_kernel=14,769 ms`, internal `total=30,337 ms`) | 29,863.0 | **30,437.0** | 30,591.2 | 1,880.0 | `30591.2, 29863.0, 30437.0` |

- **Scaling takeaway:** Crossing **1,000+ dual-kernel audited theorems** (**+6 TinyQuery targets `85 -> 91`, +85 net audited theorems `931 -> 1,016` [+9.1%], and +2,206 union declarations `29,801 -> 32,007` [+7.4%]**) scales sub-linearly at **`30.44 s` median** (`+6.3%` over Stage 24's `28.62 s`; `odin_kernel` alone `14.77 s` for `32,007` decls — essentially flat vs. Stage 24's `14.79 s`; `1,880.0 MiB` peak RSS — well under the `8,192 MiB` cap), while cryptographic CI `./build/leadin audit` preflights all `283` Lean files and verifies all `91` SHA-256 receipts in **`64 ms` internal** (`71.8 ms` wall median).

---

## Stage 27: `odin-capture` Modularization (`-706` Net TCB LOC), 86/86 Adversarial Negative Tests, Stage 19–24 TinyQuery Readability Pass & Live S3 Stdlib Delegation (91 Receipts, 1,004 Theorems, 31,558 Decls)

Stage 27 hardens and simplifies the TCB, negative test coverage, and TinyQuery proof corpus across the full dual-kernel pipeline (`0 sorry`, `0 custom axioms`, `0 native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only, **0 unintended code drift** across all `91/91` `*Captured.lean` files, `36/36` `odin-kernel --self-test`, **`86/86`** adversarial negative tests, and `545/545` `tc39/test262` differential assertions):

- **Track 1 — `trusted/odin-capture/` Modularization & Live S3 Stdlib Extensions (`-706` net TCB LOC overall):**
  - Split monolithic `trusted/odin-capture/capture.odin` (`11,285 -> 1,815` LOC) into **11** focused modules (`analysis.odin`, `capture.odin`, `const_eval.odin`, `emit.odin`, `expr.odin`, `heap.odin`, `ir.odin`, `loops.odin`, `stdlib.odin`, `stmt.odin`, `types.odin`; **`-808`** net LOC from the refactor alone, `11,085` total LOC after S3 stdlib extensions = **`-760` net Odin LOC**).
  - Added minimal fail-closed TCB support (`+48` net Odin LOC across `const_eval.odin`/`types.odin`/`stdlib.odin`/`expr.odin`/`stmt.odin` + `+54` Lean LOC in `Semantics.lean`, verified **38/38** byte-for-byte against compiled Odin stdlib) for live S3 stdlib delegation: `datetime.Ordinal(N)` constant expressions, typed `.None` (`datetime.Error`) and `nil` (`entity.Percent_Error`) zero-error lowering, fail-closed `.OPAQUE` tuple-element binding rejection (requiring `_` discard), `net.split_url` (`odinNetSplitUrl`), and fuel-free structurally recursive `entity.percent_decode` (`odinEntityPercentDecode`).
- **Track 2 — Expanded Adversarial Negative Test Suite (`86/86 PASSED`, `+50` new tests):**
  - Added [`tests/negative/neg_guards.odin`](../tests/negative/neg_guards.odin) and wired **50** new capture-guard negative tests into [`tests/run_negative_tests.sh`](../tests/run_negative_tests.sh) (read-only struct ordering/field mismatches, nested `defer`, short-circuit mutating RHS, narrow/wide `endian.unchecked_put_u32le`, re-sliced mutable slices, opaque `map`/`[dynamic]`/`ptr` reads/writes/inits/equality, mutating transmute hoisting, fixed-array by-ref index shadowing/aliasing/control-flow, `fields_iterator`, `delete` use-after/nested, `[dynamic]` spread/by-value/multi-mut, non-scalar `size_of`, unsafe `fmt.tprintf`, labeled `continue`, plus positive C-`for` `continue`-post check).
- **Track 3 — Stage 19–24 TinyQuery Readability Pass & Live S3 Re-Verification (`-2,528` net Lean LOC across `examples/tinyquery/TinyQueryVerified/`):**
  - Polished **16** Stage 19–24 TinyQuery targets (**`-44` net Odin LOC** in TinyQuery / **`-370` net Lean LOC** in `examples/tinyquery/`) and re-verified all 3 live stdlib-delegating S3 targets:
    - `stage19_sigv4_receipt.json` (`Stage19Sigv4Proof`, 4 procs, **16 theorems**, `3,735` decls / `2,291` theorems),
    - `stage20_s3_xml_receipt.json` (`Stage20S3XmlProof`, 2 procs `xml_escape`/`scan_tag`, **9 theorems**, `3,011` decls / `1,646` theorems; `-2,158` net Lean LOC after `xml.odin` delegated entity decoding to `core:encoding/entity`),
    - `stage23_s3_dsn_receipt.json` (`Stage23S3DsnProof`, 5 procs, **13 theorems**, `3,655` decls / `2,003` theorems; `sigv4_uri_decode` is now **fuel-free** via `entity.percent_decode`, cutting corpus `fuel_procs` `74 -> 73`).
  - All **91/91** receipts freshly verified and pinned under the single unified `tcb_sha256=c96a91a2c4a2`.

Measured per [`AGENTS.md`](../AGENTS.md) §5 (fresh OS process per timed run, pre-run `vm_stat` + `load1` gate, per-run process-group RSS cap + wall-clock watchdog, 3 interleaved A/B noise-floor rounds on two identical copies of `./build/leadin` first):

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-18T13:54:37Z–2026-12-18T13:56:11Z` |
| OS / CPU | macOS 26.3 (25D125) / Apple M2 Pro (12 cores) |
| Available RAM at gate | `2,635–3,596 MB` (gate refuses `< 2,048 MB`) |
| Load average (1 min) at gate | `5.63–7.88` (gate refuses `> 24.0`) |
| Watchdog caps | Process-group RSS cap `8,192 MiB`; wall timeout `60 s` (`audit`), `600 s` (`verify-all`) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor (identical `./build/leadin audit` copies, sha256 `cde2bd2a767af2d3`) | med A `76.9 ms` (`378.7, 76.9, 73.3`, internal `71, 66, 62 ms`, round 1 cold codesign cache) vs. med B `79.6 ms` (`338.3, 72.9, 79.6`, internal `68, 62, 68 ms`, round 1 cold codesign cache), wall `Δ = -2.7 ms`, peak RSS `38.5 MiB` |

| Suite Command | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | samples (ms) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `./build/leadin audit` (283 files preflighted + 91 receipts SHA-256; internal audit `66–72 ms`, unified `tcb_sha256=c96a91a2c4a2`) | 76.5 | **80.1** | 83.1 | 26.5 | `83.1, 76.5, 80.1` |
| `./build/leadin verify-all --jobs=12` (91 receipts, 1,004 theorems, 31,558 union decls; median round: `build=272 ms`, `audit_export=14,554 ms`, `odin_kernel=15,747 ms`, internal `total=30,692 ms`) | 30,047.1 | **30,703.6** | 31,719.7 | 1,675.7 | `30703.6, 31719.7, 30047.1` |

- **Takeaway:** Cutting **`-706` net TCB LOC**, expanding adversarial negative coverage from `36` to **`86/86`** tests, and cutting **`-2,528` net Lean LOC** across TinyQuery keeps the full **91-receipt / 1,004-theorem / 31,558-decl** dual-kernel corpus at **`30.70 s` median** (`1,675.7 MiB` peak RSS, down `204.3 MiB` from Stage 25's `1,880.0 MiB`) and cryptographic CI `./build/leadin audit` at **`67 ms` internal** (`80.1 ms` wall median, within the `2.7 ms` A/B noise floor).

## Stage 28: 100-Receipt / 1,083-Theorem Milestone — Lakehouse (Delta/Avro/Iceberg), Timezones, Geospatial, Embeddings, Algebra Optimizer, Kernel Bounds & Arrow C (100 Receipts, 1,083 Theorems, 35,376 Decls)

Stage 28 expands the dual-kernel verified corpus to **100 receipts** and **1,083 audited theorems** (`+9` new TinyQuery receipts, `+54` captured procs, `+79` theorems, `0 sorry`, `0 custom axioms`, `0 native_decide`, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only, `36/36` `odin-kernel --self-test`, **`126/126`** adversarial negative tests, and `545/545` `tc39/test262` differential assertions), with all 8 live-drifted TinyQuery receipts re-captured & re-verified (`0` dropped theorems) and all **100/100** receipts pinned under a single unified `tcb_sha256=01cec616a7d7`:

- **Unified Stage 28 TCB Extensions (`+1,722/-74` LOC across `trusted/odin-capture/` + `Semantics.lean`, `+40` negative guard tests -> `126/126`):**
  - Deduplicated pure value-mode `make([]T, n [, alloc])` (`odinMakeSlice`), owned-slice `delete` before non-aliasing return, `Proc_Group` overload dispatch, fixed-array `arr[:]` mut writeback (`arrayToFixed`), `/=` (`Quo_Eq`), `endian.unchecked_put_u32be`, and `u128ToU8`/`i8ToU64`.
  - `core:time/datetime` pure types/procs (`Date`, `TZ_Date_Kind`, `TZ_Transition_Date`, `TZ_RRule`, `unsafe_date_to_ordinal`, `unsafe_ordinal_to_date`, `day_of_week`, `last_day_of_month`, `is_leap_year`), `math.floor_div[mod]`, 1-arg `strconv.parse_int`, named `allocator = ...` erasure, and `fmt.aprintf` `%02d`/`%04d`/`%c`.
  - `f32` (`OdinFloat32`) + bit-exact `f32ToF64` widening, `slice.reinterpret([]byte, []f32)` + reinterpreted `copy`, checked little-endian `endian.{put,get}_*`, tagged `union` types, `math.is_inf`, and IEEE-754 `f64` 2-arg `min`/`max`.
  - `strings.contains_rune` ASCII literals, opaque `rawptr`/`proc` struct fields, `math.ceil`, `transmute(u64)` on `f64`, unified `eval_expr_sizeof` preserving both callee-shadowing (`size_of`) and local/package argument shadowing guards, `cstring`, fuel-bounded self-recursion, and type-scoped `reachable_read_fields` single-self-pointer recursive structs (`inductive` emission with `mk_none`/`mk_some` without false cross-struct field collisions).
- **9 New Verified TinyQuery Targets (`+79` theorems, `+54` procs):**
  - **Track 1 — Lakehouse Delta & Avro (`+17` theorems):** `stage28_delta_receipt.json` (`Stage28DeltaProof`, 5 procs, **9 theorems**, `4,450` decls / `2,582` theorems) and `stage28_avro_receipt.json` (`Stage28AvroProof`, 11 procs, **8 theorems**, `4,003` decls / `2,297` theorems).
  - **Track 2 — Timezones (`+15` theorems):** `stage28_timezones_receipt.json` (`Stage28TimezonesProof`, 10 procs, **15 theorems**, `4,847` decls / `3,096` theorems).
  - **Track 3 — Iceberg, Geospatial & Embeddings (`+20` theorems):** `stage28_iceberg_receipt.json` (`Stage28IcebergProof`, 6 procs, **8 theorems**, `3,399` decls / `1,707` theorems), `stage28_geospatial_receipt.json` (`Stage28GeospatialProof`, 2 procs, **4 theorems**, `3,115` decls / `1,548` theorems), and `stage28_embeddings_receipt.json` (`Stage28EmbeddingsProof`, 8 procs, **8 theorems**, `4,182` decls / `2,332` theorems).
  - **Track 4 — Algebra Optimizer, Kernel Bounds/ASOF & Arrow C (`+27` theorems):** `stage28_algebra_opt_receipt.json` (`Stage28AlgebraOptProof`, 5 procs, **10 theorems**, `3,194` decls / `1,666` theorems), `stage28_kernel_bounds_receipt.json` (`Stage28KernelBoundsProof`, 4 procs under `--mono=T=i64`, **10 theorems**, `3,871` decls / `2,145` theorems, 1 `#no_bounds_check` at `kernel.odin:738`), and `stage28_arrow_c_receipt.json` (`Stage28ArrowCProof`, 3 procs, **7 theorems**, `3,346` decls / `1,760` theorems, 1 `#no_bounds_check` at `arrow_c.odin:108`).
- **Live Source Drift Sync (`8` receipts refreshed cleanly, `0` theorems dropped):** Re-captured and re-verified `stage19_canonical`, `stage20_columns`, `stage23_parse_select`, `stage24_rel_sort`, `stage24_rewrite`, `stage25_join_target`, `stage28_kernel_bounds`, and `stage2_batchkind` against live `/Users/cyberistic/Documents/tinyquery/` alongside all 92 unchanged receipts under unified `tcb_sha256=01cec616a7d7`.

Measured per [`AGENTS.md`](../AGENTS.md) §5 (fresh OS process per timed run, pre-run `vm_stat` + `load1` gate, per-run process-group RSS cap + wall-clock watchdog, 3 interleaved A/B noise-floor rounds on two identical copies of `./build/leadin` first):

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-18T17:29:32Z–2026-12-18T17:31:00Z` |
| OS / CPU | macOS 26.3 (25D125) / Apple M2 Pro (12 cores) |
| Available RAM at gate | `6,408–6,899 MB` (gate refuses `< 2,048 MB`) |
| Load average (1 min) at gate | `3.96–5.92` (gate refuses `> 24.0`) |
| Watchdog caps | Process-group RSS cap `8,192 MiB`; wall timeout `60 s` (`audit`), `600 s` (`verify-all`) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor (identical `./build/leadin audit` copies, sha256 `2cb68b8dd39208ea`) | med A `118.6 ms` (`682.0, 118.2, 118.6`, internal `186, 65, 65 ms`, round 1 cold codesign cache) vs. med B `122.0 ms` (`364.4, 122.0, 117.5`, internal `84, 65, 63 ms`, round 1 cold codesign cache), wall `Δ = -3.4 ms`, peak RSS `44.8 MiB` |

| Suite Command | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | samples (ms) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `./build/leadin audit` (310 files preflighted + 100 receipts SHA-256; internal audit `63 ms`, unified `tcb_sha256=01cec616a7d7`) | 119.0 | **119.2** | 121.1 | 44.9 | `119.0, 121.1, 119.2` |
| `./build/leadin verify-all --jobs=12` (100 receipts, 1,083 theorems, 35,376 union decls; median round: `build=416 ms`, `audit_export=13,774 ms`, `odin_kernel=14,532 ms`, internal `total=28,833 ms`) | 27,940.4 | **28,843.5** | 29,054.5 | 2,901.2 | `28843.5, 29054.5, 27940.4` |

- **Takeaway:** Scaling the dual-kernel corpus past the **100-receipt / 1,083-theorem / 35,376-decl** milestone with **126/126** adversarial negative tests keeps end-to-end Seatbelt `verify-all --jobs=12` at **`28.84 s` median** (`2,901.2 MiB` peak RSS) and cryptographic CI `./build/leadin audit` at **`63 ms` internal** (`119.2 ms` wall median, within the `3.4 ms` A/B noise floor).

---

## Stage 29: Patch & Re-Prove All 9 Stage 28 TinyQuery Targets (100 Receipts, 1,086 Theorems, 35,709 Decls)

Stage 29 re-captures and upgrades all **9** Stage 28 TinyQuery targets (`+4` procs `54 -> 58`, `+3` net audited theorems `79 -> 82`) to post-bugfix universal safety proofs with **zero `trusted/` TCB changes** (unified `tcb_sha256=01cec616a7d7`, `0 sorry`, `0 custom axioms`, `0 native_decide`, `0` forbidden tokens across all `27` `Stage28*.lean` files, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only, `36/36` `odin-kernel --self-test`, `126/126` adversarial negative tests, `545/545` `tc39/test262` differential assertions, and **`122/122`** combined TinyQuery Odin regression tests passing in `548.61 ms` with `ODIN_TEST_TRACK_MEMORY=true` and `0` leaks across all 9 new Stage 28 bugfix tests):

- **Track 1 — Lakehouse Avro, Delta & Iceberg (`25` theorems, `22` procs):**
  - `stage28_avro_receipt.json` (`Stage28AvroProof`, 11 procs, **8 theorems**, `4,031` decls / `2,327` theorems): universal negative-`pos` & `i64Max` signed-addition overflow safety in `ar_byte`/`ar_bytes`, Avro varint/zigzag/string round-trips, and non-negative & RFC 8878 reserved-bit-3 validation in `zstd_frame_content_size`.
  - `stage28_delta_receipt.json` (`Stage28DeltaProof`, 5 procs, **9 theorems**, `4,449` decls / `2,581` theorems, 1 `#no_bounds_check` at `strings.odin:616`): empty Z85 round-trip `z85_encode_decode_empty_roundtrip`, Z85 overflow boundary, `parse_delta_commit_version`, `eval_cell_less`, alongside Roaring64/32 overflow & bitmap-container regression coverage in TinyQuery.
  - `stage28_iceberg_receipt.json` (`Stage28IcebergProof`, 6 procs, **8 theorems**, `3,391` decls / `1,699` theorems): strict Iceberg v2 Appendix D exact byte-length enforcement (`iceberg_decode_bound_exact_length_safety`), LE `i32`/`i64`/`f64` round-trips, `find_col_ci`, and `eval_cell_eq`.
- **Track 2 — Timezones, Geospatial & Embeddings (`27` theorems, `20` procs):**
  - `stage28_timezones_receipt.json` (`Stage28TimezonesProof`, 10 procs, **15 theorems**, `4,970` decls / `3,219` theorems): strict `parse_fixed_offset` rejecting base-0 hex/binary/sign/underscore injection, sub-minute LMT `epoch_to_iso`/`iso_to_epoch` round-trip & overflow-safe arithmetic, `parse_iso_parts` calendar & fractional-minute validation, `tz_validate_name`, and POSIX `rrule_transition_utc`/`tz_rrule_offset`.
  - `stage28_geospatial_receipt.json` (`Stage28GeospatialProof`, 2 procs, **4 theorems**, `3,253` decls / `1,638` theorems, 1 `#no_bounds_check` at `geospatial.odin:122`): `ring_bbox` empty-ring safety (`ring_bbox_exact_and_empty_safe`) and `st_point_in_ring` ray-casting bounds safety & degenerate/band exclusion.
  - `stage28_embeddings_receipt.json` (`Stage28EmbeddingsProof`, 8 procs, **8 theorems**, `4,210` decls / `2,365` theorems, 1 `#no_bounds_check` at `embeddings.odin:368`): strict `PGV4` header/length validation (`pgvector_unpack_f32_strict_validation`), bit-exact `pgvector_pack_f32`/`pgvector_unpack_f32` round-trip, `quantize_bits_f64`, `is_finite`, `knn_worse`, `parse_metric`, `is_ident_char`, and `skip_sql_quoted`.
- **Track 3 — Algebra Optimizer, Kernel Bounds/ASOF & Arrow C (`30` theorems, `16` procs):**
  - `stage28_algebra_opt_receipt.json` (`Stage28AlgebraOptProof`, 6 procs, **11 theorems**, `3,256` decls / `1,705` theorems): `strip_sort_kw`/`sort_term_col` tab/multi-space stripping & idempotence, `is_valid_col_name`/`col_matches_name` rejecting empty/leading-dot/trailing-dot names, `is_safe_const_val`, plus `match_rn_upper_bound` `min(i64)` guard in TinyQuery.
  - `stage28_kernel_bounds_receipt.json` (`Stage28KernelBoundsProof`, 6 procs under `--mono=T=i64`, **11 theorems**, `3,951` decls / `2,208` theorems, 1 `#no_bounds_check` at `kernel.odin:758`): saturating `sat_add_i64`/`sat_mul_i64` eliminating all 7 `kernel_bound_bytes` signed-`i64` overflow & non-finite `row_mult_max` bugs, `asof_bsearch_num` UB-freedom & exactness, and IEEE-754 total-order `f64_total_cmp`/`f64_key_bits`.
  - `stage28_arrow_c_receipt.json` (`Stage28ArrowCProof`, 4 procs, **8 theorems**, `3,365` decls / `1,778` theorems, 1 `#no_bounds_check` at `arrow_c.odin:108`): strict `is_timestamp_format` validation & single-level dictionary index validation (`format_kind_strict_validation_and_dict_safety`), `kind_arrow_format` round-trip, and bounds-verified `set_bit`.

Measured per [`AGENTS.md`](../AGENTS.md) §5 (fresh OS process per timed run, pre-run `vm_stat` + `load1` gate, per-run process-group RSS cap + wall-clock watchdog, 3 interleaved A/B noise-floor rounds on two identical copies of `./build/leadin` first):

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-18T18:58:10Z–2026-12-18T18:59:34Z` |
| OS / CPU | macOS 26.3 (25D125) / Apple M2 Pro (12 cores) |
| Available RAM at gate | `7,191–7,233 MB` (gate refuses `< 2,048 MB`) |
| Load average (1 min) at gate | `3.81–6.53` (gate refuses `> 24.0`) |
| Watchdog caps | Process-group RSS cap `8,192 MiB`; wall timeout `60 s` (`audit`), `600 s` (`verify-all`) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor (identical `./build/leadin audit` copies, sha256 `2cb68b8dd39208ea`) | med A `76.6 ms` (`527.6, 73.1, 76.6`, internal `135, 66, 63 ms`, round 1 cold codesign cache) vs. med B `74.8 ms` (`383.7, 74.8, 73.6`, internal `80, 65, 63 ms`, round 1 cold codesign cache), wall `Δ = +1.8 ms`, peak RSS `45.0 MiB` |

| Suite Command | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | samples (ms) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `./build/leadin audit` (310 files preflighted + 100 receipts SHA-256; internal audit `63–65 ms`, median `64 ms`, unified `tcb_sha256=01cec616a7d7`) | 74.2 | **76.9** | 78.3 | 45.0 | `76.9, 74.2, 78.3` |
| `./build/leadin verify-all --jobs=12` (100 receipts, 1,086 theorems, 35,709 union decls; median round: `build=406 ms`, `audit_export=12,581 ms`, `odin_kernel=13,930 ms`, internal `total=27,109 ms`) | 26,894.5 | **27,168.3** | 28,541.4 | 3,112.8 | `28541.4, 27168.3, 26894.5` |

- **Takeaway:** Upgrading all 9 Stage 28 TinyQuery targets to post-fix universal safety proofs (`1,083 -> 1,086` audited theorems, `35,376 -> 35,709` union decls, `0` TCB changes) runs end-to-end Seatbelt `verify-all --jobs=12` in **`27.17 s` median** (`3,112.8 MiB` peak RSS, well under the `8,192 MiB` cap) and cryptographic CI `./build/leadin audit` in **`64 ms` internal** (`76.9 ms` wall median, within the `1.8 ms` A/B noise floor).

---

## Stage 30: TinyBound V5, Plan-083 Multi-Query, Miss-Fuse & Degenerate WCOJ + Full Live TinyQuery Sync (106 Receipts, 1,158 Theorems, 38,854 Decls)

Stage 30 expands the dual-kernel verified corpus to **106 receipts** and **1,158 audited theorems** (`+6` new TinyQuery receipts, `+37` captured procs, `+72` theorems, `0 sorry`, `0 custom axioms`, `0 native_decide`, `0` forbidden tokens across all `18` `Stage30*.lean` files + `7` adapted Stage 20–25 files, standard Lean axioms `{propext, Classical.choice, Quot.sound}` only, `36/36` `odin-kernel --self-test`, **`223/223`** adversarial negative tests, and `545/545` `tc39/test262` differential assertions), while re-syncing and re-verifying all **62** live-drifted TinyQuery receipts under one unified `tcb_sha256=522ceda2bc4d`:

- **Unified Stage 30 TCB Extensions (`trusted/odin-capture/` `13,984` LOC + `Semantics.lean` `1,671` LOC + `SepHeap.lean` `1,250` LOC; `+97` distinct negative guard tests -> `223/223`):**
  - Acyclic read-only `^OtherStruct` fields (`has_ro_ptr_param`) and local `x := &e` read-only address-of bindings (`stmt_mutates_ident_or_alias` aliasing & escape fail-closed guards).
  - Deduplicated `make([dynamic]T, ...)` (`odinMakeDynSlice`, lossless `i64` length/cap check + single `let __mklen`), `clear(&dyn)`, owned `[dynamic]T` returns + safe owned-local `return local_dyn[:]` / `return fresh_struct.f[:]` (only for fresh local structs without `defer`/reassignment/dyn-params), read-only multi-pointer parameter analysis (`expr_ptr_param_strictly_readonly` / `stmt_ptr_param_strictly_readonly`), and full `expr_contains_dyn_slice_view` (incl. `readonly_dyn`) + `stmt_mutates_dyn_var` range-mutation guards across both `^[dynamic]T` and local `[dynamic]T`.
  - `fmt.sbprintf` (builder alias/named/percent/shadow guards), `slice.sort` (`odinSliceSort` over strictly-ordered ints/strings on mutable local `[dynamic]T`), `strings.split` (`odinStringSplit` requiring non-empty compile-time constant separator + allocator/shadow guards), local constant lookup + shift `< 64` guard in `parse_const_int_expr`, and unified `is_shadowed_builtin_ident` covering `local_procs` & `local_pure_procs`.
  - `--profile=sep-heap` nullable `HEAP_I64_SLICE` + `raw_data` pointer equality + `slice.equal`, `[N]i64` & `[N][M]i8` `HEAP_ARR_PTR` heap array ops, and checked `intrinsics.overflow_add` (`i64OverflowAdd`).
- **6 New Verified TinyQuery Targets (`+72` theorems, `+37` procs):**
  - **Track 1 — TinyBound V5 (`+24` theorems):** `stage30_ambi_receipt.json` (`Stage30AmbiProof`, 10 procs, **14 theorems**, `3,965` decls / `2,170` theorems) and `stage30_filter_band_receipt.json` (`Stage30FilterBandProof`, 4 procs, **10 theorems**, `3,923` decls / `2,138` theorems).
  - **Track 2 — Plan-083 Multi-Query UOp (`+15` theorems):** `stage30_batch_receipt.json` (`Stage30BatchProof`, 7 procs under `--mono=T=i64`, **11 theorems**, `3,727` decls / `1,971` theorems) and `stage30_cut_beam_receipt.json` (`Stage30CutBeamProof`, 1 proc, **4 theorems**, `2,812` decls / `1,329` theorems).
  - **Track 3 — Engine Miss-Fuse (`+12` theorems):** `stage30_miss_fuse_receipt.json` (`Stage30MissFuseProof`, 11 procs, **12 theorems**, `3,892` decls / `2,056` theorems).
  - **Track 4 — Degenerate WCOJ (`+21` theorems):** `stage30_wcoj_degen_receipt.json` (`Stage30WcojDegenProof`, 4 procs under `--profile=sep-heap`, **21 theorems**, `3,625` decls / `2,041` theorems).
- **Live Source Drift Sync (`62` existing TinyQuery receipts refreshed cleanly, `0` theorems dropped):** Re-captured all 62 live-drifted TinyQuery receipts; 58 compiled with zero proof changes, and 4 (`stage20_thrift_core`, `stage23_sqlite_pull`, `stage24_sql_emit`, `stage25_parquet_writer` — incl. live TinyQuery's upgraded LZ77 hash-table `snappy_encode` proved parametrically without unfolding `[4096]i32`) were adapted cleanly with 100% theorem preservation under unified `tcb_sha256=522ceda2bc4d`.

Measured per [`AGENTS.md`](../AGENTS.md) §5 (fresh OS process per timed run, pre-run `vm_stat` + `load1` gate, per-run process-group RSS cap + wall-clock watchdog, 3 interleaved A/B noise-floor rounds on two identical copies of `./build/leadin` first):

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-20T02:55:45Z–2026-12-20T02:57:28Z` |
| OS / CPU | macOS 26.3 (25D125) / Apple M2 Pro (12 cores) |
| Available RAM at gate | `4,393–6,890 MB` (gate refuses `< 2,048 MB`) |
| Load average (1 min) at gate | `6.81–9.83` (gate refuses `> 24.0`) |
| Watchdog caps | Process-group RSS cap `8,192 MiB`; wall timeout `180 s` (`audit`), `240 s` (`verify-all`) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor (identical `./build/leadin audit` copies) | med A `125.0 ms` (`848.1, 116.4, 125.0`, round 1 cold codesign cache) vs. med B `127.1 ms` (`457.7, 120.8, 127.1`, round 1 cold codesign cache), `\|Δ\| = 2.1 ms` (`1.65%`), peak RSS `49.2 MiB` |

| Suite Command | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | samples (ms) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `./build/leadin audit` (328 files preflighted + 106 receipts SHA-256; internal audit `80–82 ms`, median `82 ms`, unified `tcb_sha256=522ceda2bc4d`) | 117.5 | **125.8** | 128.3 | 49.2 | `128.3, 117.5, 125.8` |
| `./build/leadin verify-all --jobs=12` (106 receipts, 1,158 theorems, 38,854 union decls; median round: `build=433 ms`, `audit_export=18,281 ms`, `odin_kernel=14,933 ms`, internal `total=33,463 ms`) | 31,400.0 | **33,510.0** | 35,510.0 | 3,304.5 | `35510, 31400, 33510` |

- **Takeaway:** Scaling the dual-kernel corpus to **106 receipts / 1,158 theorems / 38,854 union decls** with **223/223** adversarial negative tests keeps end-to-end Seatbelt `verify-all --jobs=12` at **`33.51 s` median** (`3,304.5 MiB` peak RSS, well under the `8,192 MiB` cap) and cryptographic CI `./build/leadin audit` at **`82 ms` internal** (`125.8 ms` wall median, within the `2.1 ms` / `1.65%` A/B noise floor).

---

## Stage 31: Patch & Re-Prove All 6 Stage 30 TinyQuery Targets (106 Receipts, 1,159 Theorems, 38,871 Decls)

Stage 31 patches all Stage 30 bugs across TinyBound V5 (`ambi.odin`, `filter_band.odin`), Plan-083 multi-query (`batch.odin`, `cut_beam.odin`, `miss_fuse.odin`), and degenerate WCOJ (`wcoj_degen.odin`) and upgrades all **6** Stage 30 targets (`+1` proc `37 -> 38`, `+1` net audited theorem `72 -> 73`, total **`1,159`** audited theorems across **`106`** receipts and **`951`** TinyQuery theorems) to post-fix universal safety, soundness, termination, and SQLi-freedom proofs with **zero `trusted/` TCB changes** (unified `tcb_sha256=522ceda2bc4d`, `0 sorry`, `0 custom axioms`, `0 native_decide`, `0` forbidden tokens across all `18` `Stage30*.lean` files, standard Lean axioms `{Classical.choice, Quot.sound, propext}` only, `36/36` `odin-kernel --self-test`, `223/223` adversarial negative tests, `545/545` `tc39/test262` differential assertions, `4/4` touched TinyQuery packages `odin check -vet` silent, **`8/8`** new Stage 30 bugfix tests passing in `245.59 ms` with `0` leaks, and **`86/86`** combined affected-package Odin tests passing in `1.13 s` with `ODIN_TEST_TRACK_MEMORY=true` and `0` leaks in touched files):

- **Track 1 — TinyBound V5 (`24` theorems, `14` procs):**
  - `stage30_ambi_receipt.json` (`Stage30AmbiProof`, 10 procs, **14 theorems**, `3,966` decls / `2,169` theorems): `s[i]`/`s_chord` `{0,1}` + nil validation, degree-sum conservation `!= 3`/`!= 6`, `cov[v]`/`tot` `NaN`/`Inf` cover-cert guards preserving exact `1.0` cover certs, and divide-even-before-`sat_mul` overflow safety across `c2`/`c3`.
  - `stage30_filter_band_receipt.json` (`Stage30FilterBandProof`, 4 procs, **10 theorems**, `3,910` decls / `2,127` theorems): `n_cols`/`sk`/`nm`/`bi` bounds guards, power-of-2 `pk_ht` bounded `0..<n_ht` probe termination, `sat_add` + `col_idx < 0 || int(s) < total_hashes` guards, and `bi >= 256 || nm >= FILTER_BAND_MAX` fallback to unbanded cap.
- **Track 2 — Plan-083 Multi-Query (`27` theorems, `20` procs):**
  - `stage30_batch_receipt.json` (`Stage30BatchProof`, 7 procs under `--mono=T=i64`, **11 theorems**, `3,758` decls / `1,983` theorems): `interval_is_empty`/`interval_contains_value` `NaN` & open-`±Inf` endpoint rejection plus nil guards in `atoms_connected`/`filter_miss_batch`.
  - `stage30_cut_beam_receipt.json` (`Stage30CutBeamProof`, 1 proc, **4 theorems**, `2,928` decls / `1,412` theorems): `normalize_cut_cost` `NaN`/`±Inf` clamping and empty valid-miss guard in `plan_miss_cuts_bounded`.
  - `stage30_miss_fuse_receipt.json` (`Stage30MissFuseProof`, 12 procs, **12 theorems**, `3,994` decls / `2,135` theorems): universal `AllQuotesDoubled` SQLi-freedom via 7-line `write_sql_str_lit`, `dialect.quote_ident` on pool CTE/out aliases, automatic `entity_pk` projection, required-metadata validation, and nil/`NaN`/`±Inf` guards in `cut_jit_key`/`cut_jit_observe`.
- **Track 3 — Degenerate WCOJ (`22` theorems, `4` procs):**
  - `stage30_wcoj_degen_receipt.json` (`Stage30WcojDegenProof`, 4 procs under `--profile=sep-heap`, **22 theorems**, `3,351` decls / `1,804` theorems): length-first `degen_cols_match`, narrowed 2-arg by-value `degen_extract_self_join` returning `Degen_Self_Join` with empty-atom & short-column guards (eliminating aliasing/stale-buffer/nil-ptr UB), per-worker `degen_chk_add` reduction eliminating silent 2⁶⁴ `atomic_add` wrap, saturating `count_only` semiring homomorphism across triangle/C4/Chordal4/K4/Winged-C4, and `build_degen_graph` `i32` bounds safety (`w7_build_degen_graph_i32_bounds`).

Measured per [`AGENTS.md`](../AGENTS.md) §5 (fresh OS process per timed run, pre-run `vm_stat` + `load1` gate, per-run process-group RSS cap + wall-clock watchdog, 3 interleaved A/B noise-floor rounds on two identical copies of `./build/leadin` first):

| Gate | Observed Value |
| :--- | :--- |
| Date (UTC) | `2026-12-20T04:44:12Z–2026-12-20T04:46:12Z` |
| OS / CPU | macOS 26.3 (25D125) / Apple M2 Pro (12 cores) |
| Available RAM at gate | `4,440–5,735 MB` (gate refuses `< 2,048 MB`) |
| Load average (1 min) at gate | `5.11–12.44` (gate refuses `> 24.0`) |
| Watchdog caps | Process-group RSS cap `8,192 MiB`; wall timeout `60 s` (`audit`), `300 s` (`verify-all`) |
| Rounds per benchmark | 3 fresh processes each |
| A/B noise floor (identical `./build/leadin audit` copies, sha256 `665cceade7fcc72e`) | med A `152.6 ms` (`625.7, 152.6, 114.7`, internal `208, 78, 75 ms`, round 1 cold codesign cache) vs. med B `115.1 ms` (`379.9, 111.1, 115.1`, internal `77, 76, 76 ms`, round 1 cold codesign cache), wall `\|Δ\| = 37.5 ms` (internal median `78 ms` vs `76 ms`, `\|Δ\| = 2 ms`), peak RSS `49.5 MiB` |

| Suite Command | min (ms) | median (ms) | max (ms) | Peak RSS (MiB) | samples (ms) |
| :--- | ---: | ---: | ---: | ---: | :--- |
| `./build/leadin audit` (328 files preflighted + 106 receipts SHA-256; internal audit `77–83 ms`, median `80 ms`, unified `tcb_sha256=522ceda2bc4d`) | 113.9 | **116.8** | 118.6 | 49.4 | `118.6, 116.8, 113.9` |
| `./build/leadin verify-all --jobs=12` (106 receipts, 1,159 theorems, 38,871 union decls; median round: `build=435 ms`, `audit_export=22,266 ms`, `odin_kernel=17,949 ms`, internal `total=40,779 ms`; fastest r3: `34,194 ms`) | 34,281.8 | **40,885.1** | 42,245.9 | 2,839.8 | `40885.1, 42245.9, 34281.8` |

- **Takeaway:** Upgrading all 6 Stage 30 TinyQuery targets to post-fix universal safety, soundness, and SQLi-freedom proofs (`1,158 -> 1,159` audited theorems, `38,854 -> 38,871` union decls, `0` TCB changes, unified `tcb_sha256=522ceda2bc4d`) keeps cryptographic CI `./build/leadin audit` at **`80 ms` internal** (`116.8 ms` wall median, `49.4 MiB` peak RSS) and end-to-end Seatbelt `verify-all --jobs=12` at **`40.89 s` median / `34.28 s` min** (`2,839.8 MiB` peak RSS, well under the `8,192 MiB` cap).

