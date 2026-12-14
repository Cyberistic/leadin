<p align="center">
  <img src="docs/images/logo.png" alt="leadin' logo" width="100%">
</p>

# leadin'

**`leadin'`** (*Lean + Odin*) is a formal verifier for [Odin](https://odin-lang.org/) backed by [Lean 4](https://lean-lang.org/). Its architecture, trust-boundary separation, pre-elaboration auditing, and receipt design are directly inspired by Google's [**Anneal**](https://github.com/google/anneal) verifier for Rust — full credit to the Anneal team for pioneering this blueprint.

`leadin'` takes three ingredients: your **Odin program**, your **specification** of intended behavior (out-of-line in Lean or inline via `// @leadin:ensures`), and your **proof** that the program satisfies it. `leadin'` captures the real Odin AST directly via Odin's own parser, validates proofs inside an OS-sandboxed Lean 4 kernel, and emits a SHA-256-pinned **receipt** recording what was *proven*, what was *assumed* (taint), and the exact human review surface.

> [!WARNING]
> `leadin'` is experimental research software under active development. It fails closed on unsupported Odin constructs rather than silently approximating them.

## Why `odin check` is not enough

Odin's compiler enforces types and memory layout, and inserts runtime slice bounds checks — unless suppressed with `#no_bounds_check` or bypassed via `rawptr` arithmetic and `intrinsics.unaligned_load`/`unaligned_store`. Even without raw pointers, Odin's type system cannot rule out division by zero, out-of-range shifts, nil dereferences, out-of-bounds sub-slices, or semantic bugs against a domain contract.

`leadin'` makes those obligations machine-checked from first principles:

| | Odin | `leadin'` |
| :--- | :--- | :--- |
| **Command** | `odin check -vet` | `leadin verify` / `leadin audit` |
| **Contract surface** | Odin types | Odin types + formal specifications (out-of-line Lean or inline `// @leadin:ensures`) |
| **Guarantee** | Type-checked Odin | Verified procedures are UB-free (including `#no_bounds_check` & `rawptr`) and obey stated specs[^1] |
| **Boundary** | `#no_bounds_check`, `rawptr`, FFI are unchecked | Unsupported constructs fail closed; FFI and concurrency remain outside the verified subset |
| **Human review surface** | Entire implementation + unsafe regions | Specifications + TCB (`trusted/`) + verification receipt |

[^1]: Conditional on an uncompromised toolchain, sound `trusted/` semantics/capture, and valid stated assumptions in each receipt's `taint` ledger.

## How `leadin'` earns your trust

Following [google/anneal](https://github.com/google/anneal), `leadin'` separates **finding a proof** (`theory/`, untrusted proof scripts) from **checking a proof** (`trusted/`, Lean 4's kernel):

1. **Small, auditable TCB (`trusted/`):**
   - **`trusted/odin-capture/`**: Parses real `.odin` files with Odin's stdlib `core:odin/parser` + `core:odin/ast`, hashes all inputs (SHA-256), and emits deterministic Lean 4 across two profiles: a default scalar/single-mut profile and `--profile=sep-heap` for multi-`rawptr` memory kernels, plus `--mono` for polymorphic `$T`/`$DESC` generics, `--total-folds` for fuel-free monotonic loops, and `--certify-ir` for deep-embedded IR emission.
   - **`trusted/odin-kernel/`**: Independent parallel Lean 4 CIC dual-kernel checker written in Odin (`ast.odin`, `kernel.odin`, `parser.odin`, `main.odin`) using a `u32`-indexed two-tier hash-consed arena, `core:math/big` arbitrary-precision `BigNat`, UTF-8 `String.ofList` reduction, structure-eta recursor reduction, full soundness enforcement (anti-shadowing/no-duplicates, DAG acyclicity, universe-parameter scoping, canonical `propext`/`Classical.choice`/`Quot.sound` checking, `Prop -> Type` projection guard, constructor strict positivity incl. nested inductives + universe bounds, and recursor rule/K-flag/large-elim/RHS checking; **36** self-tests), per-declaration `--profile-ms=<N>` profiling/stall diagnostics, and lock-free `--jobs=N` checking over ASCII `.export` and binary `LDX1` (`.ldx`) exports — integrated end-to-end into `leadin verify`, `leadin verify-all`, and `leadin audit` (`"dual_kernel"` receipt contract).
   - **`trusted/lean/`**: Minimal Odin abstract-machine semantics (`Semantics.lean`), a proved provenance-tagged Separation-Logic Heap PCM with dynamic `allocBlock`/`freeBlock` (`SepHeap.lean`), bit-exact binary64 floats (`IEEE754.lean`), deep-embedded reference operational semantics (`OdinIR.lean`), the single-pass kernel theorem auditor (`Audit.lean`), and the RC=1 in-place flat/binary proof exporter (`Export.lean` + `LeadinExportMain.lean`) fused directly into `leadin-audit --export-ldx` / `--batch`.
   - **`trusted/cli/`**: Default-deny syntactic preflight (`preflight.odin` — blocking `sorry`, `axiom`, `unsafe`, `native_decide`, `macro`, `elab`, `#eval`, `IO.FS`, etc. before Lean elaborates), macOS Seatbelt OS process sandboxing (`sandbox.odin` around `lake build` and `leadin-audit`), and tamper-evident JSON receipt verification (`leadin audit`).

2. **Kernel-checked isolation & translation correspondence:**
   - `Audit.lean` verifies `#print axioms` contains only standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`) and enforces **statement-origin separation** (theorem types may only mention Lean core, `LeadinTrusted`, captured modules, and explicit spec modules — never `LeadinTheory`).
   - Under `--certify-ir`, `leadin'` emits both the lowered Lean definition and its deep-embedded `OdinIR` AST so Lean's kernel checks `<proc>_ir_correspondence` directly; `leadin audit` rejects any receipt claiming IR certification without its kernel-checked correspondence theorem.

3. **Adversarial red-teaming (fail-closed by construction):**
   - [`tests/run_negative_tests.sh`](tests/run_negative_tests.sh) continuously tests **36** hostile inputs — `sorry`, custom axioms, elaborator/`native_decide`/`implemented_by` smuggling, `LeadinTheory` tampering, div-by-zero, `#no_bounds_check` OOB, nil/dangling/OOB `rawptr` dereferences, multi-mut aliasing, false IR correspondence, unproved IR-cert receipts, forbidden inline specs, tampered/unsandboxed/missing-`dual_kernel` receipts, and forged/cyclic/forged-`propext` `.export`/`LDX1` proof exports — all must be rejected.

## Experimental Results (TinyQuery, Odin Stdlib Crypto, ZKP, BB(5) & Quantum/Shor)

`leadin'` currently verifies **285 audited theorems** across **35 targets** (0 `sorry`, 0 custom axioms, 0 `native_decide`) checked by **both** Lean 4's kernel and our hardened independent Odin dual-kernel (`35/35` receipts, `285/285` theorems), backed by **1,107 differential compiler grounding cases** (`odin -o:none` vs. `odin -o:speed` vs. Lean `Captured` vs. `OdinIR`) and **36 adversarial negative tests**:

- **TinyQuery (`examples/tinyquery/`, 25 targets, 171 theorems):** 3VL evaluator, `cmp`, `like_match`, `like_static_prefix`, `next_utf8_prefix`, `TinyBound` shard bitmasks & Count-Min-Max sketches, Parquet V2 LEB128/ZigZag, bit-unpacking (`read_bits_u64` + `raw_data` unaligned load) & Thrift Compact Protocol decoders, unsafe `rawptr` Snappy `move16`/`copy_literal` & self-aliasing LZ77 `copy_run`, and polymorphic `topn.odin` binary heap with `#no_bounds_check` loops.
- **Odin Stdlib Crypto (`examples/crypto/`, 7 targets, 89 theorems):** Direct zero-edit verification of Odin's official `core:crypto/` — **ChaCha20** `quarter_round` ($2^{128}$ bijectivity + RFC 8439 §2.1.1 vector), **NIST FIPS-204 post-quantum ML-DSA (Dilithium)** `montgomery_reduce`/`reduce32`/`caddq` (congruence mod $Q = 8380417$ and sharp bounds), **`_subtle`** constant-time equality (`byte_eq`/`u32_eq`/`u64_eq`), **SHA-256** (`core:crypto/sha2/sha2.odin`, 10 theorems: bit-exact FIPS 180-4 `Ch`/`Maj`/`Σ₀`/`Σ₁`/`σ₀`/`σ₁`, `sha2_transf` short-input no-op, and NIST empty / `"abc"` / two-block compression vectors), **Curve25519 Field51** (`core:crypto/_fiat/field_curve25519/field51.odin` + `fiat.odin`, 14 theorems under `--profile=sep-heap` with full pointer-aliasing + frame soundness mod $p = 2^{255} - 19$), **Poly1305 Field4344** (`core:crypto/_fiat/field_poly1305/{field4344.odin,field.odin}` + `fiat.odin`, 21 theorems under `--profile=sep-heap --total-folds` covering all 21 captured procs mod $p = 2^{130} - 5$), and **X25519 Scalar Multiplication** (`core:crypto/x25519/x25519.odin` + `field_curve25519/{field.odin,field51.odin}` + `fiat.odin`, 31 theorems over all 31 captured procs: `fe_carry_sqrt_ratio_m1`, Fermat/Euler `fe_carry_inv`, Monocypher-to-RFC-7748 ladder equivalence, full 255-iteration constant-time Montgomery ladder `_scalarmult` with 16-slot stack zeroization & frame soundness, and end-to-end RFC 7748 §5.2 Test Vector 1).
- **ZKP Prime Field & Poseidon2 (`examples/zkp/`, 1 target, 8 theorems):** BabyBear prime field ($P = 2013265921$) ring axioms, degree-7 S-box ($x^7 \bmod P$), and exact 4×4 circulant MDS permutation invertibility over $\mathbb{F}_P^4$.
- **Busy Beaver BB(5) Champion (`examples/bb5/`, 1 target, 6 theorems):** Pure Lean kernel macro-step proof (only `[Quot.sound, propext]`, **zero `native_decide`**) that Marxen & Buntrock's 1989 champion (`1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA`) captured from Odin halts in **47,176,870 steps** leaving **4,098 ones** — kernel-checked in **421 ms** (`leadin verify`: **445 ms**; native Odin 47.18M-step sim: **58 ms** vs. compiled Lean 4 zipper sim: **335 ms**, **5.78× faster**).
- **Quantum / Shor's Algorithm (`examples/quantum/`, 1 target, 11 theorems):** Zero-Mathlib pure-kernel proof (`856 ms` cold elaboration, `583 ms` verify) of Odin's `gcd_u64`, zero-fuel 64-step `mod_pow`, `cf_find_period`, `shor_extract_factor`, exact Gaussian-integer Hadamard/`S`/`Z`/`CNOT` unitarity, reversible oracle `U_f² = I`, exact 4-qubit QFT constructive/destructive interference, and end-to-end factoring of 15 and 21 (`3|15`, `7|21`).
- **Independent Odin Dual-Kernel Replay (`trusted/odin-kernel/`, `LDX1`):** Replays all **35/35 exported proof suites (285/285 theorems, 10,356 union decls)** natively in Odin with `--jobs=12`: BB5 47.18M-step champion (`1,591` decls, `102,448` lines) in **`58 ms`** (**1.77M lines/sec**, `82.7 MiB` peak RSS), ChaCha20 in **`33 ms`** (**1.45M lines/sec**, **31.5× speedup**), Poseidon ZKP (`2,145` decls, `157,487` lines) in **`196–214 ms`**, Shor (`2,848` decls, `213,194` lines) in **`180 ms`** (**1.18M lines/sec**), SHA-256 (`2,848` decls / `1,363` theorems), Curve25519 Field51 (`3,890` decls / `2,254` theorems), Poly1305 Field4344 (`3,818` decls / `2,244` theorems), X25519 (`4,677` decls / `2,864` theorems), and Stage0 in **`17 ms`**.

See [`docs/tinyquery-experiment.md`](docs/tinyquery-experiment.md) for the full comparison against `google/anneal` and [`docs/benchmarks.md`](docs/benchmarks.md) for formal speed benchmarks (**14–16 ms** capture, **18.89 s** median batched Seatbelt Lean-audit + LDX1 export + Odin-dual-kernel `verify-all --jobs=12` across all 35 targets / 10,356 decls, **28.4 ms** full `leadin audit` over 114 files / 35 receipts).

## Quickstart

Requires Odin (`core:odin/parser`) and Lean 4 / Lake (pinned in [`lean-toolchain`](lean-toolchain)).

```sh
# Build the trusted CLI and independent Odin dual-kernel
odin build trusted/cli -vet -out:build/leadin
odin build trusted/odin-kernel -vet -o:speed -out:build/odin-kernel && ./build/odin-kernel --self-test

# Build Lean libraries & verified examples
lake build

# Cryptographically audit all receipts, preflight all Lean files, and check TCB hygiene
./build/leadin audit

# Run the adversarial negative (must-reject) test suite
bash tests/run_negative_tests.sh
```

## License

`leadin'` is licensed under the MIT License — see [`LICENSE`](LICENSE).
