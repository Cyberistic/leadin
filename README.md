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

## Experimental Results (TinyQuery, Odin Stdlib Crypto, ECMAScript/Test262, ZKP, BB(5) & Quantum/Shor)

`leadin'` currently verifies **601 audited theorems** across **54 targets** (0 `sorry`, 0 custom axioms, 0 `native_decide`) checked by **both** Lean 4's kernel and our hardened independent Odin dual-kernel (`54/54` receipts, `601/601` theorems, `20,769` union decls), backed by **1,107 differential compiler/IR grounding cases** + **545 `tc39/test262` differential assertions** (`odin -o:none` vs. `odin -o:speed`) and **36 adversarial negative tests**:

- **TinyQuery (`examples/tinyquery/`, 40 targets, 393 theorems):** 3VL evaluator, `cmp`, `like_match`, `like_static_prefix`, `next_utf8_prefix`, `TinyBound` shard bitmasks & Count-Min-Max sketches, Parquet V2 LEB128/ZigZag, bit-unpacking (`read_bits_u64` + `raw_data` unaligned load) & Thrift Compact Protocol decoders, unsafe `rawptr` Snappy `move16`/`copy_literal` & self-aliasing LZ77 `copy_run`, polymorphic `topn.odin` binary heap with `#no_bounds_check` loops, **7 Stage 19 targets (113 theorems, 37 procs — all 11 Stage 19 bugs patched in TinyQuery and upgraded in Stage 20 to machine-checked fix-correctness proofs)**, plus **8 new Stage 20 targets (109 theorems, 40 procs, + new machine-checked bugs & edge cases proved in unmodified TinyQuery source)**:
  - `uop/dpccp.odin` (`dpccp_neighbors`, 11 theorems: exact bitmask neighbor semantics, UB-freedom, monotonicity/disjointness, nil trap),
  - `uop/fingerprint.odin` + `core:hash/hash.odin` (`hash_str`/`hash_u64`/`fnv64a`, 13 theorems: FNV-1a streaming composition, step injectivity, delimiter separation, golden vectors),
  - `uop/canonical.odin` + `uop/ops.odin` (`decimal_rescale`/`trim_decimal`/`less_side`, 12 theorems: idempotence + **all 3 Stage 19 bugs patched & proved fixed**, upgrading `decimal_rescale_exact` to unconditional universal signed exactness over all `(u : I128, from_, to : I64)`),
  - `runtime/temporal/temporal.odin` (6/6 = 100% of procs, 13 theorems: exact RFC3339/ISO-8601 normalization, canonical shape, idempotence),
  - `runtime/s3/sigv4.odin` + `schema/schema.odin` (`parse_amz_unix`/`trim_header_val`/`find_hdr`/`days_from_civil_checked`, 16 theorems: Hinnant Gregorian equivalence, header normalization idempotence + **invalid-calendar bug patched & proved fixed** via universal `parse_amz_unix_rejects_non_calendar` iff with `isAmzValidCalendar`, rejecting `19000229T000000Z`/`20230229T000000Z`/`20240431T000000Z`),
  - `runtime/parquet/encodings.odin` + `parquet.odin` (`decode_delta_binary_packed_raw` + 6 helpers under `--profile=sep-heap`, 18 theorems: full `i64`/`i32` encode/decode round-trip with **`safeHeaderRange` completely deleted**, heap framing, 3 `#no_bounds_check` sites + **all 4 Stage 19 overflow/wraparound/OOB bugs patched & proved fixed**),
  - `runtime/parquet/zstd.odin` + `parquet.odin` (13 procs, 30 theorems: universal `#no_bounds_check` safety on `rev_refill` & zero-fuel Kraft `↔` `huff_build` + **all 3 Stage 19 `fse_build` `log ∈ {1, 3}` / empty / oversized-norm bugs patched & proved fixed** enforcing RFC 8878 `[5, 9]` accuracy log and odd coprime step),
  - **Stage 20 `uop/{cse,join_elim,prune}.odin` (3 receipts, 48 theorems, 17 procs; backed by the `cur_loop_post` C-`for`+`continue` TCB soundness fix):**
    - `Stage20Cse` (`uop/cse.odin`, 13 theorems: `is_pure_func`, `is_core_agg`, `is_ident_name` exactness, case-insensitivity, disjointness),
    - `Stage20JoinElim` (`uop/join_elim.odin` + `uop/types.odin` + `core:strings`, 21 theorems: `split_alias`, `scan_parts`, `has_alias_prefix`, `has_alias_ref`, `count_cols`, `name_prefix`, `table_name`, `table_alias`, `strings_has_prefix` + **machine-checked bugs/counterexamples** in `join_elim.odin`: `scan_parts` vs `table_alias` divergence on `"f() AS t(a)"`, lowercase `"orders as o"` unsplit, `has_alias_prefix(".id", "") = true`, and `has_alias_ref` case-sensitivity undercount `"C.id"` / string-literal false positive `"'c.id'"` / trailing-dot `"c."`),
    - `Stage20Prune` (`uop/prune.odin` + `uop/shape.odin` + `core:strings`, 14 theorems: `name_matches`, `order_key`, `last_segment`, `is_star`, `#no_bounds_check`-safe `strings_has_suffix` + **machine-checked edge cases**: `name_matches` cross-table collision `"t1.id" ~ "t2.id"`, `order_key` non-idempotence `"x ASC DESC"` & lowercase/`NULLS LAST` unstripped),
  - **Stage 20 `runtime/s3/xml.odin` & `runtime/parquet/footer_bounds.odin` (2 receipts, 26 theorems, 8 procs):**
    - `Stage20S3Xml` (`runtime/s3/xml.odin`, 18 theorems: `xml_escape`, `xml_unescape`, universal `xml_unescape (xml_escape s) = s` round-trip, `xml_next_tag` termination/shrink, `strip_etag_quotes`, `parse_s3_error`, `xml_is_truncated` + **machine-checked bugs** in `xml.odin`: `xml_unescape` accepting non-XML `+`/`_` & UTF-16 surrogates, `strip_etag_quotes` non-idempotence on 3 classes, and 5 `xml_next_tag` parser flaws incl. attribute `>`, nested same-name tags, and XML comment spoofing),
    - `Stage20FooterBounds` (`runtime/parquet/footer_bounds.odin` + `parquet.odin`, 8 theorems: `single_parquet_scan_path` exactness/glob-rejection & `find_leaf_index` first-match spec + **edge cases** on asymmetric whitespace, uppercase `READ_PARQUET`, and `AS t` aliases),
  - **Stage 20 `schema/admit.odin`, `runtime/parquet/columns.odin` + `eval`, & `runtime/parquet/thrift.odin` (3 receipts, 35 theorems, 15 procs; backed by fail-closed `.OPAQUE` unread `map`/`[dynamic]` struct fields):**
    - `Stage20Admit` (`schema/admit.odin` + `schema/schema.odin`, 9 theorems: `key_kind_name`, `table_rewrite_bytes` + **real signed `i64` mul overflow bug at `admit.odin:78`** bypassing `max_rewrite_bytes` budget & SQLite dedup: `rows=2^57 => -2^63`, `rows=2^58 => 0`, `10^12 * 10^7 < 0`),
    - `Stage20Columns` (`runtime/parquet/columns.odin` + `eval/{eval,rel_group}.odin`, 11 theorems: `widen_vector_kind` lattice laws, `eval_last_segment` idempotence, `ref_reads` exactness),
    - `Stage20ThriftCore` (`runtime/parquet/thrift.odin` + `parquet.odin`, 15 theorems over all 10 `CReader` core procs + **2 real bugs in `thrift.odin:37-50`**: `read_bytes` signed `r.pos + n` overflow triggering `.ub "slice low > high"` via a 9-byte `read_binary` attacker payload, and `read_varint` 10th-byte silent high-bit truncation mapping `#[0x80]*9 ++ #[0x02] => (0, .None)`).
- **Odin Stdlib Crypto (`examples/crypto/`, 10 targets, 158 theorems):** Direct zero-edit verification of Odin's official `core:crypto/` — **ChaCha20** `quarter_round` ($2^{128}$ bijectivity + RFC 8439 §2.1.1 vector), **NIST FIPS-204 post-quantum ML-DSA (Dilithium)** `montgomery_reduce`/`reduce32`/`caddq` (congruence mod $Q = 8380417$ and sharp bounds), **`_subtle`** constant-time equality (`byte_eq`/`u32_eq`/`u64_eq`), **SHA-256** (`core:crypto/sha2/sha2.odin`, 10 theorems: bit-exact FIPS 180-4 `Ch`/`Maj`/`Σ₀`/`Σ₁`/`σ₀`/`σ₁`, `sha2_transf` short-input no-op, and NIST empty / `"abc"` / two-block compression vectors), **Curve25519 Field51** (`core:crypto/_fiat/field_curve25519/field51.odin` + `fiat.odin`, 14 theorems under `--profile=sep-heap` with full pointer-aliasing + frame soundness mod $p = 2^{255} - 19$), **Poly1305 Field4344** (`core:crypto/_fiat/field_poly1305/{field4344.odin,field.odin}` + `fiat.odin`, 21 theorems under `--profile=sep-heap` covering all 21 captured procs mod $p = 2^{130} - 5$), **X25519 Scalar Multiplication** (`core:crypto/x25519/x25519.odin` + `field_curve25519/{field.odin,field51.odin}` + `fiat.odin`, 31 theorems over all 31 captured procs including full 255-iteration constant-time Montgomery ladder `_scalarmult` with 16-slot stack zeroization & RFC 7748 §5.2 Test Vector 1), **Ed25519 Twisted Edwards Group** (`core:crypto/_edwards25519/edwards25519.odin` + `field_curve25519` + `fiat.odin`, 34 theorems over all 17 standalone `_edwards25519` procs / 46 transitive procs: extended-coordinate group laws mod $2^{255}-19$, small-order & RFC 8032 basepoint encode/decode round-trip, and `ed25519_ge_bytes_noncanonical_bug_spec` formally proving a real bug in unmodified official Odin stdlib `edwards25519.odin:183` where `ge_bytes` on an unreduced $-0$ point emits non-canonical `0100...0080` rejected by `ge_set_bytes`), **Poly1305 MAC** (`core:crypto/poly1305/poly1305.odin` + `field_poly1305` + `fiat.odin`, 12 theorems: `init`/`_blocks`/`update`/streaming-chunk-invariance/`final`/`sum`/`verify`/`reset` + RFC 8439 §2.5.2 sum/verify/forged-tag rejection), and **ChaCha20-Poly1305 & XChaCha20-Poly1305 AEAD** (`core:crypto/chacha20poly1305/chacha20poly1305.odin` + `chacha20` + `_chacha20/ref` + `poly1305` + `field_poly1305` + `fiat.odin`, 23 theorems: `_validate_common_slice_sizes`, `init`/`init_xchacha`/`reset`, `_chacha20.{init,seek,check_counter_limit,reset}`, `ref.{quarter_round,hchacha20,stream_blocks}`, `_update_mac_pad16`, end-to-end AEAD & XChaCha20-Poly1305 seal/open/roundtrip/forged-tag rejection + RFC 8439 §2.3.2/§2.4.2/§2.8.2 and `draft-irtf-cfrg-xchacha` §2.2.1 vectors).
- **ECMAScript ECMA-262 Core (`examples/es/`, 1 target, 25 theorems):** Bit-exact IEEE-754 binary64 & UTF-16 specification proofs over 23 Odin procedures (`es_core.odin`: §6.1.6.1.13 `Number::equal`, §7.2.10 `SameValue`, §7.2.11 `SameValueZero` equivalence relations & hierarchy, §7.1.6–§7.1.12 `ToUint32`/`ToInt32`/`ToUint16`/`ToInt16`/`ToUint8`/`ToInt8`/`ToUint8Clamp` ties-to-even, §6.1.6.1.2 & §6.1.6.1.17–22 bitwise/shift ops, and §11.1.4 UTF-16 surrogate pair bijection & `CodePointAt`), differentially grounded against **545/545** official `tc39/test262` (`e4a5a93b463b`) assertions under `odin -o:none` and `odin -o:speed` ([`tests/differential/run_es_test262.sh`](tests/differential/run_es_test262.sh)).
- **ZKP Prime Field & Poseidon2 (`examples/zkp/`, 1 target, 8 theorems):** BabyBear prime field ($P = 2013265921$) ring axioms, degree-7 S-box ($x^7 \bmod P$), and exact 4×4 circulant MDS permutation invertibility over $\mathbb{F}_P^4$.
- **Busy Beaver BB(5) Champion (`examples/bb5/`, 1 target, 6 theorems):** Pure Lean kernel macro-step proof (only `[Quot.sound, propext]`, **zero `native_decide`**) that Marxen & Buntrock's 1989 champion (`1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA`) captured from Odin halts in **47,176,870 steps** leaving **4,098 ones** — kernel-checked in **421 ms** (`leadin verify`: **445 ms**; native Odin 47.18M-step sim: **58 ms** vs. compiled Lean 4 zipper sim: **335 ms**, **5.78× faster**).
- **Quantum / Shor's Algorithm (`examples/quantum/`, 1 target, 11 theorems):** Zero-Mathlib pure-kernel proof (`856 ms` cold elaboration, `583 ms` verify) of Odin's `gcd_u64`, zero-fuel 64-step `mod_pow`, `cf_find_period`, `shor_extract_factor`, exact Gaussian-integer Hadamard/`S`/`Z`/`CNOT` unitarity, reversible oracle `U_f² = I`, exact 4-qubit QFT constructive/destructive interference, and end-to-end factoring of 15 and 21 (`3|15`, `7|21`).
- **Independent Odin Dual-Kernel Replay (`trusted/odin-kernel/`, `LDX1`):** Replays all **54/54 exported proof suites (601/601 theorems, 20,769 union decls)** natively in Odin with `--jobs=12` (accelerated in Stage 18 by 32-bit hash-tagged `HT_U32_Slot` tables, per-decl `unfold_cache`, `whnf_cache` fast paths, and unified arg-stack `whnf_core` — **5.14× faster** on the 35-target baseline): BB5 47.18M-step champion (`1,591` decls) in **`58 ms`**, ChaCha20 in **`33 ms`**, Poseidon ZKP (`2,145` decls) in **`196–214 ms`**, Shor (`2,848` decls) in **`180 ms`**, SHA-256 (`2,848` decls / `1,363` theorems), ESVerified (`3,484` decls / `1,915` theorems), Curve25519 Field51 (`3,694` decls / `2,141` theorems), Poly1305 Field4344 (`3,822` decls / `2,231` theorems), X25519 (`4,402` decls / `2,677` theorems), Poly1305 MAC (`4,769` decls / `2,985` theorems), Ed25519 (`6,013` decls / `3,681` theorems), ChaCha20-Poly1305 AEAD (`6,374` decls / `4,290` theorems), upgraded Stage 19 TinyQuery targets (`2,389–4,931` decls each: `Stage19Delta` `4,833` decls / `3,043` theorems, `Stage19Zstd` `4,931` decls / `3,083` theorems), Stage 20 TinyQuery targets (`1,810–3,804` decls each: `Stage20S3Xml` `3,804` decls / `2,117` theorems, `Stage20ThriftCore` `3,723` decls / `2,063` theorems, `Stage20FooterBounds` `3,010` decls / `1,652` theorems), and Stage0 in **`17 ms`**.

See [`docs/tinyquery-experiment.md`](docs/tinyquery-experiment.md) for the full comparison against `google/anneal` and [`docs/benchmarks.md`](docs/benchmarks.md) for formal speed benchmarks (**14–16 ms** capture, **22.33 s** median batched Seatbelt Lean-audit + LDX1 export + Odin-dual-kernel `verify-all --jobs=12` across all 54 targets / 601 theorems / 20,769 union decls, **42.5 ms** wall / **36 ms** internal `leadin audit` over 172 files / 54 receipts).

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
