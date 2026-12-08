# `leadin'` Implementation Plan (Anneal for Odin in Lean 4)

## Goal
Build **`leadin'`** (`~/Documents/leadin`), a formal verifier for Odin backed by Lean 4 inspired by [google/anneal](https://github.com/google/anneal), and experimentally verify **real TinyQuery Odin procedures** directly from source (`/Users/cyberistic/Documents/tinyquery`) instead of maintaining a hand-transcribed differential Lean oracle.

Follow `AGENTS.md` strictly: radical simplicity, small auditable TCB, prove each layer works on real code before generalizing.

## Local Toolchain
- Odin: `/opt/homebrew/bin/odin` (`dev-2026-12`)
- Lean 4 / Lake: `lean` / `lake` (same Lean 4.36 toolchain as `/Users/cyberistic/Documents/tinyquery/lean/lean-toolchain`)

## Stage 0 — Minimal Vertical Slice (Real TinyQuery 3VL + `ascii_fold`)
1. **`trusted/odin-capture/`** (Odin CLI built with stdlib `core:odin/parser`, `core:odin/ast`, `core:odin/tokenizer`):
   - Command: `leadin capture <file.odin> --procs=tri_and,tri_or,tri_not,ascii_fold --out=<dir>`
   - Parses real `.odin` source files, hashes inputs (SHA-256), and translates the supported subset (`enum`, scalar `bool`/`u8`/`i64`/`u64`, `if`/`else`, `switch`/`#partial switch`, `return`, binary/unary ops, ternary `cond ? a : b`) into a deterministic Lean 4 module (`Captured.lean`).
   - **Fail-closed:** any unsupported AST node, pointer op, FFI call, or unrecognized type MUST error and refuse capture (never silently drop or approximate).
2. **`trusted/lean/`** (Lean 4 Lake project with `lakefile.toml` + `lean-toolchain`):
   - Minimal foundational Odin semantics (`Leadin/Trusted/Semantics.lean`): fixed-width integers (`U8`, `I64`, `U64`), UB-aware `Result α := ok α | ub String`, division/shift UB guards.
   - `Leadin/Trusted/Audit.lean`: meta-level Lean checker verifying:
     - `#print axioms` of every registered verification theorem contains ONLY `{propext, Classical.choice, Quot.sound}` (zero `sorryAx`, zero custom axioms).
     - Statement-origin separation: every constant occurring in the theorem *type* originates from `Init`/`Lean`/`Std`, `Leadin.Trusted`, the captured module, or the human-reviewed spec module (never from `Leadin.Theory` or untrusted proof modules).
3. **`trusted/cli/`** (`leadin verify`):
   - Captures target Odin source -> runs `lake build` -> runs `Leadin.Trusted.Audit` -> emits an auditable JSON verification receipt (`source_sha256`, `tcb_sha256`, `odin_version`, `lean_version`, `verified_theorems`, `axioms`, `status`).
4. **`examples/tinyquery/`** (First real experiment):
   - Capture `Tri`, `tri_and`, `tri_or`, `tri_not`, and `ascii_fold` **directly** from `/Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/eval.odin`.
   - Prove Kleene 3VL laws (`tri_and_comm`, `tri_and_assoc`, `tri_or_comm`, `tri_demorgan_and`, `tri_demorgan_or`, `tri_not_not`) and `ascii_fold_idempotent` directly on the real captured Odin code with zero `sorry` and zero custom axioms!

## Stage 1 — Structs, `cmp`, `TinyBound` Scalar Math, and Adversarial Red-Team Tests
1. Extend `trusted/odin-capture` to support `struct` types, field access, local `:=` bindings, integer overflow/div-by-zero UB obligations, and multi-procedure call graphs within a package.
2. Verify real TinyQuery procedures:
   - `cmp` (integer/bool/null 3VL comparison) from `/Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/eval.odin`.
   - Saturated/safe arithmetic & degree-bound helpers from `/Users/cyberistic/Documents/tinyquery/tinyquery/tinybound/`.
3. **Adversarial negative tests (`tests/negative/`):** verify that `leadin verify` REJECTS:
   - a proof using `sorry`,
   - a proof introducing a custom `axiom`,
   - a tampered theorem statement using symbols from `theory/`,
   - an Odin procedure with division-by-zero UB,
   - an Odin procedure with an unsupported construct (fail-closed check).

## Stage 2 — Read-Only Slices & Bounded Loops (`like_match`, Strided Columns)
1. Add read-only slice types (`[]u8`, `[]i64`), `.len`, and mandatory bounds-check UB obligations (`0 <= i < s.len`), including proving `#no_bounds_check` loops in-bounds.
2. Attempt verifying `like_match` (`tinyquery/runtime/eval/eval.odin`) and strided column reindexing (`tinyquery/runtime/eval/`) directly from Odin source, and write a concise experimental report comparing `leadin'` direct verification against TinyQuery's existing `lean/TinyQuery/` + `tools/oracle` differential oracle.
