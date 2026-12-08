# `leadin'` Architecture & Roadmap

## 1. Threat Model & Trust Boundary (Adapted from `google/anneal`)

`leadin'` separates **finding a proof** from **checking a proof**:

- **Inside the TCB (`trusted/`):**
  1. `trusted/odin-capture` (Odin binary built with `core:odin/parser` + `core:odin/ast`): parses target `.odin` files, resolves the verified subset of declarations (enums, structs, pure procedures, switches, conditionals, bounded loops, slice indexing), and emits deterministic Lean 4 definitions + SHA-256 source hashes. Any unsupported construct (raw pointers, FFI, `#no_bounds_check` without proof obligation, dynamic maps, aliasing mutations) causes an explicit **fail-closed refusal**.
  2. `trusted/lean` (Lean 4 core semantics): defines the exact value domains (`i64`, `u64`, `bool`, enums, structs, slices), UB conditions (`div != 0`, `shift < width`, `0 <= idx < len`), and the big-step/functional denotation of captured Odin procedures.
  3. `trusted/audit`: checks that:
     - Every verified theorem statement only mentions symbols from `Lean`/`Init`/`Std`, `trusted/lean/`, the captured Odin module, and human-reviewed spec modules (never from `theory/` or untrusted proof files).
     - `#print axioms <thm>` reports ONLY standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero custom axioms.
     - Emits a signed/hashed verification receipt listing the exact human review surface (specs + TCB file hashes).

- **Outside the TCB (`theory/`):**
  - Proof tactics, weakest-precondition simplifiers, bitvector/arithmetic discharge helpers, and AI-written proof scripts.

## 2. Staged Milestones (Real TinyQuery Verification First)

### Stage 0 — Minimal Vertical Slice (`tri_and`, `tri_or`, `tri_not`, `ascii_fold`)
- Capture real Odin functions directly from `/Users/cyberistic/Documents/tinyquery/tinyquery/runtime/eval/eval.odin` (`Tri` enum + `tri_and`, `tri_or`, `tri_not`, `ascii_fold`).
- Emit Lean 4 via `leadin capture`, verify via `leadin verify` (Lake + `leadin-audit` axiom & origin check + JSON receipt).
- Prove Kleene 3-valued algebra laws (commutativity, associativity, De Morgan, absorption, idempotence, involution) directly on the captured Odin code — **zero hand-transcribed Lean model**.

### Stage 1 — Scalar & Struct Expressions (`cmp`, `Cell`, `Expr_Kind` subset, `TinyBound` scalar math)
- Add `struct` literals/field access, `i64`/`u64`/`bool`/`enum`, `#partial switch`, early `return`, local `:=` bindings, arithmetic with explicit UB guards (division-by-zero, shift range, overflow).
- Verify real TinyQuery `cmp` (integer/bool/null 3VL comparison) and `tinyquery/tinybound/` scalar ceiling arithmetic (`mul_sat`, `add_sat`, Hölder/degree clamping helpers) directly from Odin source.
- Add adversarial negative tests (`tests/negative/`): `sorry`, custom `axiom`, tampered theorem statement, division-by-zero bug, OOB index — all MUST be rejected by `leadin verify`.

### Stage 2 — Read-Only Slices & Bounded Loops (`like_match`, `eval_reindex` / strided columns)
- Add `[]u8` / `[]i64` slice length & bounds-check UB obligations (`0 <= i < s.len`), `#no_bounds_check` requires proving bounds in-bounds!
- Verify `tinyquery/runtime/eval/eval.odin`'s `like_match` / `ascii_fold` and strided-column indexing directly against TinyQuery's Lean specifications, testing whether `leadin'` can replace the hand-written Lean oracle in `tinyquery/lean/TinyQuery/`.
