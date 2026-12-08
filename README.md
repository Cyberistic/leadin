<p align="center">
  <img src="docs/images/logo.png" alt="leadin' logo" width="100%">
</p>

# leadin'

**`leadin'`** (*Lean + Odin*) is an experimental formal verifier for the [Odin](https://odin-lang.org/) programming language backed by the [Lean 4](https://lean-lang.org/) theorem prover, directly inspired by [google/anneal](https://github.com/google/anneal).

Where `odin check` enforces Odin's type system, **`leadin'`** proves that Odin procedures are **free of undefined behavior** (division by zero, out-of-bounds slice indexing, invalid shifts, signed overflow where guarded) and **satisfy explicit functional specifications** — checked from first principles by Lean 4's small typechecking kernel.

> **Experimental Goal (TinyQuery):** Replace hand-transcribed differential Lean oracles (e.g., `tinyquery/lean/TinyQuery/Eval.lean` + randomized differential testing) with **direct, kernel-checked verification of real Odin source procedures** starting with TinyQuery's 3-valued logic evaluator (`tinyquery/runtime/eval/eval.odin`), canonicalizer (`tinyquery/uop/canonical.odin`), and `TinyBound` degree arithmetic (`tinyquery/tinybound/`).

## Design Principles (Anneal for Odin)

1. **Small, Auditable TCB (`trusted/`):**
   - `trusted/odin-capture/`: Uses Odin's own official stdlib parser (`core:odin/parser` + `core:odin/ast`) to capture Odin procedures directly into a canonical Lean 4 IR (`Leadin.IR`). **Fails closed** on any unsupported construct rather than silently approximating it.
   - `trusted/lean/`: Minimal foundational semantics for Odin's scalar types (`i8..i64`, `u8..u64`, `bool`, `enum`, fixed structs, slices in Phase 2) and UB predicates.
   - `trusted/audit/`: Enforces Anneal-style **statement-origin separation** and **axiom auditing** (`#print axioms` — zero `sorry`, zero custom axioms, zero untrusted macro/elaborator overrides).
   - **Receipt integrity:** Binds source SHA-256 hashes, Odin compiler version, Lean toolchain, specs, and Lean kernel exit status into an auditable verification receipt.

2. **Untrusted Proof & Automation Layer (`theory/`):**
   - Weakest-precondition (WP) / symbolic execution lemmas and Lean 4 automation (`omega`, `bv_decide`, `decide`, `simp`) live outside the TCB.
   - Bugs or AI-agent shortcuts in `theory/` can make verification *fail*, but can **never** smuggle a false theorem past Lean's kernel.

3. **Radical Simplicity (`AGENTS.md`):**
   - Solve the actual verification problem with the least machinery that works; prove end-to-end on real TinyQuery Odin procedures first before generalizing.

## Repository Layout

```
leadin/
├── docs/
│   ├── images/
│   │   ├── logo.png        # Generated banner logo
│   │   └── logo.svg        # Crisp vector banner logo
│   └── architecture.md     # TCB boundary, IR, and TinyQuery integration plan
├── trusted/                # Small auditable Trusted Computing Base (TCB)
│   ├── odin-capture/       # Odin AST -> Lean 4 extractor (using core:odin/parser)
│   ├── lean/               # Minimal Odin abstract machine semantics in Lean 4
│   └── audit/              # Statement-origin + axiom + receipt verifier
├── theory/                 # Untrusted Lean 4 proof automation & WP lemmas
├── examples/
│   └── tinyquery/          # Real TinyQuery Odin procedures verified end-to-end
└── tests/                  # Positive & adversarial negative (must-reject) tests
```
