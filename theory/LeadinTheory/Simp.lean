import LeadinTrusted.Semantics

/-!
# LeadinTheory.Simp

Untrusted proof helpers and simplification lemmas for `LeadinTrusted.Result`.
Bugs in this file cannot compromise soundness because `LeadinTrusted.Audit`
forbids theorem statements from mentioning symbols in `LeadinTheory`.
-/

namespace LeadinTheory

open LeadinTrusted

@[simp]
theorem result_ok_inj {α : Type u} {a b : α} : (Result.ok a = Result.ok b) ↔ a = b :=
  ⟨fun h => Result.ok.inj h, congrArg Result.ok⟩

@[simp]
theorem result_bind_ok {α β : Type u} (x : α) (f : α → Result β) :
    (Result.ok x >>= f) = f x := rfl

@[simp]
theorem result_pure_eq {α : Type u} (x : α) :
    (pure x : Result α) = Result.ok x := rfl

end LeadinTheory
