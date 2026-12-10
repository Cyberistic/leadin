import LeadinTrusted.Semantics
import LeadinTrusted.SepHeap
import TinyQueryVerified.Stage7.InlineSpecCaptured

namespace TinyQueryVerified.Stage7.InlineSpecSpec

open LeadinTrusted
open TinyQueryVerified.Stage7.InlineSpecCaptured

/-- Human-reviewed restatement of the inline `@leadin:ensures` spec carried
by `clamp_nonneg` in `examples/tinyquery/inline_spec_demo.odin`: the captured
procedure succeeds with a nonnegative `i64` result. -/
def clampNonnegEnsures (x : I64) : Prop :=
  ∃ r, clamp_nonneg x = .ok r ∧ 0 ≤ r.toInt

/-- Human-reviewed restatement of the inline `@leadin:ensures` spec carried
by `sat_inc_u8`: the captured procedure succeeds with a `u8` result no
smaller (as a natural number) than its input. -/
def satIncU8Ensures (x : U8) : Prop :=
  ∃ r, sat_inc_u8 x = .ok r ∧ x.toNat ≤ r.toNat

/-- Human-reviewed restatement of the inline `@leadin:ensures` spec carried
by `xor_mask`: masking twice with the same key returns the original word. -/
def xorMaskEnsures (x k : U64) : Prop :=
  (do let z ← xor_mask x k; xor_mask z k) = .ok x

end TinyQueryVerified.Stage7.InlineSpecSpec
