import LeadinTrusted.Semantics
import TinyQueryVerified.Stage0.Captured

/-!
# Human-Reviewed Specifications for TinyQuery Stage 0 (`Tri`, `ascii_fold`)

Notice: this module imports ONLY `LeadinTrusted.Semantics` and the captured Odin
module `TinyQueryVerified.Stage0.Captured` — NEVER `LeadinTheory`.
-/

namespace TinyQueryVerified.Stage0.Spec

open LeadinTrusted
open TinyQueryVerified.Stage0.Captured

def isAsciiUpper (c : U8) : Bool := c ≥ 65 && c ≤ 90

def expectedAsciiFold (c : U8) : U8 :=
  if isAsciiUpper c then c + 32 else c

def expectedTriAnd (l r : Tri) : Tri :=
  match l, r with
  | .FALSE, _ => .FALSE
  | _, .FALSE => .FALSE
  | .UNKNOWN, _ => .UNKNOWN
  | _, .UNKNOWN => .UNKNOWN
  | .TRUE, .TRUE => .TRUE

def expectedTriOr (l r : Tri) : Tri :=
  match l, r with
  | .TRUE, _ => .TRUE
  | _, .TRUE => .TRUE
  | .UNKNOWN, _ => .UNKNOWN
  | _, .UNKNOWN => .UNKNOWN
  | .FALSE, .FALSE => .FALSE

def expectedTriNot (t : Tri) : Tri :=
  match t with
  | .TRUE => .FALSE
  | .FALSE => .TRUE
  | .UNKNOWN => .UNKNOWN

end TinyQueryVerified.Stage0.Spec
