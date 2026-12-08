import LeadinTrusted.Semantics
import TinyQueryVerified.Stage1.EvalCmpCaptured

namespace TinyQueryVerified.Stage1.EvalCmpSpec

open LeadinTrusted
open TinyQueryVerified.Stage1.EvalCmpCaptured

def triOfBool (b : Bool) : Tri := if b then .TRUE else .FALSE

def intCell (x : I64) : Cell := { kind := .INT, i := x }
def boolCell (b : OdinBool) : Cell := { kind := .BOOL, b := b }
def nullCell : Cell := { kind := .NULL }

def expectedIntCmp (a b : I64) (k : uop_Expr_Kind) : Tri :=
  match k with
  | .EQ => triOfBool (a == b)
  | .NE => triOfBool (a != b)
  | .LT => triOfBool (a < b)
  | .GT => triOfBool (a > b)
  | .LE => triOfBool (a <= b)
  | .GE => triOfBool (a >= b)
  | _   => .FALSE

end TinyQueryVerified.Stage1.EvalCmpSpec
