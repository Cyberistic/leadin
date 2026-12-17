import LeadinTrusted.Semantics
import TinyQueryVerified.Stage24RewriteCaptured

open LeadinTrusted
open TinyQueryVerified.Stage24RewriteCaptured

namespace TinyQueryVerified.Stage24RewriteSpec

/-- Reference specification of `rewrite.odin:controls`. -/
def controlsSpec (c : Plan_Control) (relations : I64) : Bool :=
  c.honors || (c.window > (0 : I64) && relations > c.window)

/-- First index of `'.'` (`46 : U8`) in `s`, if any. -/
def firstDotIndexAux (s : OdinString) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h == (46 : U8) then some i
      else firstDotIndexAux s (i + 1) rem
    else none

def firstDotIndex (s : OdinString) : Option Nat :=
  firstDotIndexAux s 0 s.size

/-- Reference specification of `rewrite.odin:col_prefix`. -/
def colPrefixSpec (e : Option Expr) : OdinString :=
  match e with
  | none => #[]
  | some ex =>
    if ex.kind != Expr_Kind.COLUMN then #[]
    else
      match firstDotIndex ex.name with
      | none => #[]
      | some idx => ex.name.extract 0 idx

/-- Predicate: string contains no `'.'` byte. -/
def isDotFree (s : OdinString) : Prop :=
  ∀ i (hi : i < s.size), s[i]'hi ≠ (46 : U8)

/-- Construct a `COLUMN` expression with name `nm`. -/
def mkColExpr (nm : OdinString) : Expr :=
  { kind := Expr_Kind.COLUMN, name := nm }

/-- First index of `ref` in `refs`, if any. -/
def firstMatchIndexAux (refs : OdinSlice OdinString) (ref : OdinString) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : i < refs.size then
      if refs[i]'h == ref then some i
      else firstMatchIndexAux refs ref (i + 1) rem
    else none

def firstMatchIndex (refs : OdinSlice OdinString) (ref : OdinString) : Option Nat :=
  firstMatchIndexAux refs ref 0 refs.size

/-- Reference specification of `rewrite.odin:ref_index`. -/
def refIndexSpec (refs : OdinSlice OdinString) (ref : OdinString) : I64 :=
  match firstMatchIndex refs ref with
  | some idx => Int64.ofNat idx
  | none => (-1 : I64)

def sDot : OdinString := #[46]
def sT : OdinString := #[116]
def sTDot : OdinString := #[116, 46]
def sPublic : OdinString := #[112, 117, 98, 108, 105, 99]
def sPublicUsersId : OdinString := #[112, 117, 98, 108, 105, 99, 46, 117, 115, 101, 114, 115, 46, 105, 100]
def sUsers : OdinString := #[117, 115, 101, 114, 115]
def sOrders : OdinString := #[111, 114, 100, 101, 114, 115]
def sUsersUpper : OdinString := #[85, 83, 69, 82, 83]
def sUsersUpperId : OdinString := #[85, 83, 69, 82, 83, 46, 105, 100]
def sSpace : OdinString := #[32]
def sSpaceDotId : OdinString := #[32, 46, 105, 100]
def sSpaceT : OdinString := #[32, 116]
def sSpaceTDotId : OdinString := #[32, 116, 46, 105, 100]
def sUsersOrders : OdinSlice OdinString := #[sUsers, sOrders]
def sDupT : OdinSlice OdinString := #[sT, sT]
def sEmptyRefSlice : OdinSlice OdinString := #[#[]]

end TinyQueryVerified.Stage24RewriteSpec
