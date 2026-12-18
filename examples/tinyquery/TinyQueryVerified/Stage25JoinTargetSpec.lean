import LeadinTrusted.Semantics
import TinyQueryVerified.Stage25JoinTargetCaptured

open LeadinTrusted
open TinyQueryVerified.Stage25JoinTargetCaptured

namespace TinyQueryVerified.Stage25JoinTargetSpec

/-- Reference specification of `core:strings.has_suffix`. -/
def hasSuffixSpec (s suffix : OdinString) : Bool :=
  if s.size ≥ suffix.size then
    s.extract (s.size - suffix.size) s.size == suffix
  else false

/-- Last index of byte `46` (`'.'`) in `s`. -/
def lastDotIndexAux (s : OdinString) : Nat → Option Nat
  | 0 => none
  | k + 1 =>
    if h : k < s.size then
      if s[k]'h == (46 : U8) then some k
      else lastDotIndexAux s k
    else lastDotIndexAux s k

def lastDotIndex (s : OdinString) : Option Nat :=
  lastDotIndexAux s s.size

/-- Reference specification of `rel_group.odin:last_segment`. -/
def lastSegmentSpec (name : OdinString) : OdinString :=
  match lastDotIndex name with
  | some idx => name.extract (idx + 1) name.size
  | none => name

/-- First exact match index `names[i] == name`, if any. -/
def findExactAux (names : OdinSlice OdinString) (name : OdinString) (i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : i < names.size then
      if names[i]'h == name then some i
      else findExactAux names name (i + 1) rem
    else none

/-- Whether `n` ends with `'.' ++ name`. -/
def isDotSuffix (n name : OdinString) : Bool :=
  if h : n.size > name.size then
    hasSuffixSpec n name && (n[n.size - name.size - 1]'(by omega) == (46 : U8))
  else false

/-- Unique index `i` where `names[i]` ends with `'.' ++ name` (`-1` on 0 or ≥2 matches). -/
def findSuffixAux (names : OdinSlice OdinString) (name : OdinString) (i : Nat) (found : Int64) : Nat → Int64
  | 0 => found
  | rem + 1 =>
    if h : i < names.size then
      if isDotSuffix (names[i]'h) name then
        if found >= (0 : I64) then (-1 : I64)
        else findSuffixAux names name (i + 1) (Int64.ofInt i) rem
      else findSuffixAux names name (i + 1) found rem
    else found

/-- Whether `s` contains byte `46` (`'.'`). -/
def hasDotAux (s : OdinString) (i : Nat) : Nat → Bool
  | 0 => false
  | rem + 1 =>
    if h : i < s.size then
      if s[i]'h == (46 : U8) then true
      else hasDotAux s (i + 1) rem
    else false

def hasDot (s : OdinString) : Bool :=
  hasDotAux s 0 s.size

/-- Reference specification of `eval.odin:find`. -/
def findSpec (names : OdinSlice OdinString) (name : OdinString) : I64 :=
  match findExactAux names name 0 names.size with
  | some i => Int64.ofInt i
  | none =>
    if hasDot name then (-1 : I64)
    else findSuffixAux names name 0 (-1 : I64) names.size

/-- First index `off + i` in `pair[off:]` where `lastSegmentSpec pair[off + i] == ref`. -/
def findLastSegAux (pair : OdinSlice OdinString) (ref : OdinString) (off i : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    if h : off + i < pair.size then
      if lastSegmentSpec (pair[off + i]'h) == ref then some (off + i)
      else findLastSegAux pair ref off (i + 1) rem
    else none

/-- Reference specification of `rel_join.odin:col_target` (universally safe for all `nouter` and `ref`). -/
def colTargetSpec (pair : OdinSlice OdinString) (nouter : I64) (ref : OdinString) : I64 :=
  if nouter.toInt < 0 ∨ nouter.toInt > (pair.size : Int) ∨ ref.size = 0 then (-1 : I64)
  else
    let i := findSpec pair ref
    if i >= (0 : I64) then i
    else if hasDot ref then (-1 : I64)
    else
      let off := nouter.toInt.toNat
      match findLastSegAux pair ref off 0 (pair.size - off) with
      | some j => Int64.ofInt j
      | none => (-1 : I64)

/-- Reference specification of `rel_join.odin:bloom_bits`. -/
def bloomBitsSpec (fh : U64) : U64 :=
  ((1 : U64) <<< (fh >>> (58 : U64))) |||
  ((1 : U64) <<< ((fh >>> (52 : U64)) &&& (63 : U64))) |||
  ((1 : U64) <<< ((fh >>> (46 : U64)) &&& (63 : U64)))

/-- Multiplicative constant `0xbf58476d1ce4e5b9` in `rel_group.odin:int_hash` and its mod-2^64 inverse. -/
def intHashConst : U64 := (13787848793156543929 : U64)
def intHashConstInv : U64 := (10871156337175269513 : U64)

/-- Exact inverse of `x ↦ x ^^^ (x >>> k)` for `2*k < 64 ≤ 3*k` (covers `k = 30` and `k = 31`). -/
def unXorShift64 (k y : U64) : U64 :=
  let y1 := y ^^^ (y >>> k)
  y1 ^^^ (y1 >>> (k + k))

/-- Reference specification of `rel_group.odin:int_hash`. -/
def intHashSpec (v : I64) : U64 :=
  let x0 := i64ToU64 v
  let x1 := x0 ^^^ (x0 >>> (30 : U64))
  let x2 := x1 * intHashConst
  x2 ^^^ (x2 >>> (31 : U64))

/-- Exact 64-bit inverse of `intHashSpec`. -/
def intHashInv (h : U64) : I64 :=
  let x2 := unXorShift64 (31 : U64) h
  let x1 := x2 * intHashConstInv
  let x0 := unXorShift64 (30 : U64) x1
  u64ToI64 x0

/-- Reference specification of `rel_join.odin:pair_hash`. -/
def pairHashSpec (a b : I64) : U64 :=
  intHashSpec (a ^^^ u64ToI64 (intHashSpec b))

/-- Reference specification of `rel_join.odin:sorted_bucket` (clamps `v ≤ smin` to `0`). -/
def sortedBucketSpec (v smin : I64) (sspan : U64) : I64 :=
  if v ≤ smin then (0 : I64)
  else Int64.ofInt (((((i64ToU64 v - i64ToU64 smin).toNat * 4096) / (sspan.toNat + 1) : Nat) : Int))

-- Concrete string witnesses for `col_target` bug proofs
def wAX : OdinString := #[97, 46, 120] -- "a.x"
def wBX : OdinString := #[98, 46, 120] -- "b.x"
def wBY : OdinString := #[98, 46, 121] -- "b.y"
def wY : OdinString := #[121] -- "y"
def wId : OdinString := #[105, 100] -- "id"
def wIdUpper : OdinString := #[73, 68] -- "ID"
def wAId : OdinString := #[97, 46, 105, 100] -- "a.id"
def wAIdUpper : OdinString := #[65, 46, 73, 68] -- "A.ID"
def wSId : OdinString := #[115, 46, 105, 100] -- "s.id"
def wS1Id : OdinString := #[115, 49, 46, 105, 100] -- "s1.id"
def wS2Id : OdinString := #[115, 50, 46, 105, 100] -- "s2.id"
def wTDot : OdinString := #[116, 46] -- "t."
def wADot : OdinString := #[97, 46] -- "a."
def wBDot : OdinString := #[98, 46] -- "b."
def wDbTId : OdinString := #[100, 98, 46, 116, 46, 105, 100] -- "db.t.id"
def wTId : OdinString := #[116, 46, 105, 100] -- "t.id"

def wI64Min : I64 := Int64.ofInt i64MinInt
def wI64Max : I64 := Int64.ofInt i64MaxInt
def wU64Max : U64 := UInt64.ofNat (2 ^ 64 - 1)

end TinyQueryVerified.Stage25JoinTargetSpec
