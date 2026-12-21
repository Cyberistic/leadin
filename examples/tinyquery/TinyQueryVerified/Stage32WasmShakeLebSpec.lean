import LeadinTrusted.Semantics
import TinyQueryVerified.Stage32WasmShakeLebCaptured

open LeadinTrusted
open TinyQueryVerified.Stage32WasmShakeLebCaptured

namespace TinyQueryVerified.Stage32WasmShakeLebSpec

/-- Valid cursor invariant on a `wasm.Reader`. -/
def validReader (r : Reader) : Prop :=
  (r.data.size : Int) ≤ i64MaxInt ∧
  0 ≤ r.pos.toInt ∧
  r.pos.toInt ≤ (r.data.size : Int)

/-- Valid signed 33-bit WebAssembly blocktype / heaptype range: `[-2^32, 2^32 - 1]`. -/
def isValidS33 (v : I64) : Prop :=
  -(2 ^ 32 : Int) ≤ v.toInt ∧ v.toInt < (2 ^ 32 : Int)

/-- Canonical unsigned 32-bit LEB128 byte sequence (1..5 bytes). -/
def encodeUleb32Aux : Nat → U32 → List U8
  | 0, _ => []
  | k + 1, v =>
    let b : U8 := u32ToU8 (v &&& (127 : U32))
    let v' : U32 := v >>> (7 : U32)
    if v' == (0 : U32) then [b]
    else (b ||| (128 : U8)) :: encodeUleb32Aux k v'

def encodeUleb32 (v : U32) : OdinSlice U8 :=
  (encodeUleb32Aux 5 v).toArray

/-- Canonical unsigned 64-bit LEB128 byte sequence (1..10 bytes). -/
def encodeUleb64Aux : Nat → U64 → List U8
  | 0, _ => []
  | k + 1, v =>
    let b : U8 := u64ToU8 (v &&& (127 : U64))
    let v' : U64 := v >>> (7 : U64)
    if v' == (0 : U64) then [b]
    else (b ||| (128 : U8)) :: encodeUleb64Aux k v'

def encodeUleb64 (v : U64) : OdinSlice U8 :=
  (encodeUleb64Aux 10 v).toArray

/-- Canonical signed 64-bit LEB128 byte sequence (1..10 bytes). -/
def encodeSleb64Aux : Nat → I64 → List U8
  | 0, _ => []
  | k + 1, v =>
    let b : U8 := i64ToU8 (v &&& (127 : I64))
    let v' : I64 := v >>> (7 : I64)
    let done : Bool :=
      (v' == (0 : I64) && (b &&& (64 : U8)) == (0 : U8)) ||
      (v' == (-((1 : I64))) && (b &&& (64 : U8)) != (0 : U8))
    if done then [b]
    else (b ||| (128 : U8)) :: encodeSleb64Aux k v'

def encodeSleb64 (v : I64) : OdinSlice U8 :=
  (encodeSleb64Aux 10 v).toArray

/-- Canonical signed 32-bit LEB128 byte sequence (1..5 bytes). -/
def encodeSleb32 (v : I32) : OdinSlice U8 :=
  encodeSleb64 (i32ToI64 v)

/-- Canonical signed 33-bit LEB128 byte sequence (1..5 bytes for valid `s33`). -/
def encodeSleb33 (v : I64) : OdinSlice U8 :=
  encodeSleb64 v

/-- Canonical WebAssembly name encoding: `uleb32(len) ++ bytes`. -/
def encodeName (s : OdinString) : OdinSlice U8 :=
  encodeUleb32 (UInt32.ofNat s.size) ++ s

/-- Canonical WebAssembly section framing: `#[id] ++ uleb32(len) ++ payload`. -/
def encodeSection (id : U8) (payload : OdinSlice U8) : OdinSlice U8 :=
  #[id] ++ encodeUleb32 (UInt32.ofNat payload.size) ++ payload

/-- Every canonical LEB128 encoding is non-empty, has continuation bit 1 on all
    non-final bytes, and continuation bit 0 on the final byte. -/
def hasLebFraming (bs : OdinSlice U8) : Prop :=
  bs.size ≥ 1 ∧
  (∀ (i : Nat) (h : i < bs.size),
    if i + 1 < bs.size then (bs[i] &&& (128 : U8)) ≠ (0 : U8)
    else (bs[i] &&& (128 : U8)) = (0 : U8))

/-- Exact canonical byte length of `encodeUleb32 v` (1..5). -/
def uleb32LenSpec (v : U32) : Nat :=
  if v.toNat < 2 ^ 7 then 1
  else if v.toNat < 2 ^ 14 then 2
  else if v.toNat < 2 ^ 21 then 3
  else if v.toNat < 2 ^ 28 then 4
  else 5

/-- Parse back a WebAssembly section framed by `write_section` using `read_byte` +
    `read_uleb32` + `read_bytes`. -/
def parseSection (r0 : Option Reader) :
    Result (U8 × Error × U32 × Error × OdinSlice U8 × Error × Option Reader) := do
  let res1 ← read_byte r0
  let res2 ← read_uleb32 res1.2
  let res3 ← read_bytes res2.2 (u32ToI64 res2.1.1)
  pure (res1.1.1, res1.1.2, res2.1.1, res2.1.2, res3.1.1, res3.1.2, res3.2)

end TinyQueryVerified.Stage32WasmShakeLebSpec
