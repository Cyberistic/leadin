import LeadinTrusted.Semantics
import TinyQueryVerified.Stage32WasmShakeCoreCaptured

open LeadinTrusted
open TinyQueryVerified.Stage32WasmShakeCoreCaptured

namespace TinyQueryVerified.Stage32WasmShakeCoreSpec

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

def encodeSleb32 (v : I32) : OdinSlice U8 :=
  (encodeSleb64Aux 10 (i32ToI64 v)).toArray

def encodeSleb33 (v : I64) : OdinSlice U8 :=
  (encodeSleb64Aux 10 v).toArray

/-- Exact canonical byte length of `encodeUleb32 v` (1..5). -/
def uleb32LenSpec (v : U32) : Nat :=
  if v.toNat < 2 ^ 7 then 1
  else if v.toNat < 2 ^ 14 then 2
  else if v.toNat < 2 ^ 21 then 3
  else if v.toNat < 2 ^ 28 then 4
  else 5

/-- WebAssembly spec canonical section order rank (`DataCount=12` precedes `Code=10`,
    `Tag=13` sits between `Memory=5` and `Global=6`). -/
def sectionOrderRankSpec (id : U8) : I64 :=
  match id.toNat with
  | 1  => 1
  | 2  => 2
  | 3  => 3
  | 4  => 4
  | 5  => 5
  | 13 => 6
  | 6  => 7
  | 7  => 8
  | 8  => 9
  | 9  => 10
  | 12 => 11
  | 10 => 12
  | 11 => 13
  | _  => -1

/-- Human-readable section name spec matching `module.odin:section_name`. -/
def sectionNameSpec (id : U8) : OdinString :=
  match id.toNat with
  | 0  => "Custom".toUTF8.data
  | 1  => "Type".toUTF8.data
  | 2  => "Import".toUTF8.data
  | 3  => "Function".toUTF8.data
  | 4  => "Table".toUTF8.data
  | 5  => "Memory".toUTF8.data
  | 6  => "Global".toUTF8.data
  | 7  => "Export".toUTF8.data
  | 8  => "Start".toUTF8.data
  | 9  => "Element".toUTF8.data
  | 10 => "Code".toUTF8.data
  | 11 => "Data".toUTF8.data
  | 12 => "DataCount".toUTF8.data
  | 13 => "Tag".toUTF8.data
  | _  => "Unknown".toUTF8.data

/-- Pure FNV-1a 64-bit step & fold specification (`icf.odin:fnv1a_64`). -/
def fnv1a64Step (h : U64) (b : U8) : U64 :=
  (h ^^^ u8ToU64 b) * (1099511628211 : U64)

def fnv1a64Spec (seed : U64) (data : OdinSlice U8) : U64 :=
  data.toList.foldl fnv1a64Step seed

/-- Canonical multi-memory `Memarg` encoding (`bytecode.odin:write_memarg`). -/
def canonMemarg (ma : Memarg) : Memarg :=
  let base_align := ma.align &&& (~~~(64 : U32))
  if ma.mem_idx != (0 : U32) then { ma with align := base_align ||| (64 : U32) }
  else { ma with align := base_align }

def encodeMemarg (ma : Memarg) : OdinSlice U8 :=
  let base_align := ma.align &&& (~~~(64 : U32))
  if ma.mem_idx != (0 : U32) then
    encodeUleb32 (base_align ||| (64 : U32)) ++ encodeUleb32 ma.mem_idx ++ encodeUleb64 ma.offset
  else
    encodeUleb32 base_align ++ encodeUleb64 ma.offset

/-- Pure count of removed frames strictly below branch target `depth` (`opt.odin:adjust_depth`). -/
def countRemovedBelowAux (fr : OdinSlice Bool) (k : Nat) : Nat → Nat
  | 0 => 0
  | rem + 1 =>
    let hit : Nat :=
      if k < fr.size then
        if h : fr.size - 1 - k < fr.size then
          if fr[fr.size - 1 - k]'h then 1 else 0
        else 0
      else 0
    hit + countRemovedBelowAux fr (k + 1) rem

def countRemovedBelow (fr : OdinSlice Bool) (depth : Nat) : Nat :=
  countRemovedBelowAux fr 0 depth

/-- Pure spec for `is_data_addr_hot` (`compact.odin:256`). -/
def isDataAddrHotSpec (addr data_min block_size : U32) (hot_blocks : OdinSlice Bool) : Bool :=
  if block_size == (0 : U32) || hot_blocks.size == 0 then true
  else if addr < data_min then true
  else
    let blk := (addr - data_min).toNat / block_size.toNat
    if h : blk < hot_blocks.size then hot_blocks[blk]'h
    else true

end TinyQueryVerified.Stage32WasmShakeCoreSpec
