import Lean

namespace LeadinTrusted.Export

open Lean

/-!
Linear-time (RC=1 in-place) proof-term exporter for `trusted/odin-kernel`.
Supports both ASCII (`.export`) and binary `LDX1` (`.ldx`) formats.
Each dynamic buffer/map lives in its own `IO.Ref` and is mutated only via
`IO.Ref.modify` so Lean maintains uniqueness (`RC=1`) with O(1) appends.
-/

private structure ExportCtx where
  binMode : Bool
  names : IO.Ref (Std.HashMap Name Nat)
  levels : IO.Ref (Std.HashMap Level Nat)
  exprs : IO.Ref (Std.HashMap Expr Nat)
  visited : IO.Ref (Std.HashSet Name)
  lines : IO.Ref (Array String)
  nameBytes : IO.Ref ByteArray
  levelBytes : IO.Ref ByteArray
  exprBytes : IO.Ref ByteArray
  declBytes : IO.Ref ByteArray
  numDecls : IO.Ref Nat
  nextName : IO.Ref Nat
  nextLevel : IO.Ref Nat
  nextExpr : IO.Ref Nat
  quotDone : IO.Ref Bool
  err : IO.Ref (Option String)

private abbrev ExportM := ReaderT ExportCtx IO

private def cleanPart (s : String) : String :=
  s.foldl (fun acc c =>
    acc.push (if c == ' ' || c == ';' || c == '\t' || c == '\n' || c == '\r' then '_' else c)) ""

private def setErr (msg : String) : ExportM Unit := do
  let ctx ← read
  ctx.err.modify fun cur => if cur.isNone then some msg else cur

@[inline] private def pushU8 (b : ByteArray) (v : Nat) : ByteArray :=
  b.push (UInt8.ofNat (v &&& 0xFF))

@[inline] private def pushU16 (b : ByteArray) (v : Nat) : ByteArray :=
  (b.push (UInt8.ofNat (v &&& 0xFF))).push (UInt8.ofNat ((v >>> 8) &&& 0xFF))

@[inline] private def pushU32 (b : ByteArray) (v : Nat) : ByteArray :=
  let b1 := b.push (UInt8.ofNat (v &&& 0xFF))
  let b2 := b1.push (UInt8.ofNat ((v >>> 8) &&& 0xFF))
  let b3 := b2.push (UInt8.ofNat ((v >>> 16) &&& 0xFF))
  b3.push (UInt8.ofNat ((v >>> 24) &&& 0xFF))

@[inline] private def pushU64 (b : ByteArray) (v : Nat) : ByteArray :=
  pushU32 (pushU32 b (v &&& 0xFFFFFFFF)) ((v >>> 32) &&& 0xFFFFFFFF)

private def pushU32List (b : ByteArray) (xs : List Nat) : ByteArray :=
  xs.foldl pushU32 b

private def pushU64List (b : ByteArray) (xs : List Nat) : ByteArray :=
  xs.foldl pushU64 b

private def pushLine (line : String) : ExportM Unit := do
  let ctx ← read
  ctx.lines.modify fun arr => arr.push line

private def ensureQuotLine : ExportM Unit := do
  let ctx ← read
  let done ← ctx.quotDone.get
  if !done then
    ctx.quotDone.set true
    if ctx.binMode then
      ctx.numDecls.modify (· + 1)
      ctx.declBytes.modify fun b => pushU8 b 0
    else
      ctx.lines.modify fun arr => arr.push "#QUOT"

private def nameLookup? (n : Name) : ExportM (Option Nat) := do
  let ctx ← read
  let m ← ctx.names.get
  pure (m.get? n)

private partial def internName (n : Name) : ExportM Nat := do
  match n with
  | .anonymous => pure 0
  | .str parent part =>
    if let some id ← nameLookup? n then
      return id
    let pid ← internName parent
    if part.isEmpty then
      return pid
    if let some id ← nameLookup? n then
      return id
    let ctx ← read
    let id ← ctx.nextName.modifyGet fun k => (k, k + 1)
    ctx.names.modify fun m => m.insert n id
    let cp := cleanPart part
    if ctx.binMode then
      let utf := cp.toUTF8
      ctx.nameBytes.modify fun b => (pushU16 (pushU32 (pushU8 b 0) pid) utf.size) ++ utf
    else
      ctx.lines.modify fun arr => arr.push s!"{id} #NS {pid} {cp}"
    return id
  | .num parent i =>
    if let some id ← nameLookup? n then
      return id
    let pid ← internName parent
    let ctx ← read
    let id ← ctx.nextName.modifyGet fun k => (k, k + 1)
    ctx.names.modify fun m => m.insert n id
    if ctx.binMode then
      ctx.nameBytes.modify fun b => pushU64 (pushU32 (pushU8 b 1) pid) i
    else
      ctx.lines.modify fun arr => arr.push s!"{id} #NI {pid} {i}"
    return id

private def levelLookup? (lv : Level) : ExportM (Option Nat) := do
  let ctx ← read
  let m ← ctx.levels.get
  pure (m.get? lv)

private partial def internLevel (lv : Level) : ExportM Nat := do
  match lv with
  | .zero => pure 0
  | .mvar _ =>
    setErr "level metavariable in exported term"
    pure 0
  | .param n =>
    if let some id ← levelLookup? lv then return id
    let nid ← internName n
    let ctx ← read
    let id ← ctx.nextLevel.modifyGet fun k => (k, k + 1)
    ctx.levels.modify fun m => m.insert lv id
    if ctx.binMode then
      ctx.levelBytes.modify fun b => pushU32 (pushU8 b 3) nid
    else
      ctx.lines.modify fun arr => arr.push s!"{id} #UP {nid}"
    pure id
  | .succ a =>
    if let some id ← levelLookup? lv then return id
    let aid ← internLevel a
    let ctx ← read
    let id ← ctx.nextLevel.modifyGet fun k => (k, k + 1)
    ctx.levels.modify fun m => m.insert lv id
    if ctx.binMode then
      ctx.levelBytes.modify fun b => pushU32 (pushU8 b 0) aid
    else
      ctx.lines.modify fun arr => arr.push s!"{id} #US {aid}"
    pure id
  | .max a b =>
    if let some id ← levelLookup? lv then return id
    let aid ← internLevel a
    let bid ← internLevel b
    let ctx ← read
    let id ← ctx.nextLevel.modifyGet fun k => (k, k + 1)
    ctx.levels.modify fun m => m.insert lv id
    if ctx.binMode then
      ctx.levelBytes.modify fun buf => pushU32 (pushU32 (pushU8 buf 1) aid) bid
    else
      ctx.lines.modify fun arr => arr.push s!"{id} #UM {aid} {bid}"
    pure id
  | .imax a b =>
    if let some id ← levelLookup? lv then return id
    let aid ← internLevel a
    let bid ← internLevel b
    let ctx ← read
    let id ← ctx.nextLevel.modifyGet fun k => (k, k + 1)
    ctx.levels.modify fun m => m.insert lv id
    if ctx.binMode then
      ctx.levelBytes.modify fun buf => pushU32 (pushU32 (pushU8 buf 2) aid) bid
    else
      ctx.lines.modify fun arr => arr.push s!"{id} #UIM {aid} {bid}"
    pure id

private def binderInfoNum : BinderInfo → Nat
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

private def hexByte (b : Nat) : String :=
  match Nat.toDigits 16 b with
  | [d] => s!"0{d}"
  | d1 :: d2 :: _ => s!"{d2}{d1}"
  | [] => "00"

private def utf8Bytes (cp : Nat) : List Nat :=
  if cp < 0x80 then
    [cp]
  else if cp < 0x800 then
    [0xC0 + cp / 0x40, 0x80 + cp % 0x40]
  else if cp < 0x10000 then
    [0xE0 + cp / 0x1000, 0x80 + (cp / 0x40) % 0x40, 0x80 + cp % 0x40]
  else
    [0xF0 + cp / 0x40000, 0x80 + (cp / 0x1000) % 0x40,
     0x80 + (cp / 0x40) % 0x40, 0x80 + cp % 0x40]

private def strToHex (s : String) : String :=
  let bytes := s.toList.flatMap fun c => utf8Bytes c.val.toNat
  String.intercalate "" (bytes.map hexByte)

private def exprLookup? (e : Expr) : ExportM (Option Nat) := do
  let ctx ← read
  let m ← ctx.exprs.get
  pure (m.get? e)

@[inline] private def addExpr (e : Expr) (line : Nat → String) (bin : ByteArray → ByteArray) :
    ExportM Nat := do
  let ctx ← read
  let id ← ctx.nextExpr.modifyGet fun k => (k, k + 1)
  ctx.exprs.modify fun m => m.insert e id
  if ctx.binMode then
    ctx.exprBytes.modify bin
  else
    ctx.lines.modify fun arr => arr.push (line id)
  return id

private def natLimbsAux (n : Nat) : List Nat :=
  if h : n = 0 then []
  else (n % 18446744073709551616) :: natLimbsAux (n / 18446744073709551616)
decreasing_by
  simp_wf
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private partial def internExpr (e0 : Expr) : ExportM Nat := do
  if let .mdata _ e := e0 then
    return ← internExpr e
  if let some id ← exprLookup? e0 then
    return id
  match e0 with
  | .mdata _ e => internExpr e
  | .bvar i =>
    addExpr e0 (fun id => s!"{id} #EV {i}") (fun b => pushU32 (pushU8 b 0) i)
  | .fvar _ =>
    setErr "free variable in exported term"
    pure 0
  | .mvar _ =>
    setErr "metavariable in exported term"
    pure 0
  | .sort lv => do
    let lid ← internLevel lv
    addExpr e0 (fun id => s!"{id} #ES {lid}") (fun b => pushU32 (pushU8 b 1) lid)
  | .const nm lvls => do
    let nid ← internName nm
    let lids ← lvls.mapM internLevel
    addExpr e0
      (fun id =>
        s!"{id} #EC {nid}{match lids with | [] => "" | _ => " " ++ String.intercalate " " (lids.map toString)}")
      (fun b => pushU32List (pushU16 (pushU32 (pushU8 b 2) nid) lids.length) lids)
  | .app f a => do
    let fid ← internExpr f
    let aid ← internExpr a
    addExpr e0 (fun id => s!"{id} #EA {fid} {aid}")
      (fun b => pushU32 (pushU32 (pushU8 b 3) fid) aid)
  | .lam nm t b info => do
    let nid ← internName nm
    let tid ← internExpr t
    let bid ← internExpr b
    let inf := binderInfoNum info
    addExpr e0 (fun id => s!"{id} #EL {inf} {nid} {tid} {bid}")
      (fun buf => pushU32 (pushU32 (pushU32 (pushU8 (pushU8 buf 4) inf) nid) tid) bid)
  | .forallE nm t b info => do
    let nid ← internName nm
    let tid ← internExpr t
    let bid ← internExpr b
    let inf := binderInfoNum info
    addExpr e0 (fun id => s!"{id} #EP {inf} {nid} {tid} {bid}")
      (fun buf => pushU32 (pushU32 (pushU32 (pushU8 (pushU8 buf 5) inf) nid) tid) bid)
  | .letE nm t v b _nd => do
    let nid ← internName nm
    let tid ← internExpr t
    let vid ← internExpr v
    let bid ← internExpr b
    addExpr e0 (fun id => s!"{id} #EZ {nid} {tid} {vid} {bid}")
      (fun buf => pushU32 (pushU32 (pushU32 (pushU32 (pushU8 buf 6) nid) tid) vid) bid)
  | .proj structName i a => do
    let nid ← internName structName
    let aid ← internExpr a
    addExpr e0 (fun id => s!"{id} #EJ {nid} {i} {aid}")
      (fun buf => pushU32 (pushU32 (pushU32 (pushU8 buf 7) nid) i) aid)
  | .lit (.natVal n) =>
    if n < 18446744073709551616 then
      addExpr e0 (fun id => s!"{id} #ELN {n}") (fun buf => pushU64 (pushU8 buf 8) n)
    else
      let limbs := natLimbsAux n
      addExpr e0 (fun id => s!"{id} #ELN {n}")
        (fun buf => pushU64List (pushU16 (pushU8 buf 10) limbs.length) limbs)
  | .lit (.strVal s) =>
    let ctx ← read
    if ctx.binMode then
      let utf := s.toUTF8
      addExpr e0 (fun _ => "") (fun buf => (pushU32 (pushU8 buf 9) utf.size) ++ utf)
    else
      let hexs := strToHex s
      if hexs.isEmpty then
        addExpr e0 (fun id => s!"{id} #ELS") (fun buf => buf)
      else
        addExpr e0 (fun id => s!"{id} #ELS {hexs}") (fun buf => buf)

private def collectConsts (e : Expr) (acc : List Name) : List Name :=
  e.getUsedConstants.foldl (fun xs n => n :: xs) acc

private def constDeps (ci : ConstantInfo) : List Name :=
  let valDeps : List Name :=
    match ci with
    | .defnInfo v => collectConsts v.value []
    | .thmInfo v => collectConsts v.value []
    | .opaqueInfo v => collectConsts v.value []
    | _ => []
  let base := collectConsts ci.type valDeps
  match ci with
  | .inductInfo v => v.ctors ++ v.all ++ base
  | .ctorInfo v => v.induct :: base
  | .recInfo v => v.getMajorInduct :: v.all ++
      (v.rules.flatMap fun r => r.ctor :: collectConsts r.rhs []) ++ base
  | .defnInfo v => v.all ++ base
  | .thmInfo v => v.all ++ base
  | .opaqueInfo v => v.all ++ base
  | _ => base

private def isKernelBuiltin (n : Name) : Bool :=
  n == `Nat || n == `Nat.zero || n == `Nat.succ || n == `Nat.rec ||
  n == `Nat.add || n == `Nat.mul || n == `Nat.sub || n == `Nat.beq ||
  n == `Nat.ble || n == `Nat.mod ||
  n == `Nat.pow || n == `Nat.shiftLeft || n == `Nat.shiftRight ||
  n == `Bool || n == `Bool.true || n == `Bool.false ||
  n == `Eq || n == `Eq.refl || n == `Eq.rec ||
  n == `False || n == `False.rec || n == `False.elim ||
  n == `And || n == `And.intro || n == `And.rec ||
  n == `Quot || n == `Quot.mk || n == `Quot.lift || n == `Quot.ind

private def isQuotBuiltin (n : Name) : Bool :=
  n == `Quot || n == `Quot.mk || n == `Quot.lift || n == `Quot.ind

private def stripLamN : Nat → Expr → Expr
  | 0, e => e
  | n + 1, .lam _ _ b _ => stripLamN n b
  | _, e => e

private partial def shiftRecBVars (e : Expr) (nfields extra depth : Nat) : Expr :=
  match e with
  | .bvar i => if i < depth + nfields then e else .bvar (i + extra)
  | .app f a =>
    .app (shiftRecBVars f nfields extra depth) (shiftRecBVars a nfields extra depth)
  | .lam nm t b info =>
    .lam nm (shiftRecBVars t nfields extra depth)
      (shiftRecBVars b nfields extra (depth + 1)) info
  | .forallE nm t b info =>
    .forallE nm (shiftRecBVars t nfields extra depth)
      (shiftRecBVars b nfields extra (depth + 1)) info
  | .letE nm t v b nd =>
    .letE nm (shiftRecBVars t nfields extra depth) (shiftRecBVars v nfields extra depth)
      (shiftRecBVars b nfields extra (depth + 1)) nd
  | .mdata md x => .mdata md (shiftRecBVars x nfields extra depth)
  | .proj s i a => .proj s i (shiftRecBVars a nfields extra depth)
  | _ => e

private def recRhsConv (numParams numMotives numMinors numIndices nfields : Nat)
    (rhs : Expr) : Expr :=
  let expected := numParams + numMotives + numMinors + nfields
  let body := stripLamN expected rhs
  shiftRecBVars body nfields (1 + numIndices) 0

private def upsSuffix (ups : List Name) : ExportM String := do
  let ids ← ups.mapM internName
  match ids with
  | [] => pure ""
  | _ => pure (" " ++ String.intercalate " " (ids.map toString))

private def pushDeclBin (fn : ByteArray → ByteArray) : ExportM Unit := do
  let ctx ← read
  ctx.numDecls.modify (· + 1)
  ctx.declBytes.modify fn

private partial def emitConst (ci : ConstantInfo) : ExportM Unit := do
  let ctx ← read
  match ci with
  | .axiomInfo v => do
    let nid ← internName v.name
    let tid ← internExpr v.type
    if ctx.binMode then
      let upIds ← v.levelParams.mapM internName
      pushDeclBin fun db => pushU32List (pushU16 (pushU32 (pushU32 (pushU8 db 1) nid) tid) upIds.length) upIds
    else
      let ups ← upsSuffix v.levelParams
      pushLine s!"#AX {nid} {tid}{ups}"
  | .defnInfo v => do
    let nid ← internName v.name
    let tid ← internExpr v.type
    let vid ← internExpr v.value
    let hintNum := match v.hints with
      | .opaque => 0
      | .abbrev => 1
      | .regular h => h.toNat
    if ctx.binMode then
      let upIds ← v.levelParams.mapM internName
      pushDeclBin fun db => pushU32List (pushU16 (pushU32 (pushU32 (pushU32 (pushU32 (pushU8 db 2) nid) tid) vid) hintNum) upIds.length) upIds
    else
      let ups ← upsSuffix v.levelParams
      pushLine s!"#DEF {nid} {tid} {vid} {hintNum}{ups}"
  | .thmInfo v => do
    let nid ← internName v.name
    let tid ← internExpr v.type
    let vid ← internExpr v.value
    if ctx.binMode then
      let upIds ← v.levelParams.mapM internName
      pushDeclBin fun db => pushU32List (pushU16 (pushU32 (pushU32 (pushU32 (pushU8 db 3) nid) tid) vid) upIds.length) upIds
    else
      let ups ← upsSuffix v.levelParams
      pushLine s!"#THM {nid} {tid} {vid}{ups}"
  | .opaqueInfo v => do
    let nid ← internName v.name
    let tid ← internExpr v.type
    let vid ← internExpr v.value
    if ctx.binMode then
      let upIds ← v.levelParams.mapM internName
      pushDeclBin fun db => pushU32List (pushU16 (pushU32 (pushU32 (pushU32 (pushU32 (pushU8 db 2) nid) tid) vid) 0) upIds.length) upIds
    else
      let ups ← upsSuffix v.levelParams
      pushLine s!"#DEF {nid} {tid} {vid} 0{ups}"
  | .quotInfo _v =>
    ensureQuotLine
  | .inductInfo v => do
    let nid ← internName v.name
    let tid ← internExpr v.type
    let ctorIds ← v.ctors.mapM internName
    if ctx.binMode then
      let upIds ← v.levelParams.mapM internName
      pushDeclBin fun db =>
        let db0 := pushU16 (pushU32 (pushU32 (pushU32 (pushU32 (pushU8 db 4) nid) tid) v.numParams) v.numIndices) ctorIds.length
        pushU32List (pushU16 (pushU32List db0 ctorIds) upIds.length) upIds
    else
      let ups ← upsSuffix v.levelParams
      let ctorStr := match ctorIds with
        | [] => ""
        | _ => " " ++ String.intercalate " " (ctorIds.map toString)
      pushLine s!"#IND {nid} {tid} {v.numParams} {v.numIndices} {v.ctors.length}{ctorStr} ;{ups}"
  | .ctorInfo v => do
    let nid ← internName v.name
    let indId ← internName v.induct
    let tid ← internExpr v.type
    if ctx.binMode then
      let upIds ← v.levelParams.mapM internName
      pushDeclBin fun db => pushU32List (pushU16 (pushU32 (pushU32 (pushU32 (pushU32 (pushU32 (pushU32 (pushU8 db 5) nid) indId) v.cidx) v.numParams) v.numFields) tid) upIds.length) upIds
    else
      let ups ← upsSuffix v.levelParams
      pushLine s!"#CTOR {nid} {indId} {v.cidx} {v.numParams} {v.numFields} {tid}{ups}"
  | .recInfo v => do
    let nid ← internName v.name
    let indId ← internName v.getMajorInduct
    let tid ← internExpr v.type
    let kflag := if v.k then 1 else 0
    if ctx.binMode then
      let ruleTriples ← v.rules.mapM fun r => do
        let cid ← internName r.ctor
        let rid ← internExpr (recRhsConv v.numParams v.numMotives v.numMinors
          v.numIndices r.nfields r.rhs)
        pure (cid, r.nfields, rid)
      let upIds ← v.levelParams.mapM internName
      pushDeclBin fun db =>
        let db0 := pushU16 (pushU32 (pushU8 (pushU32 (pushU32 (pushU32 (pushU32 (pushU32 (pushU32 (pushU8 db 6) nid) indId) v.numParams) v.numIndices) v.numMotives) v.numMinors) kflag) tid) ruleTriples.length
        let db1 := ruleTriples.foldl (fun acc (cid, nf, rid) => pushU32 (pushU32 (pushU32 acc cid) nf) rid) db0
        pushU32List (pushU16 db1 upIds.length) upIds
    else
      let ruleParts ← v.rules.mapM fun r => do
        let cid ← internName r.ctor
        let rid ← internExpr (recRhsConv v.numParams v.numMotives v.numMinors
          v.numIndices r.nfields r.rhs)
        pure s!"{cid}:{r.nfields}:{rid}"
      let ups ← upsSuffix v.levelParams
      pushLine s!"#REC {nid} {indId} {v.numParams} {v.numIndices} {v.numMotives} {v.numMinors} {kflag} {tid} ; {String.intercalate " " ruleParts} ;{ups}"

private partial def visitConst (env : Environment) (n : Name) : ExportM Unit := do
  let ctx ← read
  if (← ctx.visited.get).contains n then
    return
  if isKernelBuiltin n then
    if isQuotBuiltin n then
      ensureQuotLine
    return
  ctx.visited.modify fun vs => vs.insert n
  match env.find? n with
  | none => setErr s!"unknown constant {n}"
  | some ci => do
    for d in constDeps ci do
      visitConst env d
    emitConst ci
    if ci.name == `String && env.contains `String.ofList then
      visitConst env `String.ofList

def exportEnvironment (env : Environment) (theorems : Array Name)
    (outFile : String) (binMode : Bool) : IO (Except String String) := do
  for t in theorems do
    if env.find? t |>.isNone then
      return .error s!"theorem not found: {t}"
  let ctx : ExportCtx := {
    binMode := binMode
    names := ← IO.mkRef {}
    levels := ← IO.mkRef {}
    exprs := ← IO.mkRef {}
    visited := ← IO.mkRef {}
    lines := ← IO.mkRef #[]
    nameBytes := ← IO.mkRef (ByteArray.emptyWithCapacity 65536)
    levelBytes := ← IO.mkRef (ByteArray.emptyWithCapacity 4096)
    exprBytes := ← IO.mkRef (ByteArray.emptyWithCapacity 4194304)
    declBytes := ← IO.mkRef (ByteArray.emptyWithCapacity 262144)
    numDecls := ← IO.mkRef 0
    nextName := ← IO.mkRef 1
    nextLevel := ← IO.mkRef 1
    nextExpr := ← IO.mkRef 1
    quotDone := ← IO.mkRef false
    err := ← IO.mkRef none
  }
  let action : ExportM Unit := do
    for t in theorems do
      visitConst env t
  action.run ctx
  match ← ctx.err.get with
  | some e => return .error s!"EXPORT FAILED: {e}"
  | none =>
    let nNames := (← ctx.nextName.get) - 1
    let nLvls := (← ctx.nextLevel.get) - 1
    let nExprs := (← ctx.nextExpr.get) - 1
    let nDecls ← ctx.numDecls.get
    if binMode then
      let hdr := pushU32 (pushU32 (pushU32 (pushU32 ("LDX1".toUTF8) nNames) nLvls) nExprs) nDecls
      let nb ← ctx.nameBytes.get
      let lb ← ctx.levelBytes.get
      let eb ← ctx.exprBytes.get
      let db ← ctx.declBytes.get
      let totalSize := hdr.size + nb.size + lb.size + eb.size + db.size
      IO.FS.withFile outFile .write fun h => do
        h.write hdr
        h.write nb
        h.write lb
        h.write eb
        h.write db
      return .ok s!"exported LDX1 ({nNames} names, {nLvls} levels, {nExprs} exprs, {nDecls} decls, {totalSize} bytes) to {outFile}"
    else
      let ls ← ctx.lines.get
      let body := String.intercalate "\n" ls.toList
      let content := if body.isEmpty then body else body ++ "\n"
      IO.FS.writeFile outFile content
      return .ok s!"exported {ls.size} lines to {outFile}"

end LeadinTrusted.Export
