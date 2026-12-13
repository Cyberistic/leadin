import Lean

open Lean

/-!
Flat export of real `Lean.Environment` proof terms for the independent
dual kernel in `trusted/odin-kernel`. Supports both the line-oriented
ASCII format (`.export`) and the zero-copy binary format (`LDX1`, `.ldx`):

- ASCII: `0 #NS/#NI`, `0 #US/#UM/#UIM/#UP`, `0 #EV/../#ELS`, then `#AX/#DEF/#THM/#QUOT/#IND/#CTOR/#REC`.
- Binary `LDX1`: 20-byte header (`"LDX1"`, u32 counts for names/levels/exprs/decls)
  followed by packed little-endian tables in topological order.

Recursor rule right-hand sides: Lean stores `RecursorRule.rhs` as a lambda
telescope over `[params..., motives..., minors..., fields...]`. The dual
kernel instead expects the stripped body under binders
`[params..., motives..., minors..., indices..., major, fields...]`, so
bound variables at or beyond the fields are shifted up by `1 + numIndices`
(major premise) before interning. See `recRhsConv`.

Constants that the dual kernel registers itself as trusted builtins
(`Nat`, `Bool`, `Eq`, `And`, `False`, `Decidable`, `Quot` families and the
accelerated `Nat` arithmetic operations) are not emitted; the kernel's
builtin declarations stand in for them.
-/

private structure ExportState where
  binMode : Bool := false
  names : Std.HashMap Name Nat := {}
  levels : Std.HashMap Level Nat := {}
  exprs : Std.HashMap Expr Nat := {}
  visited : Std.HashSet Name := {}
  lines : Array String := #[]
  nameBytes : ByteArray := ByteArray.empty
  levelBytes : ByteArray := ByteArray.empty
  exprBytes : ByteArray := ByteArray.empty
  declBytes : ByteArray := ByteArray.empty
  numDecls : Nat := 0
  nextName : Nat := 1
  nextLevel : Nat := 1
  nextExpr : Nat := 1
  quotDone : Bool := false
  err : Option String := none

private def cleanPart (s : String) : String :=
  s.foldl (fun acc c =>
    acc.push (if c == ' ' || c == ';' || c == '\t' || c == '\n' || c == '\r' then '_' else c)) ""

private def setErr (msg : String) : StateM ExportState Unit := do
  let s ← get
  if s.err.isNone then
    modify fun st => { st with err := some msg }

private def pushU8 (b : ByteArray) (v : Nat) : ByteArray :=
  b.push (UInt8.ofNat (v &&& 0xFF))

private def pushU16 (b : ByteArray) (v : Nat) : ByteArray :=
  (b.push (UInt8.ofNat (v &&& 0xFF))).push (UInt8.ofNat ((v >>> 8) &&& 0xFF))

private def pushU32 (b : ByteArray) (v : Nat) : ByteArray :=
  let b1 := b.push (UInt8.ofNat (v &&& 0xFF))
  let b2 := b1.push (UInt8.ofNat ((v >>> 8) &&& 0xFF))
  let b3 := b2.push (UInt8.ofNat ((v >>> 16) &&& 0xFF))
  b3.push (UInt8.ofNat ((v >>> 24) &&& 0xFF))

private def pushU64 (b : ByteArray) (v : Nat) : ByteArray :=
  let lo := pushU32 b (v &&& 0xFFFFFFFF)
  pushU32 lo ((v >>> 32) &&& 0xFFFFFFFF)

private def pushU32List (b : ByteArray) (xs : List Nat) : ByteArray :=
  xs.foldl pushU32 b

private def pushLine (line : String) : StateM ExportState Unit := do
  modify fun st => { st with lines := st.lines.push line }

private def ensureQuotLine : StateM ExportState Unit := do
  let s ← get
  if !s.quotDone then
    if s.binMode then
      modify fun st => { st with
        quotDone := true
        numDecls := st.numDecls + 1
        declBytes := pushU8 st.declBytes 0 }
    else
      modify fun st => { st with quotDone := true, lines := st.lines.push "#QUOT" }

private partial def internName (n : Name) : StateM ExportState Nat := do
  match n with
  | .anonymous => pure 0
  | .str parent part =>
    let s ← get
    match s.names.get? n with
    | some id => pure id
    | none =>
      let pid ← internName parent
      if part.isEmpty then
        pure pid
      else
        let s ← get
        match s.names.get? n with
        | some id => pure id
        | none =>
          let id := s.nextName
          let cp := cleanPart part
          if s.binMode then
            let utf := cp.toUTF8
            let nb := pushU16 (pushU32 (pushU8 s.nameBytes 0) pid) utf.size ++ utf
            modify fun st => { st with
              names := st.names.insert n id
              nextName := id + 1
              nameBytes := nb }
          else
            modify fun st => { st with
              names := st.names.insert n id
              nextName := id + 1
              lines := st.lines.push s!"{id} #NS {pid} {cp}" }
          pure id
  | .num parent i =>
    let s ← get
    match s.names.get? n with
    | some id => pure id
    | none =>
      let pid ← internName parent
      let s ← get
      let id := s.nextName
      if s.binMode then
        let nb := pushU64 (pushU32 (pushU8 s.nameBytes 1) pid) i
        modify fun st => { st with
          names := st.names.insert n id
          nextName := id + 1
          nameBytes := nb }
      else
        modify fun st => { st with
          names := st.names.insert n id
          nextName := id + 1
          lines := st.lines.push s!"{id} #NI {pid} {i}" }
      pure id

private partial def internLevel (lv : Level) : StateM ExportState Nat := do
  match lv with
  | .zero => pure 0
  | .mvar _ =>
    setErr "level metavariable in exported term"
    pure 0
  | .param n =>
    let s ← get
    match s.levels.get? lv with
    | some id => pure id
    | none =>
      let nid ← internName n
      let s ← get
      let id := s.nextLevel
      if s.binMode then
        let lb := pushU32 (pushU8 s.levelBytes 3) nid
        modify fun st => { st with
          levels := st.levels.insert lv id
          nextLevel := id + 1
          levelBytes := lb }
      else
        modify fun st => { st with
          levels := st.levels.insert lv id
          nextLevel := id + 1
          lines := st.lines.push s!"{id} #UP {nid}" }
      pure id
  | .succ a =>
    let s ← get
    match s.levels.get? lv with
    | some id => pure id
    | none =>
      let aid ← internLevel a
      let s ← get
      let id := s.nextLevel
      if s.binMode then
        let lb := pushU32 (pushU8 s.levelBytes 0) aid
        modify fun st => { st with
          levels := st.levels.insert lv id
          nextLevel := id + 1
          levelBytes := lb }
      else
        modify fun st => { st with
          levels := st.levels.insert lv id
          nextLevel := id + 1
          lines := st.lines.push s!"{id} #US {aid}" }
      pure id
  | .max a b =>
    let s ← get
    match s.levels.get? lv with
    | some id => pure id
    | none =>
      let aid ← internLevel a
      let bid ← internLevel b
      let s ← get
      let id := s.nextLevel
      if s.binMode then
        let lb := pushU32 (pushU32 (pushU8 s.levelBytes 1) aid) bid
        modify fun st => { st with
          levels := st.levels.insert lv id
          nextLevel := id + 1
          levelBytes := lb }
      else
        modify fun st => { st with
          levels := st.levels.insert lv id
          nextLevel := id + 1
          lines := st.lines.push s!"{id} #UM {aid} {bid}" }
      pure id
  | .imax a b =>
    let s ← get
    match s.levels.get? lv with
    | some id => pure id
    | none =>
      let aid ← internLevel a
      let bid ← internLevel b
      let s ← get
      let id := s.nextLevel
      if s.binMode then
        let lb := pushU32 (pushU32 (pushU8 s.levelBytes 2) aid) bid
        modify fun st => { st with
          levels := st.levels.insert lv id
          nextLevel := id + 1
          levelBytes := lb }
      else
        modify fun st => { st with
          levels := st.levels.insert lv id
          nextLevel := id + 1
          lines := st.lines.push s!"{id} #UIM {aid} {bid}" }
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

private def addExpr (e : Expr) (line : Nat → String) (bin : ByteArray → ByteArray) :
    StateM ExportState Nat := do
  let s ← get
  match s.exprs.get? e with
  | some id => pure id
  | none =>
    let id := s.nextExpr
    if s.binMode then
      modify fun st => { st with
        exprs := st.exprs.insert e id
        nextExpr := id + 1
        exprBytes := bin st.exprBytes }
    else
      modify fun st => { st with
        exprs := st.exprs.insert e id
        nextExpr := id + 1
        lines := st.lines.push (line id) }
    pure id

private def natLimbsAux (n : Nat) : List Nat :=
  if h : n = 0 then []
  else (n % 18446744073709551616) :: natLimbsAux (n / 18446744073709551616)
decreasing_by
  simp_wf
  exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private def pushU64List (b : ByteArray) (xs : List Nat) : ByteArray :=
  xs.foldl pushU64 b

private partial def internExpr (e0 : Expr) : StateM ExportState Nat := do
  if let .mdata _ e := e0 then
    return ← internExpr e
  if let some id := (← get).exprs.get? e0 then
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
    let s0 ← get
    if s0.binMode then
      let utf := s.toUTF8
      addExpr e0 (fun _ => "") (fun buf => pushU32 (pushU8 buf 9) utf.size ++ utf)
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

/-- Constants registered inside the dual kernel as trusted builtins. -/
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

/-- Convert a stored rule RHS (telescope over params/motives/minors/fields)
into the dual kernel convention (body under params/motives/minors/indices/
major/fields): strip the outer lambdas and shift outer bound variables. -/
private def recRhsConv (numParams numMotives numMinors numIndices nfields : Nat)
    (rhs : Expr) : Expr :=
  let expected := numParams + numMotives + numMinors + nfields
  let body := stripLamN expected rhs
  shiftRecBVars body nfields (1 + numIndices) 0

private def upsSuffix (ups : List Name) : StateM ExportState String := do
  let ids ← ups.mapM internName
  match ids with
  | [] => pure ""
  | _ => pure (" " ++ String.intercalate " " (ids.map toString))

private def pushDeclBin (b : ByteArray) : StateM ExportState Unit :=
  modify fun st => { st with numDecls := st.numDecls + 1, declBytes := b }

private partial def emitConst (ci : ConstantInfo) : StateM ExportState Unit := do
  let st0 ← get
  match ci with
  | .axiomInfo v => do
    let nid ← internName v.name
    let tid ← internExpr v.type
    if st0.binMode then
      let upIds ← v.levelParams.mapM internName
      let s ← get
      let db := pushU32List (pushU16 (pushU32 (pushU32 (pushU8 s.declBytes 1) nid) tid) upIds.length) upIds
      pushDeclBin db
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
    if st0.binMode then
      let upIds ← v.levelParams.mapM internName
      let s ← get
      let db := pushU32List (pushU16 (pushU32 (pushU32 (pushU32 (pushU32 (pushU8 s.declBytes 2) nid) tid) vid) hintNum) upIds.length) upIds
      pushDeclBin db
    else
      let ups ← upsSuffix v.levelParams
      pushLine s!"#DEF {nid} {tid} {vid} {hintNum}{ups}"
  | .thmInfo v => do
    let nid ← internName v.name
    let tid ← internExpr v.type
    let vid ← internExpr v.value
    if st0.binMode then
      let upIds ← v.levelParams.mapM internName
      let s ← get
      let db := pushU32List (pushU16 (pushU32 (pushU32 (pushU32 (pushU8 s.declBytes 3) nid) tid) vid) upIds.length) upIds
      pushDeclBin db
    else
      let ups ← upsSuffix v.levelParams
      pushLine s!"#THM {nid} {tid} {vid}{ups}"
  | .opaqueInfo v => do
    let nid ← internName v.name
    let tid ← internExpr v.type
    let vid ← internExpr v.value
    if st0.binMode then
      let upIds ← v.levelParams.mapM internName
      let s ← get
      let db := pushU32List (pushU16 (pushU32 (pushU32 (pushU32 (pushU32 (pushU8 s.declBytes 2) nid) tid) vid) 0) upIds.length) upIds
      pushDeclBin db
    else
      let ups ← upsSuffix v.levelParams
      pushLine s!"#DEF {nid} {tid} {vid} 0{ups}"
  | .quotInfo _v =>
    ensureQuotLine
  | .inductInfo v => do
    let nid ← internName v.name
    let tid ← internExpr v.type
    let ctorIds ← v.ctors.mapM internName
    if st0.binMode then
      let upIds ← v.levelParams.mapM internName
      let s ← get
      let db0 := pushU16 (pushU32 (pushU32 (pushU32 (pushU32 (pushU8 s.declBytes 4) nid) tid) v.numParams) v.numIndices) ctorIds.length
      let db1 := pushU32List (pushU16 (pushU32List db0 ctorIds) upIds.length) upIds
      pushDeclBin db1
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
    if st0.binMode then
      let upIds ← v.levelParams.mapM internName
      let s ← get
      let db := pushU32List (pushU16 (pushU32 (pushU32 (pushU32 (pushU32 (pushU32 (pushU32 (pushU8 s.declBytes 5) nid) indId) v.cidx) v.numParams) v.numFields) tid) upIds.length) upIds
      pushDeclBin db
    else
      let ups ← upsSuffix v.levelParams
      pushLine s!"#CTOR {nid} {indId} {v.cidx} {v.numParams} {v.numFields} {tid}{ups}"
  | .recInfo v => do
    let nid ← internName v.name
    let indId ← internName v.getMajorInduct
    let tid ← internExpr v.type
    let kflag := if v.k then 1 else 0
    if st0.binMode then
      let ruleTriples ← v.rules.mapM fun r => do
        let cid ← internName r.ctor
        let rid ← internExpr (recRhsConv v.numParams v.numMotives v.numMinors
          v.numIndices r.nfields r.rhs)
        pure (cid, r.nfields, rid)
      let upIds ← v.levelParams.mapM internName
      let s ← get
      let db0 := pushU16 (pushU32 (pushU8 (pushU32 (pushU32 (pushU32 (pushU32 (pushU32 (pushU32 (pushU8 s.declBytes 6) nid) indId) v.numParams) v.numIndices) v.numMotives) v.numMinors) kflag) tid) ruleTriples.length
      let db1 := ruleTriples.foldl (fun acc (cid, nf, rid) => pushU32 (pushU32 (pushU32 acc cid) nf) rid) db0
      let db2 := pushU32List (pushU16 db1 upIds.length) upIds
      pushDeclBin db2
    else
      let ruleParts ← v.rules.mapM fun r => do
        let cid ← internName r.ctor
        let rid ← internExpr (recRhsConv v.numParams v.numMotives v.numMinors
          v.numIndices r.nfields r.rhs)
        pure s!"{cid}:{r.nfields}:{rid}"
      let ups ← upsSuffix v.levelParams
      pushLine s!"#REC {nid} {indId} {v.numParams} {v.numIndices} {v.numMotives} {v.numMinors} {kflag} {tid} ; {String.intercalate " " ruleParts} ;{ups}"

private partial def visitConst (env : Environment) (n : Name) :
    StateM ExportState Unit := do
  let s ← get
  if s.visited.contains n then
    pure ()
  else if isKernelBuiltin n then
    if isQuotBuiltin n then
      ensureQuotLine
    else
      pure ()
  else
    modify fun st => { st with visited := st.visited.insert n }
    match env.find? n with
    | none => setErr s!"unknown constant {n}"
    | some ci => do
      for d in constDeps ci do
        visitConst env d
      emitConst ci
      if ci.name == `String && env.contains `String.ofList then
        visitConst env `String.ofList

private def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl Name.mkStr Name.anonymous

private structure ExportConfig where
  proofMod : Name
  theorems : Array Name
  outFile : String
  binMode : Bool

private def parseArgs (args : List String) : IO ExportConfig := do
  let mut proofMod : Option Name := none
  let mut theorems : Array Name := #[]
  let mut outFile : Option String := none
  let mut fmtOpt : Option String := none
  for arg in args do
    if let some v := arg.dropPrefix? "--proof-mod=" then
      proofMod := some (parseName v.toString)
    else if let some v := arg.dropPrefix? "--theorems=" then
      for item in (v.toString.splitOn ",") do
        let trimmed := item.trimAscii.toString
        if !trimmed.isEmpty then
          theorems := theorems.push (parseName trimmed)
    else if let some v := arg.dropPrefix? "--out=" then
      outFile := some v.toString
    else if let some v := arg.dropPrefix? "--format=" then
      fmtOpt := some v.toString
    else
      throw <| IO.userError s!"unknown argument: {arg}"
  let some pm := proofMod
    | throw <| IO.userError "missing --proof-mod=<Module>"
  let some out := outFile
    | throw <| IO.userError "missing --out=<file.export>"
  if theorems.isEmpty then
    throw <| IO.userError "missing --theorems=<t1,t2,...>"
  let binMode ← match fmtOpt with
    | some "bin" => pure true
    | some "text" => pure false
    | some other => throw <| IO.userError s!"unknown --format={other} (expected text|bin)"
    | none => pure (out.endsWith ".ldx")
  pure { proofMod := pm, theorems := theorems, outFile := out, binMode := binMode }

def main (args : List String) : IO UInt32 := do
  try
    let cfg ← parseArgs args
    Lean.initSearchPath (← Lean.findSysroot)
    let env ← Lean.importModules #[{ module := cfg.proofMod }] {}
    for t in cfg.theorems do
      if env.find? t |>.isNone then
        throw <| IO.userError s!"theorem not found: {t}"
    let action : StateM ExportState Unit := do
      for t in cfg.theorems do
        visitConst env t
    let (_, st) := action.run { binMode := cfg.binMode }
    match st.err with
    | some e =>
      IO.eprintln s!"EXPORT FAILED: {e}"
      pure 1
    | none =>
      if cfg.binMode then
        let hdr := pushU32 (pushU32 (pushU32 (pushU32 ("LDX1".toUTF8) (st.nextName - 1)) (st.nextLevel - 1)) (st.nextExpr - 1)) st.numDecls
        let payload := hdr ++ st.nameBytes ++ st.levelBytes ++ st.exprBytes ++ st.declBytes
        IO.FS.writeBinFile cfg.outFile payload
        IO.println s!"exported LDX1 ({st.nextName - 1} names, {st.nextLevel - 1} levels, {st.nextExpr - 1} exprs, {st.numDecls} decls, {payload.size} bytes) to {cfg.outFile}"
      else
        let body := String.intercalate "\n" st.lines.toList
        let content := if body.isEmpty then body else body ++ "\n"
        IO.FS.writeFile cfg.outFile content
        IO.println s!"exported {st.lines.size} lines to {cfg.outFile}"
      pure 0
  catch e =>
    IO.eprintln s!"EXPORT ERROR: {e}"
    pure 1
