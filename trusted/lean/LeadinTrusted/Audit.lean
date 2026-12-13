import Lean

/-!
# LeadinTrusted.Audit

Anneal-style kernel verification auditor:
1. Confirms every registered verification theorem exists as a `thmInfo`.
2. Checks `#print axioms` (`Lean.collectAxioms`) contains ONLY standard Lean
   foundations (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`,
   zero custom axioms.
3. Enforces **statement-origin separation**: every constant appearing in a
   theorem's statement (and transitively inside any definition/recursor from
   captured or spec modules) originates exclusively from `Init`, `Std`,
   `LeadinTrusted`, registered captured modules, or registered human-reviewed
   spec modules — never from `LeadinTheory` or untrusted proof modules.
-/

namespace LeadinTrusted.Audit

open Lean

structure AuditConfig where
  proofMod : Name
  capturedMods : Array Name
  specMods : Array Name
  theorems : Array Name
  deriving Repr

private def allowedAxioms : Array Name :=
  #[`propext, `Classical.choice, `Quot.sound]

private def hasPrefix (modName pfx : Name) : Bool :=
  modName == pfx || pfx.isPrefixOf modName

private def isTrustedCoreModule (modName : Name) : Bool :=
  hasPrefix modName `Init ||
  hasPrefix modName `Std ||
  hasPrefix modName `LeadinTrusted

private def isAllowedStatementModule (cfg : AuditConfig) (modName : Name) : Bool :=
  if hasPrefix modName `LeadinTheory then false
  else if modName == cfg.proofMod then false
  else if isTrustedCoreModule modName then true
  else cfg.capturedMods.contains modName || cfg.specMods.contains modName

private def shouldExpandModule (cfg : AuditConfig) (modName : Name) : Bool :=
  cfg.capturedMods.contains modName || cfg.specMods.contains modName

private def checkStatementOrigins (env : Environment) (cfg : AuditConfig)
    (thmName : Name) (thmType : Expr) : Except String Unit := do
  let mut visited : NameSet := {}
  let mut queue : Array Name := thmType.getUsedConstants
  let mut idx := 0
  while h : idx < queue.size do
    let c := queue[idx]
    idx := idx + 1
    if visited.contains c then
      continue
    visited := visited.insert c
    let some modIdx := env.getModuleIdxFor? c
      | throw s!"theorem '{thmName}': constant '{c}' in statement has no owning module (untrusted/local)"
    let modName := env.header.moduleNames[modIdx.toNat]!
    if !isAllowedStatementModule cfg modName then
      throw s!"theorem '{thmName}': statement depends on '{c}' from disallowed module '{modName}'"
    if shouldExpandModule cfg modName then
      if let some cInfo := env.find? c then
        for dep in cInfo.type.getUsedConstants do
          if !visited.contains dep then
            queue := queue.push dep
        if let some val := cInfo.value? then
          for dep in val.getUsedConstants do
            if !visited.contains dep then
              queue := queue.push dep

def auditTheorem (cfg : AuditConfig) (thmName : Name) : CoreM (Except String Json) := do
  let env ← getEnv
  let some cInfo := env.find? thmName
    | return .error s!"theorem '{thmName}' not found in environment"
  let ConstantInfo.thmInfo info := cInfo
    | return .error s!"'{thmName}' is not a theorem (cannot audit non-theorem declaration)"
  let axioms ← Lean.collectAxioms thmName
  let mut badAxioms : Array String := #[]
  let mut axNames : Array String := #[]
  for ax in axioms do
    axNames := axNames.push ax.toString
    if !allowedAxioms.contains ax then
      badAxioms := badAxioms.push ax.toString
  if !badAxioms.isEmpty then
    return .error s!"theorem '{thmName}' depends on disallowed axioms: {String.intercalate ", " badAxioms.toList}"
  match checkStatementOrigins env cfg thmName info.type with
  | .error e => return .error e
  | .ok () =>
    let sortedAx := axNames.qsort (· < ·)
    let ppType := toString (format info.type)
    return .ok <| Json.mkObj [
      ("name", Json.str thmName.toString),
      ("type", Json.str ppType),
      ("axioms", Json.arr (sortedAx.map Json.str))
    ]

def auditEnvironment (env : Environment) (cfg : AuditConfig) : IO (Except String Json) := do
  if cfg.theorems.isEmpty then
    return .error "no theorems specified for audit"
  let action : CoreM (Except String Json) := do
    let mut results : Array Json := #[]
    for thmName in cfg.theorems do
      match ← auditTheorem cfg thmName with
      | .error e => return .error e
      | .ok r => results := results.push r
    return .ok <| Json.mkObj [
      ("status", Json.str "ok"),
      ("proof_module", Json.str cfg.proofMod.toString),
      ("captured_modules", Json.arr (cfg.capturedMods.map (fun n => Json.str n.toString))),
      ("spec_modules", Json.arr (cfg.specMods.map (fun n => Json.str n.toString))),
      ("theorems", Json.arr results)
    ]
  let (res, _) ← action.toIO { fileName := "<audit>", fileMap := default } { env := env }
  pure res

private def pushConsts (visited : Std.HashSet Name) (stack : Array Name)
    (cs : Array Name) : Array Name :=
  cs.foldl (init := stack) fun st c =>
    if visited.contains c then st else st.push c

private def pushConstList (visited : Std.HashSet Name) (stack : Array Name)
    (cs : List Name) : Array Name :=
  cs.foldl (init := stack) fun st c =>
    if visited.contains c then st else st.push c

/-- Single-pass batch audit across multiple receipts sharing `env`.
Checks theorem existence, per-receipt statement-origin separation, and
transitive axiom soundness in one shared `visited` traversal (O(|env|)). -/
def auditBatch (env : Environment) (configs : Array AuditConfig) : Except String Nat := do
  let mut visited : Std.HashSet Name := {}
  let mut stack : Array Name := #[]
  let mut totalThms : Nat := 0
  for cfg in configs do
    if cfg.theorems.isEmpty then
      throw s!"no theorems specified for audit ({cfg.proofMod})"
    for thmName in cfg.theorems do
      let some cInfo := env.find? thmName
        | throw s!"theorem '{thmName}' not found in environment"
      let ConstantInfo.thmInfo info := cInfo
        | throw s!"'{thmName}' is not a theorem (cannot audit non-theorem declaration)"
      checkStatementOrigins env cfg thmName info.type
      if !visited.contains thmName then
        stack := stack.push thmName
      while !stack.isEmpty do
        let c := stack.back!
        stack := stack.pop
        if visited.contains c then
          continue
        visited := visited.insert c
        let some ci := env.find? c
          | throw s!"theorem '{thmName}': unknown constant '{c}'"
        if let .axiomInfo v := ci then
          if !allowedAxioms.contains v.name then
            throw s!"theorem '{thmName}' depends on disallowed axiom: {v.name}"
        stack := pushConsts visited stack ci.type.getUsedConstants
        match ci with
        | .defnInfo v =>
          stack := pushConsts visited stack v.value.getUsedConstants
          stack := pushConstList visited stack v.all
        | .thmInfo v =>
          stack := pushConsts visited stack v.value.getUsedConstants
          stack := pushConstList visited stack v.all
        | .opaqueInfo v =>
          stack := pushConsts visited stack v.value.getUsedConstants
          stack := pushConstList visited stack v.all
        | .inductInfo v =>
          stack := pushConstList visited stack v.ctors
          stack := pushConstList visited stack v.all
        | .ctorInfo v =>
          if !visited.contains v.induct then
            stack := stack.push v.induct
        | .recInfo v =>
          let maj := v.getMajorInduct
          if !visited.contains maj then
            stack := stack.push maj
          stack := pushConstList visited stack v.all
          for r in v.rules do
            if !visited.contains r.ctor then
              stack := stack.push r.ctor
            stack := pushConsts visited stack r.rhs.getUsedConstants
        | .quotInfo _ | .axiomInfo _ => pure ()
      totalThms := totalThms + 1
  pure totalThms

end LeadinTrusted.Audit
