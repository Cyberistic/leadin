import LeadinTrusted.Audit
import LeadinTrusted.Export

open Lean LeadinTrusted.Audit LeadinTrusted.Export

private def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl Name.mkStr Name.anonymous

private def parseCsvNames (s : String) : Array Name :=
  s.splitOn "," |>.foldl (init := #[]) fun acc item =>
    let trimmed := item.trimAscii.toString
    if trimmed.isEmpty then acc else acc.push (parseName trimmed)

private inductive AuditMode where
  | single (cfg : AuditConfig)
  | batch (manifestPath : String)

private def parseArgs (args : List String) : IO (AuditMode × Option String) := do
  let mut proofMod : Option Name := none
  let mut capturedMods : Array Name := #[]
  let mut specMods : Array Name := #[]
  let mut theorems : Array Name := #[]
  let mut batchPath : Option String := none
  let mut exportLdx : Option String := none
  for arg in args do
    if let some v := arg.dropPrefix? "--proof-mod=" then
      proofMod := some (parseName v.toString)
    else if let some v := arg.dropPrefix? "--captured-mod=" then
      capturedMods := capturedMods.push (parseName v.toString)
    else if let some v := arg.dropPrefix? "--spec-mod=" then
      specMods := specMods.push (parseName v.toString)
    else if let some v := arg.dropPrefix? "--theorems=" then
      theorems := theorems ++ parseCsvNames v.toString
    else if let some v := arg.dropPrefix? "--batch=" then
      batchPath := some v.toString
    else if let some v := arg.dropPrefix? "--export-ldx=" then
      exportLdx := some v.toString
    else
      throw <| IO.userError s!"unknown argument: {arg}"
  if let some bp := batchPath then
    if proofMod.isSome || !capturedMods.isEmpty || !specMods.isEmpty || !theorems.isEmpty then
      throw <| IO.userError "--batch cannot be combined with --proof-mod/--captured-mod/--spec-mod/--theorems"
    pure (.batch bp, exportLdx)
  else
    let some pm := proofMod
      | throw <| IO.userError "missing --proof-mod=<Module>"
    if capturedMods.isEmpty then
      throw <| IO.userError "missing at least one --captured-mod=<Module>"
    pure (.single {
      proofMod := pm
      capturedMods := capturedMods
      specMods := specMods
      theorems := theorems
    }, exportLdx)

private def parseBatchManifest (path : String) : IO (Array AuditConfig) := do
  let contents ← IO.FS.readFile path
  let mut configs : Array AuditConfig := #[]
  for line in contents.splitOn "\n" do
    if line.trimAscii.toString.isEmpty then
      continue
    let cols := line.splitOn "\t"
    if cols.length != 4 then
      throw <| IO.userError s!"batch manifest line must have 4 tab-separated columns: {line}"
    let pmStr := cols[0]!.trimAscii.toString
    if pmStr.isEmpty then
      throw <| IO.userError "batch entry missing proof_module"
    let pm := parseName pmStr
    let capturedMods := parseCsvNames cols[1]!
    if capturedMods.isEmpty then
      throw <| IO.userError s!"batch entry '{pm}' missing captured_modules"
    let specMods := parseCsvNames cols[2]!
    let theorems := parseCsvNames cols[3]!
    if theorems.isEmpty then
      throw <| IO.userError s!"batch entry '{pm}' missing theorems"
    configs := configs.push {
      proofMod := pm
      capturedMods := capturedMods
      specMods := specMods
      theorems := theorems
    }
  if configs.isEmpty then
    throw <| IO.userError "batch manifest is empty"
  pure configs

def main (args : List String) : IO UInt32 := do
  try
    let (mode, exportLdx) ← parseArgs args
    Lean.initSearchPath (← Lean.findSysroot)
    match mode with
    | .single cfg =>
      let env ← Lean.importModules #[{ module := cfg.proofMod }] {}
      match ← auditEnvironment env cfg with
      | .ok json =>
        if let some outPath := exportLdx then
          match ← exportEnvironment env cfg.theorems outPath true with
          | .ok _ => pure ()
          | .error err =>
            IO.eprintln s!"AUDIT FAILED (export-ldx): {err}"
            return 1
        IO.println json.compress
        pure 0
      | .error err =>
        IO.eprintln s!"AUDIT FAILED: {err}"
        pure 1
    | .batch manifestPath =>
      let configs ← parseBatchManifest manifestPath
      let mut imports : Array Import := #[]
      let mut seenMods : NameSet := {}
      for cfg in configs do
        if !seenMods.contains cfg.proofMod then
          seenMods := seenMods.insert cfg.proofMod
          imports := imports.push { module := cfg.proofMod }
      let env ← Lean.importModules imports {}
      let totalThms ←
        match auditBatch env configs with
        | .ok n => pure n
        | .error err =>
          IO.eprintln s!"AUDIT FAILED: {err}"
          return 1
      let mut allTheorems : Array Name := #[]
      let mut seenThms : NameSet := {}
      for cfg in configs do
        for thm in cfg.theorems do
          if !seenThms.contains thm then
            seenThms := seenThms.insert thm
            allTheorems := allTheorems.push thm
      if let some outPath := exportLdx then
        match ← exportEnvironment env allTheorems outPath true with
        | .ok _ => pure ()
        | .error err =>
          IO.eprintln s!"AUDIT FAILED (export-ldx): {err}"
          return 1
      let summary := Json.mkObj [
        ("status", Json.str "ok"),
        ("receipts", Json.num configs.size),
        ("theorems", Json.num totalThms)
      ]
      IO.println summary.compress
      pure 0
  catch e =>
    IO.eprintln s!"AUDIT ERROR: {e}"
    pure 1
