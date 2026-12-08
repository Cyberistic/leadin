import LeadinTrusted.Audit

open Lean LeadinTrusted.Audit

private def parseName (s : String) : Name :=
  s.splitOn "." |>.foldl Name.mkStr Name.anonymous

private def parseArgs (args : List String) : IO AuditConfig := do
  let mut proofMod : Option Name := none
  let mut capturedMods : Array Name := #[]
  let mut specMods : Array Name := #[]
  let mut theorems : Array Name := #[]
  for arg in args do
    if let some v := arg.dropPrefix? "--proof-mod=" then
      proofMod := some (parseName v.toString)
    else if let some v := arg.dropPrefix? "--captured-mod=" then
      capturedMods := capturedMods.push (parseName v.toString)
    else if let some v := arg.dropPrefix? "--spec-mod=" then
      specMods := specMods.push (parseName v.toString)
    else if let some v := arg.dropPrefix? "--theorems=" then
      for item in (v.toString.splitOn ",") do
        let trimmed := item.trimAscii.toString
        if !trimmed.isEmpty then
          theorems := theorems.push (parseName trimmed)
    else
      throw <| IO.userError s!"unknown argument: {arg}"
  let some pm := proofMod
    | throw <| IO.userError "missing --proof-mod=<Module>"
  if capturedMods.isEmpty then
    throw <| IO.userError "missing at least one --captured-mod=<Module>"
  pure {
    proofMod := pm
    capturedMods := capturedMods
    specMods := specMods
    theorems := theorems
  }

def main (args : List String) : IO UInt32 := do
  try
    let cfg ← parseArgs args
    Lean.initSearchPath (← Lean.findSysroot)
    let env ← Lean.importModules #[{ module := cfg.proofMod }] {}
    match ← auditEnvironment env cfg with
    | .ok json =>
      IO.println json.compress
      pure 0
    | .error err =>
      IO.eprintln s!"AUDIT FAILED: {err}"
      pure 1
  catch e =>
    IO.eprintln s!"AUDIT ERROR: {e}"
    pure 1
