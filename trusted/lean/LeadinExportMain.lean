import LeadinTrusted.Export

open Lean LeadinTrusted.Export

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
    match ← exportEnvironment env cfg.theorems cfg.outFile cfg.binMode with
    | .ok msg =>
      IO.println msg
      pure 0
    | .error err =>
      IO.eprintln err
      pure 1
  catch e =>
    IO.eprintln s!"EXPORT ERROR: {e}"
    pure 1
