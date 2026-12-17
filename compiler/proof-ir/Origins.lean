import Lean
import LeanExport.Parse

open Lean

private def emitOrigin (env : Environment) (n : Name) : IO Unit := do
  let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"missing origin of {n}"
  let parts := n.components.map fun c => match c with
    | .str _ s => toJson s
    | .num _ i => toJson i
    | .anonymous => Json.null
  IO.println <| Json.compress <| Json.arr #[toJson parts, toJson env.header.moduleNames[idx]!.toString]

-- Only report the declarations present in a selected export. Numeric
-- components remain numbers and a quoted string is never split on dots.
private def origins (mod path : String) : IO Unit := do
  let env ← importModules #[{module := mod.toName}] {}
  -- The full export is several GiB. Emit a superset and let the packer
  -- select the closure of each batch without reparsing the export in Lean.
  if path == "--all" then
    for (n, _) in env.constants do emitOrigin env n
    return
  let file ← IO.FS.Handle.mk path .read
  let data ← LeanExport.parseStream (IO.FS.Stream.ofHandle file)
  for (n, _) in data.constMap do emitOrigin env n

-- A public import can replace a theorem by an axiom with the same type.
-- Use the full environment for declaration kind and the exported one for
-- visibility. Never treat a successful kernel trial as an export grant.
private def visibleOrigin (full visible : Environment) (lib : String) (n : Name) : Option String := do
  guard (!n.isAnonymous && !n.isInternalDetail && !isPrivateName n)
  let d ← full.find? n
  guard (!d.isUnsafe && !d.isPartial)
  match d with
  | .thmInfo _ | .defnInfo _ => pure ()
  | _ => failure
  let idx ← full.getModuleIdxFor? n
  let origin := full.header.moduleNames[idx]!
  guard (origin.getRoot == lib.toName)
  let _ ← visible.find? n
  let publicIdx ← visible.getModuleIdxFor? n
  guard (origin == visible.header.moduleNames[publicIdx]!)
  return origin.toString

private def validPart (s : String) : Bool :=
  !s.isEmpty && !s.contains '.' && !s.isNat && !(s.dropPrefix? "+").any (·.isNat)

private def publicList (mod lib selection : String) : IO Unit := do
  unless ["Init", "Std", "Mathlib"].contains lib do
    throw <| IO.userError "expected Init, Std or Mathlib"
  let full ← importModules #[{module := mod.toName}] {}
  -- The bundle publishes by source module. An umbrella module may import
  -- that module privately even though the declaration is public there.
  let modules := full.header.moduleNames.filter (·.getRoot == lib.toName)
  let env ← importModules (modules.map fun m => {module := m}) {} (level := .exported)
  let visible := env.setExporting true
  let mut groups : Std.TreeMap String (Array String) := {}
  if selection == "--theorems" then
    for (n, d) in full.constants do
      unless d.isTheorem do continue
      let some origin := visibleOrigin full visible lib n | continue
      let parts := n.components.map (·.getString!)
      unless parts.all validPart do continue
      groups := groups.insert origin ((groups.getD origin #[]).push (toJson parts).compress)
  else
    let json ← IO.ofExcept <| Json.parse (← IO.FS.readFile selection)
    let names : Array (Array String) ← IO.ofExcept <| fromJson? json
    let mut seen : NameSet := {}
    for parts in names do
      unless !parts.isEmpty && parts.all validPart do
        throw <| IO.userError s!"unsupported v1 root {toJson parts}"
      let n := parts.foldl Name.str .anonymous
      if seen.contains n then throw <| IO.userError s!"duplicate root {n}"
      seen := seen.insert n
      let some origin := visibleOrigin full visible lib n
        | throw <| IO.userError s!"not a public theorem or definition of {lib}: {n}"
      groups := groups.insert origin ((groups.getD origin #[]).push (toJson parts).compress)
  if groups.isEmpty then throw <| IO.userError "empty public selection"
  -- Stable order independent of environment or input traversal.
  let rows := groups.toList.map fun (origin, names) =>
    "  {\"module\":" ++ (toJson origin).compress ++ ",\"names\":[\n    " ++
      String.intercalate ",\n    " names.qsortOrd.toList ++ "\n  ]}"
  IO.println <| "[\n" ++ String.intercalate ",\n" rows ++ "\n]"

-- A source dependency exposes the named module's own public declarations.
-- Older files without a module header have a single view. In a split module
-- the exported view can hide a theorem's body, so take its kind from full.
private def moduleNames (mod : String) : IO Unit := do
  let imports := #[{ module := mod.toName : Import }]
  let full ← importModules imports {}
  let some idx := full.header.moduleNames.idxOf? mod.toName
    | throw <| IO.userError s!"unknown module {mod}"
  let data := full.header.moduleData[idx]!
  let visible ← if data.isModule then
    do pure <| (← importModules imports {} (level := .exported)).setExporting true
    else pure full
  for d in data.constants do
    let n := d.name
    unless d.isTheorem || d.isDefinition do continue
    if d.isUnsafe || d.isPartial || n.isInternalDetail || isPrivateName n then continue
    unless (visible.find? n).isSome && n.components.all (·.isStr) do continue
    let parts := n.components.map (·.getString!)
    if parts.all fun s => validPart s && !s.contains "::" then
      IO.println (toJson parts).compress

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | ["--module", mod] => moduleNames mod
  | [mod, path] => origins mod path
  | ["--public", mod, lib, selection] => publicList mod lib selection
  | _ => throw <| IO.userError "expected MODULE (EXPORT.ndjson | --all), --module MODULE or --public MODULE LIBRARY (--theorems | NAMES.json)"
