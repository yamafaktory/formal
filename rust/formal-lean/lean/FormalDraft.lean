import Lean

namespace FormalDraft
open Lean Elab Command

/-- Whether `name` uses `sorry`, itself or through a helper that Lean made for it. -/
partial def holed (env : Environment) (name : Name) : StateM NameSet Bool := do
  if (← get).contains name then return false
  modify (·.insert name)
  let some info := env.constants.map₂.find? name | return name == ``sorryAx
  let some value := info.value? (allowOpaque := true) | return false
  for used in value.getUsedConstants do
    if used == ``sorryAx then return true
    let helper := (declRangeExt.find? env used).isNone && name.isPrefixOf used
    if helper then
      if ← holed env used then return true
  return false

/-- Print each declaration of the file with its lines, counted from the end of the file. -/
elab "#formal_declared " mark:str : command => do
  let env ← getEnv
  let lines := ((← getFileMap).source.splitOn "\n").length
  for (name, info) in env.constants.map₂.toList do
    if let some ranges := declRangeExt.find? env name then
      let json := Json.mkObj [
        ("name", toJson (privateToUserName name).toString),
        ("first", toJson (lines - ranges.range.pos.line)),
        ("last", toJson (lines - ranges.range.endPos.line)),
        ("sorry", toJson ((holed env name).run' {} |>.run)),
        ("axiom", toJson (info matches .axiomInfo _))]
      logInfo m!"{mark.getString} {json.compress}"

end FormalDraft
