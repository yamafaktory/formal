import Lean

namespace FormalDraft
open Lean Elab Command

/-- Print each declaration of the file with the line and the column where it starts and ends, the
lines counted from the end of the file. Then print the mark alone, which says that Lean read the
whole file. -/
elab "#formal_declared " mark:str : command => do
  let env ← getEnv
  let lines := ((← getFileMap).source.splitOn "\n").length
  let place (at' : Position) := (lines - at'.line, at'.column)
  for (name, info) in env.constants.map₂.toList do
    let shown := privateToUserName name
    if shown.isInternal then continue
    if let some ranges := declRangeExt.find? env name then
      let json := Json.mkObj [
        ("name", toJson shown.toString),
        ("first", toJson (place ranges.range.pos)),
        ("last", toJson (place ranges.range.endPos)),
        ("axiom", toJson (info matches .axiomInfo _))]
      logInfo m!"{mark.getString} {json.compress}"
  logInfo mark.getString

end FormalDraft
