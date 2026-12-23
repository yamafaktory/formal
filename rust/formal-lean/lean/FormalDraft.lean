import Lean

namespace FormalDraft
open Lean Elab Command

/-- Print each declaration of the file with its lines, counted from the end of the file, and then
the mark alone, which says that Lean read the whole file. -/
elab "#formal_declared " mark:str : command => do
  let env ← getEnv
  let lines := ((← getFileMap).source.splitOn "\n").length
  for (name, info) in env.constants.map₂.toList do
    if let some ranges := declRangeExt.find? env name then
      let json := Json.mkObj [
        ("name", toJson (privateToUserName name).toString),
        ("first", toJson (lines - ranges.range.pos.line)),
        ("last", toJson (lines - ranges.range.endPos.line)),
        ("axiom", toJson (info matches .axiomInfo _))]
      logInfo m!"{mark.getString} {json.compress}"
  logInfo mark.getString

end FormalDraft
