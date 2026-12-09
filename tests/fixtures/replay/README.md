# Replay

What con-ron, the kernel formal replays each proof in, reads: the full export of a theorem,
down to Lean's prelude.

- `two.ndjson` is the export of `theorem Small.two : 2 + 2 = 4 := rfl`. Lean 4.35.0 wrote
  it through `LeanExport`, with the recursor map `fullExport` in `FormalCheck.lean` builds.
- `five.ndjson` is the same file with one literal changed by hand from `4` to `5`. It
  states `2 + 2 = 5` and keeps the proof `rfl`, so con-ron must refuse it.
- `projection.ndjson` is the export of two structures with one `Nat` field each, `Box` and
  `Other`, and of a theorem about each one's projection. `fullExport` wrote it the same way.
- `other.ndjson` is the same file with one projection node changed by hand: the node in
  `Other.n` names `Box`. nanoda once missed this forgery, because it did not check the
  structure a projection names. The fields have the same type, so only that check refuses it.
