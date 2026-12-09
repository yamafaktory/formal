# Replay

What con-ron, the kernel formal replays each proof in, reads: the full export of a theorem,
down to Lean's prelude.

- `two.ndjson` is the export of `theorem Small.two : 2 + 2 = 4 := rfl`. Lean 4.35.0 wrote
  it through `LeanExport`, with the recursor map `fullExport` in `FormalCheck.lean` builds.
- `five.ndjson` is the same file with one literal changed by hand from `4` to `5`. It
  states `2 + 2 = 5` and keeps the proof `rfl`, so con-ron must refuse it.
- `projection.ndjson` is the export of `Small.box` and `Small.other` from this source. Lean
  4.35.0 wrote it through `fullExport`, as for `two.ndjson`.

  ```lean
  structure Box where
    n : Nat
  structure Other where
    n : Nat
  theorem Small.box (b : Box) : b.n = b.n := rfl
  theorem Small.other (o : Other) : o.n = o.n := rfl
  ```
- `other.ndjson` is the same file with one projection node changed by hand: the node in
  `Other.n` names `Box`. nanoda once missed this forgery (Lean issue #14576), because it did
  not check the structure a projection names. The fields have the same type, so only that
  check refuses it.
