import FormalLearnClauses
import FormalLearnDraw

namespace FormalLearn
open FormalFinite

/-- The actions of each constructor apart, once for each binary digit of their number. So a run
takes the only action of a constructor rarely, but far more often than among all the actions. -/
def alike {α : Type} (kind : α → Nat) (actions : List α) : Array (Array α) :=
  (actions.map kind).eraseDups.toArray.flatMap fun k =>
    let own := (actions.filter (kind · == k)).toArray
    Array.replicate (own.size.log2 + 1) own

def picked {α : Type} (actions : Array (Array α)) (i : Nat) : Option α := do
  let own ← actions[i % actions.size]?
  own[i / actions.size % own.size]?

def steps {σ α : Type} [BEq σ] [Draw σ] (step : σ → α → σ) (actions : List α) (s : σ) :
    Array (σ × σ) :=
  actions.foldl (fun out a =>
    let t := step s a
    if unmoved s t then out else out.push (s, Draw.keep t)) #[]

def spread {σ τ : Type} (all : Array σ) (f : Array σ → Array τ) : Array τ :=
  let share := all.size / 8 + 1
  let parts := (List.range 8).map fun i => Task.spawn fun _ =>
    f (all.extract (i * share) (i * share + share))
  parts.foldl (fun out part => out ++ part.get) #[]

def moves {σ α : Type} [BEq σ] [Draw σ] (states : Array σ) (step : σ → α → σ)
    (actions : List α) : Array (σ × σ) :=
  spread states (·.flatMap (steps step actions))

/-- The states that runs of the machine reach from `starts` while `holds` stays true. A small change
to a reached state grows on such a run into one from which a step breaks a property. -/
def drift {σ α : Type} [BEq σ] [Draw σ] (starts : Array σ) (step : σ → α → σ)
    (actions : Array (Array α)) (holds : σ → Bool) (length : Nat) : Array σ :=
  let run := fun (s : σ) (seed : Nat) => Id.run do
    let mut s := s
    let mut out := #[]
    for at_ in [0:length] do
      for try_ in [0:60] do
        let some a := picked actions (mixed (60 * (seed * length + at_) + try_)) | break
        let t := step s a
        if unmoved s t || !holds t then continue
        s := Draw.keep t
        out := out.push s
        break
    return out
  spread ((Array.range starts.size).zip starts) (·.flatMap fun (seed, s) =>
    if holds s then run s seed else #[])

/-- The entries of `all` whose bit is set in `bits`. -/
def marked {τ : Type} (bits : Nat) (all : Array τ) : Array τ :=
  ((Array.range all.size).zip all).filterMap fun (i, a) => if bits.testBit i then some a else none

/-- The states where each clause of `cs` holds. -/
def Lang.where_ [Bound] {σ τ : Type} (lang : Lang σ) (cs : List Clause) (keep : Bool)
    (state : τ → σ) (all : Array τ) : Array τ :=
  let used := (cs.flatMap fun c => c.map (·.1)).eraseDups
  let atoms := lang.atoms.toArray
  let few := { lang with atoms := used.map (atoms[·]!) }
  let full := 2 ^ all.size - 1
  let tab := table few (all.map state)
  let held := cs.foldl (fun b c =>
    b &&& truth full tab (c.map fun (i, p) => (used.idxOf i, p))) full
  marked (if keep then held else full ^^^ held) all

/-- The size of the larger instance that `outright` looks at. -/
def wide : Nat := 12

/-- At most `most` of the states, from all over the list. -/
def scattered {σ : Type} (states : Array σ) (most : Nat) : Array σ :=
  let stride := states.size / most + 1
  (Array.range most).filterMap fun i => states[i * stride]?

/-- At most 20 of `states`, where each clause that is not `lost` holds. A careful look keeps only
those where each one also holds in a larger instance. -/
def Lang.outright {σ : Type} (lang : Lang σ) (careful : Bool) (cs : Array Clause)
    (lost : Array Bool) (states : Array σ) : Array σ :=
  let states := scattered states 20
  if !careful then states else
    let own := (List.range cs.size).filterMap fun i => if lost[i]! then none else cs[i]?
    let _ : Bound := ⟨wide⟩
    lang.where_ own true id states

/-- The clauses in `lost`, and each one that some state of `after` breaks. -/
def Lang.losing [Bound] {σ : Type} (lang : Lang σ) (cs : Array Clause) (lost : Array Bool)
    (after : Array σ) : Array Bool :=
  let full := 2 ^ after.size - 1
  let tab := table lang after
  lost.mapIdx fun i gone => gone || truth full tab (cs.getD i []) != full

/-- Goes over the parts of a pool, and chooses clauses until no step breaks the target or a chosen
clause. Each part comes with its states from which a step breaks the target. Says whether it got
there, because sometimes no clause excludes a state, or the time `end_` comes first. Gives nothing
when a step breaks the target from a state where each clause holds that a proof can keep. -/
def widen [Bound] {σ α : Type} [BEq σ] [Draw σ] (parts : Array (Array σ × Array σ))
    (step : σ → α → σ) (actions : List α) (lang : Lang σ) (cs : Array Clause) (visits : Nat)
    (end_ : Nat) (careful : Bool) : IO (Option (List Nat × Bool)) := do
  let mut chosen : List Nat := []
  let mut lost := Array.replicate cs.size false
  let mut quiet := 0
  let names := lang.names
  let atoms := lang.atoms.toArray
  for visit in [0:visits] do
    if quiet == parts.size then return some (chosen, true)
    if (← IO.monoMsNow) > end_ then break
    let (states, doomed) := parts[visit % parts.size]!
    let own := chosen.map (cs.getD · [])
    let doomed := lang.where_ own true id doomed
    let hopeless := !doomed.isEmpty
    let bad := if hopeless then doomed else spread states fun states =>
      let moved := (lang.where_ own true id states).flatMap (steps step actions)
      (lang.where_ own false (·.2) moved).map (·.1)
    quiet := if bad.isEmpty then quiet + 1 else 0
    if bad.isEmpty then continue
    let bad := sample bad 300
    let full := 2 ^ bad.size - 1
    let tab := table lang bad
    let held := cs.map (truth full tab)
    let mut left := full
    for _ in [0:cs.size] do
      if left == 0 then break
      let mut best := (0, 0)
      for i in [0:cs.size] do
        if lost[i]! then continue
        let hit := count (left &&& (full ^^^ held.getD i full)) bad.size
        if hit > best.2 then best := (i, hit)
      if best.2 == 0 then
        let stuck := lang.outright careful cs lost (marked left bad)
        if stuck.isEmpty then return some (chosen, false)
        if hopeless then return none
        lost := lang.losing cs lost (stuck.flatMap fun s => (steps step actions s).map (·.2))
        chosen := chosen.filter (!lost[·]!)
        break
      for i in best.1 :: lang.merged names atoms cs best.1 do
        unless lost[i]! || chosen.contains i do
          chosen := chosen ++ [i]
          left := left &&& held.getD i full
  return some (chosen, quiet == parts.size)

/-- The fields of the state that the atom names, such as `m` and `c` in `s.m v0 < s.c v0`, and its
helper predicate when it is one. -/
def Atom.fields {σ : Type} (a : Atom σ) : List String :=
  (a.text.splitToList fun c => " ()".contains c).filterMap fun name =>
    if name.startsWith "s." then
      some (String.ofList (name.toList.drop 2))
    else if name.startsWith "_root_." then some name else none

/-- After how many milliseconds `fewest` starts no new attempt. The stage prints only at its end, so
an attempt too many would lose the clauses it has. -/
def mostTrying : Nat := 35000

/-- After how many milliseconds of the stage `widen` stops with the clauses it has. -/
def mostWidening : Nat := 50000

/-- The clauses that `widen` chooses, from as few fields of the state as it can. A fact about a
field that the property does not need costs Lean time, and may need more such facts. -/
def fewest [Bound] {σ α : Type} [BEq σ] [Draw σ] (pool : Array σ) (step : σ → α → σ)
    (actions : List α) (target : σ → Bool) (lang : Lang σ) (cs : Array Clause)
    (most visits end_ : Nat) : IO (Array Clause × List Nat) := do
  let started ← IO.monoMsNow
  let named := lang.atoms.toArray.map (·.fields)
  let parts ← IO.lazyPure fun _ =>
    (Array.range ((pool.size + most - 1) / most)).map fun i =>
      let states := pool.extract (i * most) (i * most + most)
      (states, spread states fun states => states.filter fun s =>
        !target s || (steps step actions s).any fun (_, t) => !target t)
  let quick ← widen parts step actions lang cs visits end_ false
  let careful := quick.isNone
  let some first ← if careful then widen parts step actions lang cs visits end_ true else pure quick
    | return (cs, [])
  let mut best := (cs, first)
  for field in (lang.atoms.flatMap (·.fields)).eraseDups do
    if (← IO.monoMsNow) - started > mostTrying then break
    let names := fun (c : Clause) => c.any fun (i, _) => named[i]!.contains field
    let fewer := best.1.filter (!names ·)
    if fewer.size == best.1.size then continue
    if best.2.2 && !best.2.1.any (fun i => names (best.1.getD i [])) then continue
    if let some less ← widen parts step actions lang fewer visits end_ careful then
      if less.2 then best := (fewer, less)
  return (best.1, best.2.1)

/-- The clauses that keep a step from breaking `target`, from a state where `assumed` holds. When
`assumed` leaves out a condition of `target`, they also exclude each state where it fails. Gives
nothing when a step breaks `target` from a state where each clause holds that a proof can keep. -/
def chooseWith [Bound] {σ α : Type} [BEq σ] [Draw σ] (all : Array σ) (step : σ → α → σ)
    (actions : List α) (assumed target : σ → Bool) (lang : Lang σ) (cs : Array Clause)
    (most rounds : Nat) (careful : Bool) : Option (List Nat) := Id.run do
  let reached := all.filter assumed
  let mut chosen : List Nat := []
  let mut lost := Array.replicate cs.size false
  let mut pool := reached
  for pass in [0:3] do
    let taken := sample pool most
    let still := (taken.filter (!target ·)).map fun s => (s, s)
    let moved := still ++ moves taken step actions
    let n := moved.size
    let full := 2 ^ n - 1
    let after := moved.map (·.2)
    let before := Task.spawn fun _ => table lang (moved.map (·.1))
    let post := table lang after
    let pre := before.get
    let preC := cs.map (truth full pre)
    let postC := cs.map (truth full post)
    let kept := pack after target
    let mut dropping := true
    while dropping do
      dropping := false
      let own := (List.range cs.size).filter (!lost[·]!)
      let standing := own.foldl (fun b i => b &&& preC[i]!) full
      let broken := standing &&& (full ^^^ own.foldl (fun b i => b &&& postC[i]!) kept)
      if broken == 0 then break
      let stuck := lang.outright careful cs lost ((marked broken moved).map (·.1))
      for s in stuck do
        let next := (if target s then #[] else #[s]) ++ (steps step actions s).map (·.2)
        if next.any (!target ·) then return none
        lost := lang.losing cs lost next
        dropping := true
    chosen := chosen.filter (!lost[·]!)
    let mut okPre := chosen.foldl (fun b i => b &&& preC[i]!) full
    let mut okPost := chosen.foldl (fun b i => b &&& postC[i]!) kept
    for _ in [0:rounds] do
      let bad := okPre &&& (full ^^^ okPost)
      if bad == 0 then break
      let mut best := (0, 0)
      for i in [0:cs.size] do
        if lost[i]! then continue
        let hit := count (bad &&& (full ^^^ preC[i]!)) n
        if hit > best.2 then best := (i, hit)
      if best.2 == 0 then return some chosen
      chosen := chosen ++ [best.1]
      okPre := okPre &&& preC[best.1]!
      okPost := okPost &&& postC[best.1]!
    if pass == 2 || reached.size ≤ most then break
    pool := lang.where_ (chosen.map (cs.getD · [])) true id reached
  return some chosen

@[inherit_doc chooseWith]
def choose [Bound] {σ α : Type} [BEq σ] [Draw σ] (all : Array σ) (step : σ → α → σ)
    (actions : List α) (assumed target : σ → Bool) (lang : Lang σ) (cs : Array Clause)
    (most rounds : Nat) : List Nat :=
  let attempt := chooseWith all step actions assumed target lang cs most rounds
  (attempt false <|> attempt true).getD []

end FormalLearn
