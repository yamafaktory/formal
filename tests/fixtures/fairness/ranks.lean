import FormalWalk

open FormalLasso

def table {β : Type} : Nat → List β → Temporal.Table β
  | 0, _ | _, [] => .leaf
  | fuel + 1, e :: es =>
    let half := fun k => (es.zipIdx.filter (·.2 % 2 == k)).map (·.1)
    .node (table fuel (half 0)) e (table fuel (half 1))

def proving : Fairness Nat → Temporal.Need Nat
  | .again group => .again group
  | .weak group => .weak group
  | .strong group => .strong group

#eval show IO Unit from do
  let mut gen := mkStdGen 11
  let mut ranked := 0
  let mut nested := 0
  let mut deeper := 0
  let mut looping := 0
  let mut bad := 0
  for _ in [0:10000] do
    let (n, g) := randNat gen 1 7
    let (last, g) := randNat g 0 6
    let (needCount, g) := randNat g 0 5
    gen := g
    let actions := List.range (last + 1)
    let mut targets : Array (Array Nat) := #[]
    for v in [0:n] do
      let mut out := #[]
      for _ in actions do
        let (moves, g) := randNat gen 0 2
        let (w, g) := randNat g 0 (n - 1)
        gen := g
        out := out.push (if moves == 0 then w else v)
      targets := targets.push out
    let step := fun (s a : Nat) => (targets[s]?.bind (·[a]?)).getD s
    let mut needs : List (Fairness Nat) := []
    for _ in [0:needCount] do
      let (kind, g) := randNat gen 0 7
      let (one, g) := randNat g 0 last
      let (other, g) := randNat g 0 last
      gen := g
      let group := fun a => a == one || a == other
      needs := (if kind == 0 then .again (· == one) else if kind == 1 then .weak group
        else .strong group) :: needs
    let (starts, g) := randNat gen 0 (2 ^ n - 1)
    let (goal, g) := randNat g 0 n
    gen := g
    let p := fun s => starts / 2 ^ s % 2 == 1
    let q := fun s => s == goal
    let graph := build [0] step actions n 100
    let (seen, roots) := waiting graph (some p) q
    let allowed := seen.map (·.isSome)
    let loop := (fairLoop graph.edges needs allowed roots).isSome
    match FormalRank.ranks graph.edges needs (needs.length + 1) allowed roots with
    | none =>
      looping := looping + 1
      if !loop then bad := bad + 1
    | some found =>
      ranked := ranked + 1
      if found.any (·.length > 1) then nested := nested + 1
      if found.any (·.length > 2) then deeper := deeper + 1
      let entries := graph.states.toList.zipIdx.map fun (s, i) =>
        (s, found[i]!, i, graph.edges[i]!.toList.map (·.2))
      let holds := Temporal.checked 0 step (fun s => p s = true) (fun s => q s = true)
        (needs.map proving) actions (table entries.length entries)
      if loop || !holds then bad := bad + 1
  IO.println s!"ranked {ranked}, nested {nested}, deeper {deeper}, looping {looping}, wrong {bad}"
