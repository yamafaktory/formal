import FormalWalk

open FormalLasso

abbrev Act := Nat × Nat

def subsets (n : Nat) : List (List Nat) :=
  (List.range (2 ^ n)).map fun m => (List.range n).filter fun i => m / 2 ^ i % 2 == 1

def fine (edges : Array (Array (Act × Nat))) (needs : List (Fairness Act)) (visited : List Nat)
    (took : List (Nat × Act × Nat)) : Bool :=
  let on := fun (need : Fairness Act) v => edges[v]!.any fun (b, w) => need.takes v w b
  needs.all fun need => took.any (fun (v, a, w) => need.takes v w a) ||
    match need with
    | .again _ => false
    | .weak _ => visited.any fun v => !on need v
    | .strong _ => visited.all fun v => !on need v

def brute (edges : Array (Array (Act × Nat))) (needs : List (Fairness Act)) : Bool :=
  (subsets edges.size).any fun s =>
    let took := s.flatMap fun v => (edges[v]!.toList.filter fun (_, w) => s.contains w).map (v, ·)
    let inside := Id.run do
      let mut a := Array.replicate edges.size false
      for v in s do a := a.set! v true
      return a
    !took.isEmpty && s.all (fun v => (reach edges inside [v]).2.size == s.length) && fine edges needs s took

def replay (edges : Array (Array (Act × Nat))) (needs : List (Fairness Act)) (loop : List Act)
    (x : Nat) : Bool := Id.run do
  let mut cur := x
  let mut took := []
  for a in loop do
    let some (_, w) := edges[cur]!.find? (·.1 == a) | return false
    took := (cur, a, w) :: took
    cur := w
  return cur == x && !loop.isEmpty && fine edges needs (took.map (·.1)) took

#eval show IO Unit from do
  let mut gen := mkStdGen 7
  let mut yes := 0
  let mut no := 0
  let mut bad := 0
  for _ in [0:4000] do
    let (n, g) := randNat gen 1 5
    let (kinds, g) := randNat g 1 3
    let (needCount, g) := randNat g 0 3
    gen := g
    let mut edges : Array (Array (Act × Nat)) := #[]
    for v in [0:n] do
      let mut out := #[]
      let (m, g) := randNat gen 0 3
      gen := g
      for k in [0:m] do
        let (w, g) := randNat gen 0 (n - 1)
        let (a, g) := randNat g 0 kinds
        gen := g
        out := out.push ((a, 10 * v + k), w)
      edges := edges.push out
    let mut needs : List (Fairness Act) := []
    for i in [0:needCount] do
      let (s, g) := randNat gen 0 2
      gen := g
      let group := fun (a : Act) => a.1 == i || (i == 2 && a.1 == 0)
      needs := (if s == 2 then .again group else if s == 0 then .weak group else .strong group) :: needs
    let expected := brute edges needs
    match fairLoop edges needs (Array.replicate n true) (Array.range n) with
    | some (loop, x) =>
      yes := yes + 1
      if !expected || !replay edges needs loop x then bad := bad + 1
    | none =>
      no := no + 1
      if expected then bad := bad + 1
  IO.println s!"found {yes}, none {no}, wrong {bad}"
