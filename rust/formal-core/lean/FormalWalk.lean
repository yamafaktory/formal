import Std.Data.HashSet

namespace FormalBounded

def complete {α : Type} (actions : List α) (_ : ∀ a, a ∈ actions) : List α := actions

def walk {σ α : Type} [BEq σ] [Hashable σ] (init : σ) (step : σ → α → σ) (actions : List α)
    (holds : σ → Bool) (depth budget : Nat) (progress : Option String) :
    Option (List α) × Array (List α) × Nat × Bool := Id.run do
  if !holds init then return (some [], #[[]], 0, true)
  let mut seen : Std.HashSet σ := (∅ : Std.HashSet σ).insert init
  let mut found : Array (List α) := #[[]]
  let mut frontier : Array (σ × List α) := #[(init, [])]
  let mut completed := 0
  for _ in [0:depth] do
    let mut next : Array (σ × List α) := #[]
    for (s, trace) in frontier do
      for a in actions do
        let t := step s a
        if !seen.contains t then
          seen := seen.insert t
          found := found.push (trace ++ [a])
          if !holds t then return (some (trace ++ [a]), found, completed, false)
          if seen.size > budget then return (none, found, completed, false)
          next := next.push (t, trace ++ [a])
    completed := completed + 1
    frontier := match progress with
      | some mark => dbgTrace s!"{mark} bounded {completed} {found.size}" fun _ => next
      | none => next
  return (none, found, completed, frontier.isEmpty)

def wander {σ α : Type} [BEq σ] [Hashable σ] (init : σ) (step : σ → α → σ) (actions : Array α)
    (holds : σ → Bool) (runs steps : Nat) : Option (List α) := Id.run do
  let mut gen := mkStdGen 0
  for _ in [0:runs] do
    let mut s := init
    let mut path : Array σ := #[init]
    let mut taken : Array α := #[]
    let mut place : Std.HashMap σ Nat := (∅ : Std.HashMap σ Nat).insert init 0
    for _ in [0:steps] do
      let (i, next) := randNat gen 0 (actions.size - 1)
      gen := next
      let some a := actions[i]? | break
      let t := step s a
      match place.get? t with
      | some k =>
        for u in path.extract (k + 1) path.size do
          place := place.erase u
        path := path.shrink (k + 1)
        taken := taken.shrink k
        s := path[k]?.getD t
      | none =>
        place := place.insert t path.size
        path := path.push t
        taken := taken.push a
        s := t
        if !holds t then return some taken.toList
  return none

def explore {σ α : Type} [BEq σ] [Hashable σ] (init : σ) (step : σ → α → σ) (actions : List α)
    (holds : σ → Bool) (depth budget : Nat) (progress : Option String) (runs steps : Nat) :
    Option (List α) × Nat × Nat × Nat × Nat :=
  let (violation, found, completed, whole) := walk init step actions holds depth budget progress
  if violation.isSome || whole then (violation, found.size, completed, 0, 0)
  else (wander init step actions.toArray holds runs steps, found.size, completed, runs, steps)

def traces {σ α : Type} [BEq σ] [Hashable σ] (init : σ) (step : σ → α → σ) (actions : List α)
    (depth budget : Nat) : List (List α) :=
  let found := (walk init step actions (fun _ => true) depth budget none).2.1.toList
  let before := found.filter (·.length < depth)
  [] :: (before.flatMap fun trace => actions.map (trace ++ [·])).take (budget + 1)

def report {α : Type} [Repr α] (mark id : String) : Option (List α) × Nat × Nat × Nat × Nat → String
  | (some trace, _, _, _, _) => s!"{mark} {id} falsified {reprStr trace}"
  | (none, states, completed, runs, steps) =>
    s!"{mark} {id} bounded {completed} {states} {runs} {steps}"

end FormalBounded
namespace FormalLasso

structure Graph (σ α : Type) where
  states : Array σ
  parent : Array (Option (Nat × α))
  edges : Array (Array (α × Nat))
  layers : Nat
  complete : Bool

def build {σ α : Type} [BEq σ] [Hashable σ] (inits : List σ) (step : σ → α → σ)
    (actions : List α) (depth budget : Nat) : Graph σ α := Id.run do
  let mut index : Std.HashMap σ Nat := ∅
  let mut states : Array σ := #[]
  let mut frontier : Array (Nat × σ) := #[]
  for s in inits do
    if !index.contains s then
      index := index.insert s states.size
      frontier := frontier.push (states.size, s)
      states := states.push s
  let mut parent : Array (Option (Nat × α)) := Array.replicate states.size none
  let mut edges : Array (Array (α × Nat)) := Array.replicate states.size #[]
  let mut layers := 0
  for _ in [0:depth] do
    let mut next : Array (Nat × σ) := #[]
    for (i, s) in frontier do
      for a in actions do
        let t := step s a
        match index.get? t with
        | some j => edges := edges.modify i (·.push (a, j))
        | none =>
          if states.size > budget then
            return { states, parent, edges, layers, complete := false }
          let j := states.size
          index := index.insert t j
          states := states.push t
          parent := parent.push (some (i, a))
          edges := (edges.modify i (·.push (a, j))).push #[]
          next := next.push (j, t)
    frontier := next
    layers := layers + 1
  return { states, parent, edges, layers, complete := frontier.isEmpty }

def reach {α : Type} (edges : Array (Array (α × Nat))) (allowed : Array Bool) (sources : List Nat) :
    Array (Option (Option (Nat × α))) × Array Nat := Id.run do
  let mut seen : Array (Option (Option (Nat × α))) := Array.replicate edges.size none
  let mut queue : Array Nat := #[]
  for s in sources do
    if allowed[s]! && seen[s]!.isNone then
      seen := seen.set! s (some none)
      queue := queue.push s
  let mut head := 0
  while head < queue.size do
    let i := queue[head]!
    head := head + 1
    for (a, j) in edges[i]! do
      if allowed[j]! && seen[j]!.isNone then
        seen := seen.set! j (some (some (i, a)))
        queue := queue.push j
  return (seen, queue)

def back {α : Type} (seen : Array (Option (Option (Nat × α)))) (i : Nat) : Nat × List α := Id.run do
  let mut acc : List α := []
  let mut j := i
  for _ in [0:seen.size] do
    match seen[j]? with
    | some (some (some (k, a))) =>
      acc := a :: acc
      j := k
    | _ => break
  return (j, acc)

def components {α : Type} (edges : Array (Array (α × Nat))) (allowed : Array Bool)
    (roots : Array Nat) :
    Array Nat := Id.run do
  let n := edges.size
  let mut index : Array Nat := Array.replicate n n
  let mut low : Array Nat := Array.replicate n n
  let mut onStack : Array Bool := Array.replicate n false
  let mut stack : Array Nat := #[]
  let mut comp : Array Nat := Array.replicate n n
  let mut counter := 0
  let mut count := 0
  for root in roots do
    if index[root]! != n then continue
    index := index.set! root counter
    low := low.set! root counter
    counter := counter + 1
    stack := stack.push root
    onStack := onStack.set! root true
    let mut calls : Array (Nat × Nat) := #[(root, 0)]
    while !calls.isEmpty do
      let (v, e) := calls.back!
      match edges[v]![e]? with
      | some (_, w) =>
        calls := calls.set! (calls.size - 1) (v, e + 1)
        if !allowed[w]! then continue
        if index[w]! == n then
          index := index.set! w counter
          low := low.set! w counter
          counter := counter + 1
          stack := stack.push w
          onStack := onStack.set! w true
          calls := calls.push (w, 0)
        else if onStack[w]! then
          low := low.set! v (min low[v]! index[w]!)
      | none =>
        calls := calls.pop
        if let some (u, _) := calls.back? then
          low := low.set! u (min low[u]! low[v]!)
        if low[v]! == index[v]! then
          let mut more := true
          while more do
            let w := stack.back!
            stack := stack.pop
            onStack := onStack.set! w false
            comp := comp.set! w count
            more := w != v
          count := count + 1
  return comp

def search {σ α : Type} [BEq σ] [Hashable σ] [BEq α] (init : σ) (step : σ → α → σ)
    (actions fair : List α) (start : Option (σ → Bool)) (goal : σ → Bool) (depth budget : Nat) :
    Option (List α × List α) × Bool × Nat × Nat := Id.run do
  if fair.any (! actions.contains ·) then return (none, false, 0, 0)
  let g := build [init] step actions depth budget
  let n := g.states.size
  let good := g.states.map (! goal ·)
  let sources := match start with
    | none => [0]
    | some p =>
      let starting := g.states.map p
      (List.range n).filter fun i => starting[i]! && good[i]!
  let (seen, order) := reach g.edges good sources
  let comp := components g.edges good order
  let hops : List (α → Bool) := if fair.isEmpty then [fun _ => true] else fair.map (· == ·)
  let mut fairComp : Array Bool := Array.replicate n true
  for takes in hops do
    let mut has : Array Bool := Array.replicate n false
    for v in order do
      for (b, w) in g.edges[v]! do
        if comp[w]! == comp[v]! && takes b then
          has := has.set! comp[v]! true
    fairComp := fairComp.zipWith (· && ·) has
  let some x := order.find? (fun i => fairComp[comp[i]!]!) | return (none, g.complete, g.layers, n)
  let (s, toLoop) := back seen x
  let inside := comp.map (· == comp[x]!)
  let mut cur := x
  let mut loop : List α := []
  for takes in hops do
    let (near, around) := reach g.edges inside [cur]
    let hop := around.findSome? fun u =>
      (g.edges[u]!.find? fun (b, w) => inside[w]! && takes b).map (u, ·)
    if let some (u, (a, w)) := hop then
      loop := loop ++ (back near u).2 ++ [a]
      cur := w
  let (near, _) := reach g.edges inside [cur]
  return (some ((back (g.parent.map some) s).2 ++ toLoop, loop ++ (back near x).2), g.complete,
    g.layers, n)

inductive Fairness (α : Type) where
  | again (group : α → Bool)
  | weak (group : α → Bool)
  | strong (group : α → Bool)

def Fairness.group {α : Type} : Fairness α → α → Bool
  | .again g | .weak g | .strong g => g

def Fairness.takes {α : Type} (need : Fairness α) (v w : Nat) (a : α) : Bool :=
  need.group a && match need with
    | .again _ => true
    | _ => w != v

def Fairness.moves {α : Type} (need : Fairness α) (edges : Array (Array (α × Nat))) (v : Nat) :
    Array (α × Nat) :=
  edges[v]!.filter fun (b, w) => need.takes v w b

def parts {α : Type} (edges : Array (Array (α × Nat))) (allowed : Array Bool)
    (roots : Array Nat) : Array Nat × Array (Array Nat) := Id.run do
  let comp := components edges allowed roots
  let mut parts : Array (Array Nat) := Array.replicate edges.size #[]
  for v in [0:edges.size] do
    if comp[v]! < edges.size then parts := parts.modify comp[v]! (·.push v)
  return (comp, parts)

def unmet {α : Type} (edges : Array (Array (α × Nat))) (needs : List (Fairness α))
    (part : Array Nat) (inside : Nat → Bool) : List (Fairness α × Nat) :=
  needs.zipIdx.filter fun (need, _) => !part.any fun v => (need.moves edges v).any (inside ·.2)

def fairLoop {α : Type} (edges : Array (Array (α × Nat))) (needs : List (Fairness α))
    (allowed : Array Bool) (roots : Array Nat) : Option (List α × Nat) := Id.run do
  let n := edges.size
  let mut allowed := allowed
  let mut roots := roots
  while !roots.isEmpty do
    let mut left : Array Nat := #[]
    let (comp, parts) := parts edges allowed roots
    for part in parts do
      let some x := part[0]? | continue
      let inside := fun w => comp[w]! == comp[x]!
      if !part.any (edges[·]!.any (inside ·.2)) then continue
      let unmet := unmet edges needs part inside
      let closed := unmet.any fun
        | (.again _, _) => true
        | (.weak g, _) => part.all fun v => !((Fairness.weak g).moves edges v).isEmpty
        | (.strong _, _) => false
      if closed then continue
      let opened := part.filter fun v => unmet.any fun
        | (.strong g, _) => !((Fairness.strong g).moves edges v).isEmpty
        | _ => false
      if !opened.isEmpty then
        left := left ++ part.filter (!opened.contains ·)
        continue
      let within := comp.map (· == comp[x]!)
      let mut cur := x
      let mut loop : List α := []
      for need in needs do
        let (near, around) := reach edges within [cur]
        let hop := around.findSome? fun u =>
          ((need.moves edges u).find? (inside ·.2)).map (u, ·)
        if let some (u, (a, w)) := hop then
          loop := loop ++ (back near u).2 ++ [a]
          cur := w
        else if let some u := around.find? fun u => (need.moves edges u).isEmpty then
          loop := loop ++ (back near u).2
          cur := u
      if loop.isEmpty then
        if let some (a, w) := edges[cur]!.find? (inside ·.2) then
          loop := [a]
          cur := w
      let (near, _) := reach edges within [cur]
      return some (loop ++ (back near x).2, x)
    allowed := left.foldl (fun (a : Array Bool) v => a.set! v true) (Array.replicate n false)
    roots := left
  return none

def waiting {σ α : Type} (g : Graph σ α) (start : Option (σ → Bool)) (goal : σ → Bool) :
    Array (Option (Option (Nat × α))) × Array Nat :=
  let sources := match start with
    | none => [0]
    | some p => (List.range g.states.size).filter fun i => g.states[i]?.any p
  reach g.edges (g.states.map (! goal ·)) sources

def searchFair {σ α : Type} [BEq σ] [Hashable σ] (init : σ) (step : σ → α → σ)
    (actions : List α) (every : Bool) (needs : List (Fairness α)) (start : Option (σ → Bool))
    (goal : σ → Bool) (depth budget : Nat) :
    Option (List α × List α) × Bool × Nat × Nat := Id.run do
  if !every then return (none, false, 0, 0)
  let g := build [init] step actions depth budget
  let whole := fun (out : Array (α × Nat)) => if out.size == actions.length then out else #[]
  let g := { g with edges := g.edges.map whole }
  let n := g.states.size
  let (seen, order) := waiting g start goal
  let some (loop, x) := fairLoop g.edges needs (seen.map (·.isSome)) order
    | return (none, g.complete, g.layers, n)
  let (s, toLoop) := back seen x
  return (some ((back (g.parent.map some) s).2 ++ toLoop, loop), g.complete, g.layers, n)

def answer {β : Type} (mark id : String) (found : β → String) :
    Option β × Bool × Nat × Nat → String
  | (some b, _, _, _) => s!"{mark} {id} {found b}"
  | (none, true, layers, states) => s!"{mark} {id} bounded {layers} {states}"
  | (none, false, _, _) => s!"{mark} {id} unsettled"

def report {α : Type} [Repr α] (mark id : String) :
    Option (List α × List α) × Bool × Nat × Nat → String :=
  answer mark id fun (pre, loop) => s!"lasso\x1f{reprStr pre}\x1f{reprStr loop}"

def stable {σ α : Type} [BEq σ] [Hashable σ] (inits : Option (List σ)) (step : σ → α → σ)
    (actions : List α) (goal : σ → Bool) (depth budget : Nat) :
    Option (σ × List α × List α) × Bool × Nat × Nat := Id.run do
  let some inits := inits | return (none, false, 0, 0)
  let g := build inits step actions depth budget
  let n := g.states.size
  let moving := g.edges.mapIdx fun i out => out.filter (·.2 != i)
  let comp := components moving (Array.replicate n true) (Array.range n)
  let broken := fun i => g.states[i]?.any (!goal ·) &&
    (moving[i]!.any (comp[·.2]! == comp[i]!) || (g.complete && moving[i]!.isEmpty))
  let some x := (List.range n).find? broken | return (none, g.complete, g.layers, n)
  let (root, toLoop) := back (g.parent.map some) x
  let inside := comp.map (· == comp[x]!)
  let (near, around) := reach moving inside [x]
  let closing := around.findSome? fun u => (moving[u]!.find? (·.2 == x)).map (u, ·.1)
  let loop := match closing with
    | some (u, a) => (back near u).2 ++ [a]
    | none => actions.take 1
  return (g.states[root]?.map (·, toLoop, loop), g.complete, g.layers, n)

def reportStable {σ α : Type} [Repr σ] [Repr α] (mark id : String) :
    Option (σ × List α × List α) × Bool × Nat × Nat → String :=
  answer mark id fun (s, pre, loop) =>
    s!"unstable\x1f{reprStr s}\x1f{reprStr pre}\x1f{reprStr loop}"

end FormalLasso

namespace FormalRank

def ranks {α : Type} (edges : Array (Array (α × Nat))) (needs : List (FormalLasso.Fairness α)) :
    Nat → Array Bool → Array Nat → Option (Array (List (Nat × Nat)))
  | 0, _, _ => none
  | fuel + 1, allowed, roots => Id.run do
    let n := edges.size
    let (comp, parts) := FormalLasso.parts edges allowed roots
    let mut found : Array (List (Nat × Nat)) := Array.replicate n []
    let mut nested : Array (Array Nat × Nat × Nat) := #[]
    let mut within : Array Bool := Array.replicate n false
    let mut closed : Array Nat := #[]
    for rank in [0:n] do
      let part := parts[rank]!
      let inside := fun w => comp[w]! == rank
      if !part.any (edges[·]!.any (inside ·.2)) then
        for v in part do found := found.set! v [(rank, 0)]
        continue
      let unmet := FormalLasso.unmet edges needs part inside
      let ready := fun (need : FormalLasso.Fairness α) v => !(need.moves edges v).isEmpty
      let helps := unmet.find? fun
        | (.again _, _) => true
        | (need, _) => part.all (ready need)
      if let some (_, k) := helps then
        for v in part do found := found.set! v [(rank, k)]
        continue
      let opens := unmet.find? fun
        | (.strong g, _) => part.any (ready (.strong g))
        | _ => false
      let some (need, k) := opens | return none
      nested := nested.push (part, rank, k)
      for v in part do
        if !ready need v then
          within := within.set! v true
          closed := closed.push v
    if nested.isEmpty then return some found
    let some inner := ranks edges needs fuel within closed | return none
    for (part, rank, k) in nested do
      for v in part do found := found.set! v ((rank, k) :: inner[v]!)
    return some found

def report {σ α : Type} [Repr σ] (mark id : String) (g : FormalLasso.Graph σ α)
    (needs : List (FormalLasso.Fairness α)) (start : Option (σ → Bool)) (goal : σ → Bool) :
    String :=
  let (seen, roots) := FormalLasso.waiting g start goal
  let found := if g.complete then
    ranks g.edges needs (needs.length + 1) (seen.map (·.isSome)) roots else none
  match found with
  | none => s!"{mark} {id} unranked"
  | some found =>
    let entries := g.states.toList.zipIdx.map fun (s, i) =>
      s!"({(repr s).pretty 1000000000}, {found[i]!}, {i}, {g.edges[i]!.toList.map (·.2)})"
    s!"{mark} {id} ranked\x1f" ++ "\x1f".intercalate entries

end FormalRank

namespace FormalAll

class All (α : Type) where
  size : Nat
  all : Unit → List α

instance : All Bool := ⟨2, fun _ => [false, true]⟩

instance {n : Nat} : All (Fin n) := ⟨n, fun _ => List.finRange n⟩

def tables {β : Type} (values : List β) : (n : Nat) → List (Vector β n)
  | 0 => [#v[]]
  | n + 1 => (tables values n).flatMap fun v => values.map v.push

instance {n : Nat} {β : Type} [All β] : All (Fin n → β) :=
  ⟨All.size β ^ n, fun _ => (tables (All.all ()) n).map fun v i => v[i]⟩

instance {n : Nat} {β : Type} [DecidableEq β] : DecidableEq (Fin n → β) := fun f g =>
  decidable_of_iff (∀ i, f i = g i) ⟨funext, fun h _ => h ▸ rfl⟩

instance {n : Nat} {β : Type} [Hashable β] : Hashable (Fin n → β) :=
  ⟨fun f => hash ((List.finRange n).map f)⟩

instance {n : Nat} {β : Type} [Repr β] : Repr (Fin n → β) :=
  ⟨fun f _ => repr ((List.finRange n).map f)⟩

def starts (α : Type) [All α] (initial : α → Bool) (budget : Nat) : Option (List α) :=
  if All.size α ≤ budget then some ((All.all ()).filter initial) else none

end FormalAll
namespace FormalReach

def graph {σ α : Type} [DecidableEq σ] [Hashable σ] (init : σ) (step : σ → α → σ)
    (actions : List α) (depth budget : Nat) : FormalLasso.Graph σ α :=
  @FormalLasso.build σ α instBEqOfDecidableEq _ [init] step actions depth budget

def search {σ α : Type} {stated meant : Prop} [DecidableEq σ] [Hashable σ] (_ : stated = meant)
    (init : σ) (step : σ → α → σ) (actions : List α) (every : Bool) (goal : σ → Bool)
    (depth budget : Nat) : Option (List α) × Bool × Nat × Nat :=
  let g := graph init step actions depth budget
  let found := g.states.findIdx? goal
  (found.map fun i => (FormalLasso.back (g.parent.map some) i).2, every && g.complete, g.layers,
    g.states.size)

def report {α : Type} [Repr α] (mark id : String) : Option (List α) × Bool × Nat × Nat → String
  | (some trace, _, _, _) => s!"{mark} {id} reached {reprStr trace}"
  | (none, settled, layers, states) => s!"{mark} {id} unreached {settled} {layers} {states}"

def idle {σ α : Type} [DecidableEq σ] [Hashable σ] (init : σ) (step : σ → α → σ)
    (actions : List α) (depth budget : Nat) : List α × Nat × Nat :=
  let g := graph init step actions depth budget
  (actions.filter fun a => g.states.all fun s => decide (step s a = s), g.layers, g.states.size)

def reportIdle {α : Type} [Repr α] (mark id : String) : List α × Nat × Nat → String
  | (still, layers, states) =>
    s!"{mark} {id} idle {layers} {states}" ++ String.join (still.map fun a => "\x1f" ++ reprStr a)

end FormalReach
