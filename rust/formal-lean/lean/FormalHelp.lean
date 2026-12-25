import FormalLearn
import FormalWalk

namespace FormalHelp
open Lean Meta Elab Term

/-- What the search can say about a state: the numbers at the parameter `t`, the conditions on a
helper `u`, and the numbers that belong to `u`. Each comes with its text over `s`, `t` and `u`. -/
structure Words (σ : Type) where
  numbers : List (String × (σ → Nat → Nat))
  atoms : List (String × (σ → Nat → Nat → Bool))
  own : List (String × (σ → Nat → Nat))
  phases : List (List (String × (σ → Nat → Bool)))
  fields : List (String × (σ → Nat → Nat))
  named : List (String × (σ → Nat → Bool))
  single : List (String × (σ → Nat))
  functions : List String
  labels : List String
  actions : List (String × List String)

private inductive Kind where
  | number
  | numbers
  | labels (names : List Name)

private def enumeration (type : Expr) : MetaM (Option (List Name)) := do
  let .const name _ := type | return none
  let some (.inductInfo info) := (← getEnv).find? name | return none
  if info.ctors.isEmpty then return none
  for ctor in info.ctors do
    let some (.ctorInfo c) := (← getEnv).find? ctor | return none
    unless c.numFields == 0 && c.numParams == 0 do return none
  return some info.ctors

private def kind (type : Expr) : MetaM (Option Kind) := do
  let type ← whnf type
  if type.isConstOf ``Nat then return some .number
  let .forallE _ dom ran _ := type | return none
  unless (← whnf dom).isConstOf ``Nat && !ran.hasLooseBVars do return none
  let ran ← whnf ran
  if ran.isConstOf ``Nat then return some .numbers
  return (← enumeration ran).map .labels

private def arguments (action : Name) : MetaM (List (String × List String)) := do
  let some (.inductInfo info) := (← getEnv).find? action | return []
  info.ctors.mapM fun ctor => do
    let types ← forallTelescope (← inferType (mkConst ctor)) fun args _ =>
      args.toList.mapM fun arg => do
        return toString (← ppExpr (← whnf (← inferType arg)))
    return (ctor.toString, types)

elab "formal_words " state:ident action:ident : term => do
  let name ← realizeGlobalConstNoOverload state
  let acting ← realizeGlobalConstNoOverload action
  let taken ← arguments acting
  let env ← getEnv
  unless isStructure env name do throwError "not a structure"
  let mut numbers ← `([("0", fun _ _ => 0)])
  let mut atoms ← `([])
  let mut own ← `([])
  let mut phases ← `([])
  let mut fields ← `([])
  let mut named ← `([])
  let mut single ← `([])
  let mut functions : List String := []
  let mut each : List (String × Ident) := []
  let mut labels : List String := []
  let mut plain : List (String × Ident × Bool) := []
  for field in getStructureFields env name do
    let projection := mkIdent (`_root_ ++ name ++ field)
    let text := s!"s.{field}"
    let .forallE _ _ body _ ← inferType (mkConst (name ++ field)) | continue
    if body.hasLooseBVars then continue
    let some kind ← kind body | continue
    match kind with
    | .number =>
      plain := plain ++ [(text, projection, false)]
      numbers ← `(($(quote text), fun s _ => $projection s) :: $numbers)
      single ← `(($(quote text), $projection) :: $single)
      atoms ← `(($(quote s!"u = {text}"), fun s _ u => $projection s == u) :: $atoms)
    | .numbers =>
      functions := functions ++ [field.toString]
      fields ← `(($(quote text), $projection) :: $fields)
      each := each ++ [(text, projection)]
      plain := plain ++ [(s!"{text} t", projection, true)]
      numbers ← `(($(quote s!"{text} t"), fun s t => $projection s t) :: $numbers)
      own ← `(($(quote s!"{text} u"), fun s u => $projection s u) :: $own)
    | .labels names =>
      functions := functions ++ [field.toString]
      labels := labels ++ [field.toString]
      let mut one ← `([])
      for label in names do
        let value := mkIdent (`_root_ ++ label)
        own ← `(($(quote s!"Temporal.bit ({text} u = {label})"),
          fun s u => match ($projection s u) with | $value => 1 | _ => 0) :: $own)
        one ← `(($(quote s!"{text} t = {label}"),
          fun s t => match ($projection s t) with | $value => true | _ => false) :: $one)
        atoms ← `(($(quote s!"{text} u = {label}"),
          fun s _ u => match ($projection s u) with | $value => true | _ => false) :: $atoms)
        if names.length > 2 then
          atoms ← `(($(quote s!"{text} u ≠ {label}"),
            fun s _ u => match ($projection s u) with | $value => false | _ => true) :: $atoms)
      phases ← `($one :: $phases)
  for (text, projection) in each do
    for (other, value, taken) in plain do
      let right ← if taken then `($value s t) else `($value s)
      atoms ← `(($(quote s!"{text} u = {other}"),
        fun s t u => $projection s u == $right) :: $atoms)
  for (predicate, info) in env.constants.map₂.toList do
    unless predicate.getPrefix == name.getPrefix && info.levelParams.isEmpty do continue
    let .forallE _ (.const taken _) (.forallE _ dom (.sort .zero) _) _ := info.type | continue
    unless taken == name && (← whnf dom).isConstOf ``Nat do continue
    let decided ← withLocalDeclD `s (mkConst name) fun s => withLocalDeclD `u dom fun u => do
      let holds := mkApp2 (mkConst predicate) s u
      return (← synthInstance? (mkApp (mkConst ``Decidable) holds)).isSome
    unless decided do continue
    let holds := mkIdent (`_root_ ++ predicate)
    named ← `(($(quote s!"{predicate} s u"), fun s u => decide ($holds s u)) :: $named)
  atoms ← `(("u = t", fun _ t u => t == u) :: $atoms)
  elabTerm (← `((Words.mk $numbers $atoms $own $phases $fields $named $single $(quote functions)
    $(quote labels) $(quote taken) : Words $state))) none

/-- A number of a measure, and whether it belongs to the helper. -/
structure Part where
  text : String
  own : Bool
  deriving ToJson

/-- A fact about each state. One that names a thread for each number from `low` says so. -/
structure Held where
  fact : String
  low : Option String
  deriving ToJson

structure Found where
  helper : List String
  node : Option String
  measure : List Part
  held : List Held
  deriving ToJson

/-- A fair run on which `thread` waits for good: `lead` ends where it waits, `before` leads to the
loop, and `loop` repeats. For each thread, `turns` names a place of the loop where it acts, or where
it cannot act (`true`). -/
structure Stuck where
  thread : Nat
  lead : List String
  before : List String
  loop : List String
  turns : List (Nat × Bool)
  deriving ToJson

/-- The numbers of a measure that a spec states, the first one counting most. -/
class Measured (β : Type) where
  numbers : β → List Nat

instance : Measured Nat := ⟨fun n => [n]⟩

instance {β : Type} [Measured β] : Measured (Nat × β) :=
  ⟨fun (n, rest) => n :: Measured.numbers rest⟩

/-- What a proof must know about the text of a stated measure: each sum over the threads, as its
function and its last thread, and the definitions of the spec that the measure uses. -/
structure Terms where
  sums : List (String × String)
  uses : List String
  deriving ToJson

private partial def used (space : Name) (seen : List Name) (name : Name) : MetaM (List Name) := do
  let some (.defnInfo info) := (← getEnv).find? name | return seen
  info.value.getUsedConstants.toList.foldlM (init := seen) fun seen other => do
    let some (.defnInfo definition) := (← getEnv).find? other | return seen
    if !space.isPrefixOf other || other.isInternalDetail || seen.contains other then return seen
    if ← isProp definition.type then return seen
    if ← forallTelescope definition.type fun _ result => return result.isSort then return seen
    used space (seen ++ [other]) other

/-- The `Terms` of the measure `name`, over the state `s` and the waiting thread `t`. -/
elab "formal_terms " name:ident space:ident : term => do
  let name ← realizeGlobalConstNoOverload name
  let some (.defnInfo info) := (← getEnv).find? name | throwError "not a definition"
  let .lam _ thread (.lam _ state body _) _ := info.value | throwError "not a measure"
  let sums ← withLocalDeclD `t thread fun t => withLocalDeclD `s state fun s => do
    let body := body.instantiateRev #[t, s]
    let sums ← IO.mkRef ([] : List (String × String))
    Meta.forEachExpr body fun e => do
      unless e.isAppOfArity `Temporal.total 2 do return
      let shown := fun (e : Expr) => withOptions (·.setBool `pp.fullNames true) do
        return (toString (← ppExpr e)).replace "\n" " "
      let sum := (← shown (e.getArg! 0), ← shown (e.getArg! 1))
      sums.modify fun all => if all.contains sum then all else all ++ [sum]
    sums.get
  let uses ← used space.getId [] name
  elabTerm (← `((Terms.mk $(quote sums) $(quote (uses.map toString)) : Terms))) none

/-- A measure that a spec states for a waiting thread, with who helps it. The texts are the
terms for a proof, over the state `s` and the threads `t` and `u`. When the spec states no helper,
each thread that can move helps. -/
structure Stated (σ : Type) where
  text : String
  terms : Terms
  numbers : Nat → σ → List Nat
  helper : Option (String × (Nat → σ → Nat → Bool))

/-- A state of the small instance where a stated measure does not prove that `thread` is served.
`action` leads to `next`, and the measure goes from `before` to `after`. -/
structure Breaks where
  condition : String
  thread : Nat
  state : String
  action : Option String
  next : Option String
  before : List Nat
  after : List Nat
  deriving ToJson

structure Answer where
  found : List Found
  facts : List String
  stuck : Option Stuck
  breaks : Option Breaks
  waits : Option String
  fixed : List String
  functions : List String
  labels : List String
  actions : List (String × List String)
  numbers : List String
  phases : List (List String)
  terms : Option Terms
  whole : Bool
  deriving ToJson

private def lowers : List (Nat × Nat) → Bool
  | [] => false
  | (b, a) :: rest => a < b || (a == b && lowers rest)

private def raises : List (Nat × Nat) → Bool
  | [] => false
  | (b, a) :: rest => b < a || (a == b && raises rest)

/-- Why a helper exists in each of `states`: the node that a field names is one of the `n` threads,
or a thread like the helper stands at each number from `s.a`, the helper's own, below another. -/
private def heldFacts {σ : Type} (words : Words σ) (n : Nat) (sizes : List (String × (σ → Nat)))
    (states : List σ) (helper : List String) : List Held :=
  let us := List.range n
  let inside := words.single.flatMap fun (low, a) => (sizes.take 1).filterMap fun (high, _) =>
    if helper.contains s!"u = {low}" && states.all (a · < n) then
      some ⟨s!"{high} = 0 ∨ {low} < {high}", none⟩
    else none
  inside ++ words.own.flatMap fun (own, f) => words.single.flatMap fun (low, a) =>
    let rest := helper.filter (· != s!"{own} = {low}")
    let conditions := words.atoms.filter fun (text, _) => rest.contains text
    let together := " ∧ ".intercalate rest
    if rest.length == helper.length || rest.isEmpty then [] else
    words.single.filterMap fun (high, b) =>
      let stands := fun s k => us.any fun u => f s u == k && conditions.all fun (_, g) => g s 0 u
      if high != low && states.any (fun s => a s < b s) && states.all fun s =>
          (List.range (b s)).all fun k => k < a s || stands s k then
        some ⟨s!"∀ k : Nat, {low} ≤ k → k < {high} → ∃ u, {together} ∧ {own} = k", some low⟩
      else none

/-- What holds in each of `states` about the threads that a predicate of the spec names: some thread
is one of them, and the places below it, or above it, all hold the same value. -/
private def placed {σ : Type} (words : Words σ) (n : Nat) (sizes : List (String × (σ → Nat)))
    (states : List σ) : List String :=
  let us := List.range n
  (sizes.take 1).flatMap fun (size, _) => words.named.flatMap fun (text, holds) =>
    let equal := fun (side : String) (value : String) (x : String)
        (same : σ → Nat → Nat → Bool) =>
      if states.all fun s => us.all fun u => !holds s u || us.all (same s u) then
        some s!"∀ u v : Nat, {side} → u < {size} → {text} → {x} v = {x} {value}"
      else none
    let some_ := s!"{size} = 0 ∨ ∃ u, u < {size} ∧ {text}"
    if states.any fun s => !us.any (holds s) then [] else
    some_ :: words.fields.flatMap fun (x, f) =>
      [equal "v < u" "0" x fun s u v => u ≤ v || f s v == f s 0,
        equal s!"u < v → v < {size}" "u" x fun s u v => v ≤ u || f s v == f s u].filterMap id

private structure Keyed (σ : Type) where
  key : List (List Nat)
  text : String
  state : σ

private instance {σ : Type} : BEq (Keyed σ) := ⟨fun a b => a.key == b.key && a.text == b.text⟩

private instance {σ : Type} : Hashable (Keyed σ) := ⟨fun a => hash (a.key, a.text)⟩

/-- The phases that a waiting thread passes through before its goal, when it leaves the first ones:
their text over `s` and `t`, and whether a thread is in one of them. They are the values of one
field, the one whose values hold in the fewest states. -/
private def widened {σ α : Type} (words : Words σ) (n : Nat)
    (graphs : List (FormalLasso.Graph (Keyed σ) α)) (p q : Nat → σ → Bool) :
    Option (String × (Nat → σ → Bool)) :=
  let us := List.range n
  let waits : List (σ × σ × Nat) := graphs.flatMap fun g =>
    (g.states.toList.zipIdx).flatMap fun (s, i) =>
      (g.edges[i]?.getD #[]).toList.flatMap fun (_, j) => (g.states[j]?).elim [] fun after =>
        (us.filter fun t => !q t s.state && !q t after.state).map (s.state, after.state, ·)
  if !waits.any fun (s, after, t) => p t s && !p t after then none else
  let found := words.phases.filterMap fun phases =>
    let first := phases.map fun (_, f) => waits.any fun (s, _, t) => p t s && f s t
    let within := fun (seen : List Bool) (s : σ) t =>
      (phases.zip seen).any fun ((_, f), known) => known && f s t
    let wider := fun (seen : List Bool) =>
      let later := waits.filter fun (s, _, t) => within seen s t
      (phases.zip seen).map fun ((_, f), known) =>
        known || later.any fun (_, after, t) => f after t
    let seen := phases.foldl (fun seen _ => wider seen) first
    if seen.all (·) then none else
      let names := (phases.zip seen).filterMap fun ((text, _), known) =>
        if known then some text else none
      let size := (graphs.flatMap (·.states.toList)).foldl (init := 0) fun size s =>
        size + (us.filter fun t => !q t s.state && within seen s.state t).length
      some (size, " ∨ ".intercalate names, fun t s => within seen s t)
  (found.foldl (init := none) fun (best : Option (Nat × String × (Nat → σ → Bool))) one =>
    if best.any (·.1 ≤ one.1) then best else some one).map (·.2)

private def stuck {σ α : Type} [Repr α] (n : Nat) (group : Nat → α → Bool)
    (p q : Nat → σ → Bool) (g : FormalLasso.Graph (Keyed σ) α) : Option Stuck :=
  let us := List.range n
  let needs := us.map fun u => FormalLasso.Fairness.weak (group u)
  us.findSome? fun t => do
    let waits := fun (s : Keyed σ) => p t s.state && !q t s.state
    let (seen, order) := FormalLasso.waiting g (some waits) (q t ·.state)
    let (loop, x) ← FormalLasso.fairLoop g.edges needs (seen.map (·.isSome)) order
    let (s, before) := FormalLasso.back seen x
    let (_, lead) := FormalLasso.back (g.parent.map some) s
    let taken := fun i a => ((g.edges[i]?.getD #[]).find? (reprStr ·.1 == reprStr a)).elim i (·.2)
    let (places, _) := loop.foldl (fun ((places, i) : List (Nat × α) × Nat) a =>
      (places ++ [(i, a)], taken i a)) ([], x)
    let turns ← us.mapM fun u => places.zipIdx.findSome? fun ((i, a), k) =>
      if (needs[u]?.map (·.moves g.edges i)).all (·.isEmpty) then some (k, true)
      else if group u a && taken i a != i then some (k, false) else none
    return ⟨t, lead.map reprStr, before.map reprStr, loop.map reprStr, turns⟩

private def shown {α : Type} [Repr α] (a : α) : String := (repr a).pretty 1000000000

/-- The first state of `g` where `stated` does not prove that each of the `n` threads is served. A
state of `g` can stand for others, so each step is taken again from the state itself. -/
private def breaking {σ α : Type} [Repr σ] [Repr α] (step : σ → α → σ) (n : Nat)
    (group : Nat → α → Bool) (p q : Nat → σ → Bool) (stated : Stated σ)
    (g : FormalLasso.Graph (Keyed σ) α) : Option Breaks := Id.run do
  let us := List.range n
  for (s, i) in g.states.toList.zipIdx do
    let edges := (g.edges[i]?.getD #[]).toList
    if edges.isEmpty then continue
    let text := shown s.state
    let moves := edges.filterMap fun (a, _) =>
      let next := step s.state a
      if shown next == text then none else some (a, next)
    let able := fun u => moves.any fun (a, _) => group u a
    for t in us do
      if !p t s.state || q t s.state then continue
      let before := stated.numbers t s.state
      let breaks := fun (condition : String) =>
        (⟨condition, t, text, none, none, before, []⟩ : Breaks)
      let helps := us.filter fun u => (stated.helper.map (·.2 t s.state u)).getD (able u)
      if helps.isEmpty then return some (breaks "no thread helps")
      if helps.any (!able ·) then return some (breaks "a helper cannot move")
      for (a, next) in moves do
        if q t next then continue
        let after := stated.numbers t next
        let on := fun (condition : String) => some { breaks condition with
          action := some (shown a), next := some (shown next), after }
        if !p t next then return on "the wait ends before the goal"
        let values := before.zip after
        if lowers values then continue
        if raises values then return on "the measure rises"
        if stated.helper.isNone || helps.any (group · a) then return on "the measure stays"
        let still := (stated.helper.map (·.2 t next)).getD fun _ => true
        if !helps.all still then return on "a helper changes"
  return none

/-- The pairs of a helper and a measure that meet each condition of `Temporal.leadsTo_of_helper` on
at most `most` states of an instance with `n` threads, the shortest measures first. -/
def search {σ α : Type} [Repr σ] [Repr α] (words : Words σ) (n : Nat) (start : Nat → σ)
    (step : σ → α → σ) (actions : List α) (group : Nat → α → Bool) (p q : Nat → σ → Bool)
    (most : Nat) (stated : Option (Stated σ) := none) : Answer := Id.run do
  let us := List.range n
  let key := fun (s : σ) =>
    (words.numbers.map fun (_, f) => us.map (f s)) ++
      (words.atoms.map fun (_, f) => us.flatMap fun t => us.map fun u => if f s t u then 1 else 0)
  let graph := fun (text : σ → String) =>
    let keep := fun s => (⟨key s, text s, s⟩ : Keyed σ)
    let next := fun (s : Keyed σ) a => keep (step s.state a)
    let g := FormalLasso.build [keep (start n)] next actions most most
    let whole := fun (out : Array (α × Nat)) => if out.size == actions.length then out else #[]
    { g with edges := g.edges.map whole }
  let merged := graph fun _ => ""
  let full := stated.map fun _ => graph shown
  let g := (full.filter (·.complete)).getD merged
  let graphs := if full.any (!·.complete) then full.toList ++ [merged] else [g]
  let reached := g.states.toList.map (·.state)
  let wide := widened words n graphs p q
  let caught := graphs.findSome? (stuck n group p q)
  let p := (wide.map (·.2)).getD p
  let waits := fun s => us.filter fun t => p t s && !q t s
  let states : List (Nat × σ × Nat) := (reached.zipIdx).flatMap fun (s, i) =>
    if (g.edges[i]?.getD #[]).isEmpty then [] else (waits s).map (i, s, ·)
  let moves : List (Nat × Nat × σ) := (reached.zipIdx).flatMap fun (s, i) =>
    if (waits s).isEmpty then [] else
    (g.edges[i]?.getD #[]).toList.flatMap fun (a, j) =>
      if j == i then [] else
      let owners := us.filter (group · a)
      ((g.states[j]?).elim [] fun after =>
        (if owners.isEmpty then [n] else owners).map (i, ·, after.state))
  let sizes := words.single.filter fun ((_, f) : String × (σ → Nat)) =>
    f (start (n + 2)) == n + 2 && reached.all (f · == n)
  let answer := fun found =>
    ⟨found, placed words n sizes reached, none, none, wide.map (·.1), sizes.map (·.1),
      words.functions, words.labels, words.actions, words.single.map (·.1),
      words.phases.reverse.map (·.reverse.map (·.1)), stated.map (·.terms),
      (full.getD merged).complete⟩
  let waiting := fun (g : FormalLasso.Graph (Keyed σ) α) =>
    g.states.any fun s => !(waits s.state).isEmpty
  if !graphs.any waiting then return answer []
  if let some stated := stated then
    if let some breaks := graphs.findSome? (breaking step n group p q stated) then
      return { answer [] with stuck := caught, breaks := some breaks }
    let count := (stated.numbers 0 (start n)).length
    let parts := (List.range count).map fun at_ =>
      let rest := "".intercalate (List.replicate at_ ".2")
      ⟨s!"({stated.text}){rest}{if at_ + 1 == count then "" else ".1"}", false⟩
    let found := ⟨(stated.helper.map (·.1)).toList, none, parts, []⟩
    return { answer [found] with stuck := caught }
  if let some found := caught then
    return { answer [] with stuck := some found }
  if states.isEmpty then return answer []
  let can := moves.foldl (fun (can : Std.HashSet (Nat × Nat)) (i, u, _) => can.insert (i, u)) {}
  let steps : List (σ × Nat × Nat × σ) := moves.flatMap fun (i, u, after) =>
    (reached[i]?).elim [] fun s => ((waits s).filter (!q · after)).map (s, ·, u, after)
  if steps.any fun (_, t, _, after) => !p t after then return answer []
  let both := fun ((x, f) : String × (σ → Nat → Nat → Bool)) (y, g) =>
    ([x, y], fun s t u => f s t u && g s t u)
  let alone := fun ((text, f) : String × (σ → Nat → Nat → Bool)) => ([text], f)
  let pairs := fun (atoms : List (String × (σ → Nat → Nat → Bool))) =>
    (atoms.zipIdx).flatMap fun (one, i) => (atoms.drop (i + 1)).map (both one)
  let named := words.named.map fun (text, f) => (text, fun (s : σ) (_ : Nat) u => f s u)
  let conditions := words.atoms.map alone ++ pairs words.atoms ++ named.map alone ++
    named.flatMap (fun one => words.atoms.map (both one)) ++ pairs named
  let mut helpers : List (List String × (σ → Nat → Nat → Bool)) := []
  let mut tables : Std.HashSet (List (List Bool)) := {}
  for (text, f) in conditions do
    if states.any fun (i, s, t) =>
      let table := us.map (f s t)
      !table.contains true || us.any fun u => f s t u && !can.contains (i, u) then continue
    let table := states.map fun (_, s, t) => us.map (f s t)
    if tables.contains table then continue
    tables := tables.insert table
    helpers := helpers ++ [(text, f)]
  let ring := fun (x y size : String) => s!"if {x} ≤ {y} then {y} - {x} else {y} + {size} - {x}"
  let apart := fun (x y size : Nat) => if x ≤ y then y - x else y + size - x
  let around := (sizes.take 1).flatMap fun (size, g) => words.single.filterMap fun (x, f) =>
    if x == size || reached.any (fun s => g s ≤ f s) then none
    else some (ring x "t" size, fun (s : σ) t => apart (f s) t (g s))
  let between : List (String × (σ → Nat → Nat → Nat)) := (sizes.take 1).flatMap fun (size, g) =>
    (ring "u" "t" size, fun (s : σ) t u => apart u t (g s)) ::
      words.fields.filterMap fun (x, f) =>
        if reached.any fun s => us.any fun u => g s ≤ f s u then none
        else some (ring s!"{x} u" s!"{x} t" size,
          fun (s : σ) t u => apart (f s u) (f s t) (g s))
  let differences := words.numbers.flatMap fun (x, f) => words.numbers.filterMap fun (y, g) =>
    if x == y || x == "0" then none
    else some (if y == "0" then x else s!"{x} - {y}", fun (s : σ) t => f s t - g s t)
  let free := (words.atoms.filter fun (text, _) =>
    text != "u = t" && !(text.splitOn " ").contains "t")
  let bits := free.flatMap fun (text, f) =>
    [(s!"Temporal.bit (¬ ∃ u, {text})", fun (s : σ) t => if us.any (f s t) then 0 else 1),
      (s!"Temporal.bit (∃ u, {text})", fun (s : σ) t => if us.any (f s t) then 1 else 0)]
  let part (own : Bool) (one : String × (σ → Nat → Nat)) : Part × List (Nat × Nat) :=
    (⟨one.1, own⟩, steps.map fun ((s, t, _, next) : σ × Nat × Nat × σ) =>
      (one.2 s t, one.2 next t))
  let merged := fun (parts : List (Part × List (Nat × Nat))) (one : Part × List (Nat × Nat)) =>
    if one.2.all (fun (b, a) => b == a) || parts.any (·.2 == one.2) then parts else parts ++ [one]
  let plain := ((differences ++ around ++ bits).map (part false)).foldl merged []
  let good := fun (f : σ → Nat → Nat → Bool) (values : List (List (Nat × Nat))) =>
    (steps.zip values).all fun ((s, t, thread, next), v) => lowers v ||
      !(thread < n && f s t thread) && us.all fun u => !f s t u || f next t u
  let guess := fun (helper : List String) (measure : List Part) =>
    let node := words.single.findSome? fun ((text, _) : String × (σ → Nat)) =>
      if helper.contains s!"u = {text}" then some text else none
    (⟨helper, node, measure, heldFacts words n sizes reached helper⟩ : Found)
  let none_ := steps.map fun _ => ([] : List (Nat × Nat))
  let mut out := helpers.filterMap fun ((text, f) : List String × (σ → Nat → Nat → Bool)) =>
    if good f none_ then some (guess text [⟨"0", false⟩]) else none
  let mut levels := helpers.map fun ((text, f) : List String × (σ → Nat → Nat → Bool)) =>
    let single := states.all fun (_, s, t) => (us.filter (f s t)).length == 1
    let mine := words.own.map fun ((x, g) : String × (σ → Nat → Nat)) =>
      (x, fun (s : σ) (_ : Nat) u => g s u)
    let own : List (Part × List (Nat × Nat)) := (mine ++ between).map
      fun ((x, g) : String × (σ → Nat → Nat → Nat)) => part true
        (x, fun s t => us.foldl (fun out u => if f s t u then out + g s t u else out) 0)
    let parts : List (Part × List (Nat × Nat)) :=
      if text == ["u = t"] then plain.foldl merged (own.foldl merged [])
      else (if single then own else []).foldl merged plain
    (text, f, parts, [(([] : List Part), none_)])
  for _ in [0:3] do
    unless out.isEmpty do return answer out
    let mut nexts := []
    for (helper, f, parts, level) in levels do
      let mut next := []
      for (names, values) in level do
        for (one, own) in parts do
          if names.any (·.text == one.text) then continue
          let longer := values.zipWith (fun v w => v ++ [w]) own
          if longer.any raises then continue
          if (longer.zip values).all fun (l, v) => lowers l == lowers v then continue
          next := next ++ [(names ++ [one], longer)]
          if good f longer then out := out ++ [guess helper (names ++ [one])]
      nexts := nexts ++ [(helper, f, parts, next)]
    levels := nexts
  return answer out

def report (mark id : String) (answer : Answer) : String :=
  s!"{mark} {id} {(toJson answer).compress}"

end FormalHelp
