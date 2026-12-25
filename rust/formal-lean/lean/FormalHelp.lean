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
  single : List (String × (σ → Nat))
  functions : List String
  labels : List String
  starters : List String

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

private def starters (action : Name) : MetaM (List String) := do
  let some (.inductInfo info) := (← getEnv).find? action | return []
  info.ctors.filterMapM fun ctor => do
    let .forallE _ dom ran _ ← inferType (mkConst ctor) | return none
    return if !ran.isForall && (← whnf dom).isConstOf ``Nat then some ctor.toString else none

elab "formal_words " state:ident action:ident : term => do
  let name ← realizeGlobalConstNoOverload state
  let started ← starters (← realizeGlobalConstNoOverload action)
  let env ← getEnv
  unless isStructure env name do throwError "not a structure"
  let mut numbers ← `([("0", fun _ _ => 0)])
  let mut atoms ← `([("u = t", fun _ t u => t == u)])
  let mut own ← `([])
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
      each := each ++ [(text, projection)]
      plain := plain ++ [(s!"{text} t", projection, true)]
      numbers ← `(($(quote s!"{text} t"), fun s t => $projection s t) :: $numbers)
      own ← `(($(quote s!"{text} u"), fun s u => $projection s u) :: $own)
    | .labels names =>
      functions := functions ++ [field.toString]
      labels := labels ++ [field.toString]
      for label in names do
        let value := mkIdent (`_root_ ++ label)
        own ← `(($(quote s!"Temporal.bit ({text} u = {label})"),
          fun s u => match ($projection s u) with | $value => 1 | _ => 0) :: $own)
        atoms ← `(($(quote s!"{text} u = {label}"),
          fun s _ u => match ($projection s u) with | $value => true | _ => false) :: $atoms)
        if names.length > 2 then
          atoms ← `(($(quote s!"{text} u ≠ {label}"),
            fun s _ u => match ($projection s u) with | $value => false | _ => true) :: $atoms)
  for (text, projection) in each do
    for (other, value, taken) in plain do
      let right ← if taken then `($value s t) else `($value s)
      atoms ← `(($(quote s!"{text} u = {other}"),
        fun s t u => $projection s u == $right) :: $atoms)
  elabTerm (← `((Words.mk $numbers $atoms $own $single $(quote functions) $(quote labels)
    $(quote started) : Words $state))) none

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

/-- A fair run on which `thread` waits for good: the actions before the loop, and the loop. For each
thread, `turns` names a place of the loop where it acts, or where it cannot act (`true`). -/
structure Stuck where
  thread : Nat
  before : String
  first : String
  rest : String
  length : Nat
  turns : List (Nat × Bool)
  deriving ToJson

structure Answer where
  found : List Found
  stuck : Option Stuck
  fixed : List String
  functions : List String
  labels : List String
  starters : List String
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

private structure Keyed (σ : Type) where
  key : List (List Nat)
  state : σ

private instance {σ : Type} : BEq (Keyed σ) := ⟨fun a b => a.key == b.key⟩

private instance {σ : Type} : Hashable (Keyed σ) := ⟨fun a => hash a.key⟩

private def stuck {σ α : Type} [Repr α] (key : σ → List (List Nat)) (n : Nat) (start : σ)
    (step : σ → α → σ) (actions : List α) (group : Nat → α → Bool) (p q : Nat → σ → Bool)
    (most : Nat) : Option Stuck :=
  let us := List.range n
  let keep := fun s => (⟨key s, s⟩ : Keyed σ)
  let next := fun (s : Keyed σ) a => keep (step s.state a)
  us.findSome? fun t => do
    let (before, loop) ← (FormalLasso.searchFair (keep start) next actions true
      (us.map fun u => .weak (group u)) (some fun s => p t s.state)
      (fun s => q t s.state || !p t s.state) most most).1
    let first :: rest := loop | none
    let (places, _) := loop.foldl (fun ((places, s) : List (Keyed σ × α) × Keyed σ) a =>
      (places ++ [(s, a)], next s a)) ([], before.foldl next (keep start))
    let turns ← us.mapM fun u => places.zipIdx.findSome? fun ((s, a), k) =>
      if actions.all fun b => !group u b || next s b == s then some (k, true)
      else if group u a && next s a != s then some (k, false) else none
    return ⟨t, reprStr before, reprStr first, reprStr rest, loop.length, turns⟩

/-- The pairs of a helper and a measure that meet each condition of `Temporal.leadsTo_of_helper` on
at most `most` states of an instance with `n` threads, the shortest measures first. -/
def search {σ α : Type} [Repr α] (words : Words σ) (n : Nat) (start : Nat → σ) (step : σ → α → σ)
    (actions : List α) (group : Nat → α → Bool) (p q : Nat → σ → Bool) (most : Nat) :
    Answer := Id.run do
  let us := List.range n
  let listed := actions
  let actions := actions.flatMap fun a =>
    match us.filter (group · a) with
    | [] => [(n, a)]
    | owners => owners.map (·, a)
  let key := fun (s : σ) =>
    (words.numbers.map fun (_, f) => us.map (f s)) ++
      (words.atoms.map fun (_, f) => us.flatMap fun t => us.map fun u => if f s t u then 1 else 0)
  let mut seen : Std.HashMap (List (List Nat)) Nat := {}
  let mut all : Array σ := #[start n]
  seen := seen.insert (key (start n)) 0
  let mut moves : Array (Nat × Nat × σ) := #[]
  let mut at_ := 0
  while at_ < all.size && all.size < most do
    let some s := all[at_]? | break
    for (u, a) in actions do
      let next := step s a
      let k := key next
      if k == key s then continue
      if us.any fun t => p t s && !q t s then moves := moves.push (at_, u, next)
      unless seen.contains k do
        seen := seen.insert k all.size
        all := all.push next
    at_ := at_ + 1
  let reached := all.toList
  let sizes := words.single.filter fun ((_, f) : String × (σ → Nat)) =>
    f (start (n + 2)) == n + 2 && reached.all (f · == n)
  let answer := fun found =>
    ⟨found, none, sizes.map (·.1), words.functions, words.labels, words.starters⟩
  let states : List (Nat × σ × Nat) := (List.range at_).flatMap fun i =>
    (all[i]?).elim [] fun s => (us.filter fun t => p t s && !q t s).map (i, s, ·)
  if states.isEmpty then return answer []
  if let some found := stuck key n (start n) step listed group p q most then
    return { answer [] with stuck := some found }
  let can := moves.foldl (fun (can : Std.HashSet (Nat × Nat)) (i, u, _) => can.insert (i, u)) {}
  let steps : List (σ × Nat × Nat × σ) := moves.toList.flatMap fun (i, u, next) =>
    (all[i]?).elim [] fun s =>
      (us.filter fun t => p t s && !q t s && !q t next).map (s, ·, u, next)
  if steps.any fun (_, t, _, next) => !p t next then return answer []
  let singles := words.atoms.map fun (text, f) => ([text], f)
  let pairs := (words.atoms.zipIdx).flatMap fun ((x, f), i) =>
    (words.atoms.drop (i + 1)).map fun (y, g) => ([x, y], fun s t u => f s t u && g s t u)
  let mut helpers : List (List String × (σ → Nat → Nat → Bool)) := []
  let mut tables : Std.HashSet (List (List Bool)) := {}
  for (text, f) in singles ++ pairs do
    if states.any fun (i, s, t) =>
      let table := us.map (f s t)
      !table.contains true || us.any fun u => f s t u && !can.contains (i, u) then continue
    let table := states.map fun (_, s, t) => us.map (f s t)
    if tables.contains table then continue
    tables := tables.insert table
    helpers := helpers ++ [(text, f)]
  let around := (sizes.take 1).flatMap fun (size, g) => words.single.filterMap fun (x, f) =>
    if x == size || reached.any (fun s => g s ≤ f s) then none
    else some (s!"if {x} ≤ t then t - {x} else t + {size} - {x}",
      fun (s : σ) t => if f s ≤ t then t - f s else t + g s - f s)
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
    let own : List (Part × List (Nat × Nat)) := words.own.map
      fun ((x, g) : String × (σ → Nat → Nat)) => part true
        (x, fun s t => us.foldl (fun out u => if f s t u then out + g s u else out) 0)
    let parts : List (Part × List (Nat × Nat)) := (if single then own else []).foldl merged plain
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
