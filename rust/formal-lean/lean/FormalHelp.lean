import FormalLearn

namespace FormalHelp
open Lean Meta Elab Term

/-- What the search can say about a state: the numbers at the parameter `t`, the conditions on a
helper `u`, and the numbers that belong to `u`. Each comes with its text over `s`, `t` and `u`. -/
structure Words (σ : Type) where
  numbers : List (String × (σ → Nat → Nat))
  atoms : List (String × (σ → Nat → Nat → Bool))
  own : List (String × (σ → Nat → Nat))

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

elab "formal_words " state:ident : term => do
  let name ← realizeGlobalConstNoOverload state
  let env ← getEnv
  unless isStructure env name do throwError "not a structure"
  let mut numbers ← `([("0", fun _ _ => 0)])
  let mut atoms ← `([("u = t", fun _ t u => t == u)])
  let mut own ← `([])
  let mut plain : List (String × Ident × Bool) := []
  for field in getStructureFields env name do
    let projection := mkIdent (`_root_ ++ name ++ field)
    let text := s!"s.{field}"
    let type ← inferType (mkConst (name ++ field))
    let some kind ← forallTelescope type fun _ _ => do
      let .forallE _ _ body _ := type | return none
      if body.hasLooseBVars then return none
      kind body | continue
    match kind with
    | .number =>
      plain := plain ++ [(text, projection, false)]
      numbers ← `(($(quote text), fun s _ => $projection s) :: $numbers)
    | .numbers =>
      plain := plain ++ [(s!"{text} t", projection, true)]
      numbers ← `(($(quote s!"{text} t"), fun s t => $projection s t) :: $numbers)
      own ← `(($(quote s!"{text} u"), fun s u => $projection s u) :: $own)
    | .labels names =>
      for label in names do
        let value := mkIdent (`_root_ ++ label)
        atoms ← `(($(quote s!"{text} u = {label}"),
          fun s _ u => match ($projection s u) with | $value => true | _ => false) :: $atoms)
        if names.length > 2 then
          atoms ← `(($(quote s!"{text} u ≠ {label}"),
            fun s _ u => match ($projection s u) with | $value => false | _ => true) :: $atoms)
  for field in getStructureFields env name do
    let type ← inferType (mkConst (name ++ field))
    let .forallE _ _ body _ := type | continue
    if body.hasLooseBVars then continue
    let some .numbers ← kind body | continue
    let projection := mkIdent (`_root_ ++ name ++ field)
    for (text, other, taken) in plain do
      let right ← if taken then `($other s t) else `($other s)
      atoms ← `(($(quote s!"s.{field} u = {text}"),
        fun s t u => $projection s u == $right) :: $atoms)
  elabTerm (← `(({ numbers := $numbers, atoms := $atoms, own := $own } : Words $state))) none

structure Found where
  helper : List String
  measure : List String

private def lowers : List (Nat × Nat) → Bool
  | [] => false
  | (b, a) :: rest => a < b || (a == b && lowers rest)

private def raises : List (Nat × Nat) → Bool
  | [] => false
  | (b, a) :: rest => b < a || (a == b && raises rest)

/-- The pairs of a helper and a measure that meet each condition of `Temporal.leadsTo_of_helper` on
the states of a small instance with `n` threads, the shortest measures first. -/
def search {σ α : Type} (words : Words σ) (n t : Nat) (inits : List σ) (step : σ → α → σ)
    (actions : List α) (group : Nat → α → Bool) (p q : σ → Bool) (most : Nat) :
    List Found := Id.run do
  let us := List.range n
  let actions := actions.flatMap fun a =>
    match us.filter (group · a) with
    | [] => [(n, a)]
    | owners => owners.map (·, a)
  let key := fun (s : σ) =>
    (words.numbers.map fun (_, f) => us.map (f s)) ++ (words.own.map fun (_, f) => us.map (f s)) ++
      (words.atoms.map fun (_, f) => us.flatMap fun t => us.map fun u => if f s t u then 1 else 0)
  let mut seen : Std.HashMap (List (List Nat)) Nat := {}
  let mut all : Array σ := #[]
  for s in inits do
    unless seen.contains (key s) do
      seen := seen.insert (key s) all.size
      all := all.push s
  let mut moves : Array (Nat × Nat × σ) := #[]
  let mut at_ := 0
  while at_ < all.size && all.size < most do
    let some s := all[at_]? | break
    for (u, a) in actions do
      let next := step s a
      let k := key next
      if k == key s then continue
      if p s && !q s then moves := moves.push (at_, u, next)
      unless seen.contains k do
        seen := seen.insert k all.size
        all := all.push next
    at_ := at_ + 1
  let waiting := (List.range at_).filter fun i => (all[i]?).any fun s => p s && !q s
  if waiting.isEmpty then return []
  let can := moves.foldl (fun (can : Std.HashSet (Nat × Nat)) (i, u, _) => can.insert (i, u)) {}
  let steps := (moves.filter fun (_, _, next) => !q next).toList
  let states := waiting.filterMap fun i => all[i]?.map (i, ·)
  let singles := words.atoms.map fun (text, f) => ([text], f)
  let pairs := (words.atoms.zipIdx).flatMap fun ((x, f), i) =>
    (words.atoms.drop (i + 1)).map fun (y, g) => ([x, y], fun s t u => f s t u && g s t u)
  let mut helpers : List (List String × (σ → Nat → Nat → Bool)) := []
  let mut tables : Std.HashSet (List (List Bool)) := {}
  for (text, f) in singles ++ pairs do
    let table := states.map fun (_, s) => us.map (f s t)
    if tables.contains table || table.any (!·.contains true) then continue
    if states.any fun (i, s) => us.any fun u => f s t u && !can.contains (i, u) then continue
    tables := tables.insert table
    helpers := helpers ++ [(text, f)]
  let differences := words.numbers.flatMap fun (x, f) => words.numbers.filterMap fun (y, g) =>
    if x == y || x == "0" then none
    else some (if y == "0" then x else s!"{x} - {y}", fun (s : σ) => f s t - g s t)
  let free := (words.atoms.filter fun (text, _) =>
    text != "u = t" && !(text.splitOn " ").contains "t")
  let bits := free.flatMap fun (text, f) =>
    [(s!"bit (¬ ∃ u, {text})", fun (s : σ) => if us.any (f s t) then 0 else 1),
      (s!"bit (∃ u, {text})", fun (s : σ) => if us.any (f s t) then 1 else 0)]
  let sums := words.own.flatMap fun (x, f) => free.map fun (text, g) =>
    (s!"sum {x} | {text}",
      fun (s : σ) => us.foldl (fun out u => if g s t u then out + f s u else out) 0)
  let mut parts : List (String × List (Nat × Nat)) := []
  for (text, f) in differences ++ bits ++ sums do
    let values := steps.map fun (i, _, next) => ((all[i]?).elim 0 f, f next)
    unless values.all (fun (b, a) => b == a) || parts.any (·.2 == values) do
      parts := parts ++ [(text, values)]
  let mut out : List Found := []
  let mut level : List (List String × List (List (Nat × Nat))) := [([], steps.map fun _ => [])]
  for _ in [0:3] do
    let mut next := []
    for (names, values) in level do
      for (text, own) in parts do
        if names.contains text then continue
        let longer := values.zipWith (fun v w => v ++ [w]) own
        if longer.any raises then continue
        if (longer.zip values).all fun (l, v) => lowers l == lowers v then continue
        next := next ++ [(names ++ [text], longer)]
    for (names, values) in next do
      for (helper, f) in helpers do
        let ok := (steps.zip values).all fun ((i, thread, after), v) =>
          lowers v || (all[i]?).all fun s =>
            !f s t thread && us.all fun u => !f s t u || f after t u
        if ok then out := out ++ [⟨helper, names⟩]
    unless out.isEmpty do return out
    level := next
  return out

def report (mark id : String) (found : List Found) : String :=
  "\n".intercalate <| found.map fun f =>
    s!"{mark} {id} {" ∧ ".intercalate f.helper}\x1f{"\x1f".intercalate f.measure}"

end FormalHelp
