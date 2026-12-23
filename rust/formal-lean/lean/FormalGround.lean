import Lean

register_option formal.memory : String := {
  defValue := ""
  descr := "the branch of formal_first that closed each goal before, as key:branch,…"
}

namespace FormalGround
open Lean Meta Elab Tactic

abbrev Slots := Std.HashMap (Name × Nat) (Array Expr)

def ignored : List Name :=
  [``Eq, ``Ne, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``And, ``Or, ``Not, ``Iff,
  ``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``ite, ``dite, ``Decidable.decide, ``OfNat.ofNat]

partial def visit (f : Name → Nat → Expr → MetaM Unit) (e : Expr) : MetaM Unit := do
  match e with
  | .app .. =>
    let args := e.getAppArgs
    if let .const n _ := e.getAppFn then
      unless ignored.contains n do
        for h : i in [0:args.size] do f n i args[i]
    visit f e.getAppFn
    for a in args do visit f a
  | .lam _ d b _ | .forallE _ d b _ => visit f d; visit f b
  | .letE _ t v b _ => visit f t; visit f v; visit f b
  | .mdata _ b => visit f b
  | .proj _ _ b => visit f b
  | _ => return

def slots (es : Array Expr) : MetaM Slots := do
  let found ← IO.mkRef ({} : Slots)
  for e in es do
    visit (fun n i a => do
      unless a.hasLooseBVars || a.isType || a.isSort do
        found.modify fun m =>
          let old := m.getD (n, i) #[]
          if old.contains a || old.size > 12 then m else m.insert (n, i) (old.push a)) e
  found.get

abbrev Links := Std.HashMap (Name × Nat) (Name × Nat)

partial def root (links : Links) (slot : Name × Nat) : Name × Nat :=
  match links.get? slot with
  | some next => if next == slot then slot else root links next
  | none => slot

def linked (links : Links) (h : Expr) : MetaM Links := do
  let ty ← instantiateMVars (← inferType h)
  forallTelescope ty fun xs body => do
    let mut links := links
    let parts := (← xs.mapM fun x => inferType x).push body
    for x in xs do
      let places ← IO.mkRef (#[] : Array (Name × Nat))
      for part in parts do
        visit (fun n i a => do if a == x then places.modify (·.push (n, i))) part
      let places ← places.get
      for place in places do
        let (a, b) := (root links places[0]!, root links place)
        if a != b then links := links.insert b a
    return links

def instances (links : Links) (ground : Slots) (h : Expr) (negated : Bool) :
    MetaM (Array Expr) := do
  let ty ← instantiateMVars (← inferType h)
  forallTelescope ty fun xs body => do
    let mut vars := #[]
    for x in xs do
      if ← isProp (← inferType x) then break
      vars := vars.push x
    if vars.isEmpty then return #[]
    let rest ← mkForallFVars (xs.extract vars.size xs.size) body
    let mut acc : Array (Array Expr) := #[#[]]
    for x in vars do
      let xty ← inferType x
      let cands ← IO.mkRef (#[] : Array Expr)
      visit (fun n i a => do
        if a == x then
          let class_ := root links (n, i)
          let own := ground.toList.filter fun (slot, _) => slot == (n, i)
          let linked := ground.toList.filter fun (slot, _) => slot != (n, i)
          for (slot, terms) in own ++ linked do
            if root links slot == class_ then
              for t in terms do
                unless (← cands.get).contains t do
                  if ← isDefEq (← inferType t) xty then cands.modify (·.push t)) rest
      let mut found ← cands.get
      if found.isEmpty || negated then
        for d in ← getLCtx do
          unless d.isImplementationDetail || xs.contains d.toExpr do
            if !found.contains d.toExpr then
              if ← isDefEq d.type xty then found := found.push d.toExpr
      unless rest.containsFVar x.fvarId! do found := found.extract 0 1
      acc := acc.flatMap fun pre => found.map (pre.push ·)
      if acc.size > 600 then acc := acc.extract 0 600
    return acc.map fun args => mkAppN h args

partial def splitAll (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isAppOfArity ``And 2 then
      let name := d.userName
      let #[made] ← g.cases d.fvarId #[{ varNames := [name, name] }] | return g
      return ← splitAll made.mvarId
  return g

elab "formal_ground" : tactic => do
  liftMetaTactic fun g => do
    let goal ← instantiateMVars (← g.getType)
    let g ← if goal.isAppOfArity ``Not 1 then (·.2) <$> g.intro `formal_goal else pure g
    let g ← splitAll g
    g.withContext do
    let mut quantified : Array Expr := #[]
    let mut ground : Array Expr := #[← instantiateMVars (← g.getType)]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ← isProp ty then
        let first := match ty with
          | .forallE _ dom _ _ => some dom
          | _ => none
        match first with
        | some dom =>
          if ← isProp dom then ground := ground.push ty else quantified := quantified.push d.toExpr
        | none => ground := ground.push ty
    let found ← slots ground
    let links ← quantified.foldlM linked ({} : Links)
    let mut goal := g
    for h in quantified do
      let negated := (← h.fvarId!.getUserName) == `formal_goal
      for e in ← instances links found h negated do
        let (_, next) ← (← goal.assert `inst (← inferType e) e).intro1
        goal := next
    for h in quantified do
      unless (← h.fvarId!.getUserName) == `formal_goal do goal ← goal.tryClear h.fvarId!
    return [goal]

elab "formal_exists" : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  unless (target.find? (·.isConstOf ``Exists)).isSome do throwError "no existential goal"

macro "formal_negate" : tactic => do
  let goal := mkIdent `formal_goal
  `(tactic|
    (formal_exists
     apply Classical.byContradiction
     intro $goal:ident
     (try simp only [not_or, not_exists] at $goal:ident)))

theorem majorities_meet_in {m a b : List Nat} (da : a.Nodup) (db : b.Nodup)
    (ha : ∀ x ∈ a, x ∈ m) (hb : ∀ x ∈ b, x ∈ m) (la : 2 * a.length > m.length)
    (lb : 2 * b.length > m.length) : ∃ x, x ∈ a ∧ x ∈ b := by
  apply Classical.byContradiction
  intro apart
  have d : (a ++ b).Nodup :=
    List.nodup_append.mpr ⟨da, db, fun x xa y yb e => apart ⟨x, xa, e ▸ yb⟩⟩
  have := d.length_le_of_subset fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x)
  simp only [List.length_append] at this
  omega

theorem majorities_meet {n : Nat} {a b : List Nat} (da : a.Nodup) (db : b.Nodup)
    (ha : ∀ x ∈ a, x < n) (hb : ∀ x ∈ b, x < n) (la : 2 * a.length > n)
    (lb : 2 * b.length > n) : ∃ x, x ∈ a ∧ x ∈ b :=
  majorities_meet_in (m := List.range n) da db (fun x h => List.mem_range.mpr (ha x h))
    (fun x h => List.mem_range.mpr (hb x h)) (by simpa using la) (by simpa using lb)

syntax (name := formalFirst) "formal_first " "[" sepBy1(tacticSeq, " | ") "]" : tactic

def goalKey (branches : Nat) : TacticM UInt64 := withMainContext do
  let target ← ppExpr (← instantiateMVars (← getMainTarget))
  return mixHash (hash (toString target)) (hash branches)

def remembered (memory : String) (key : UInt64) : Option Nat :=
  (memory.splitOn ",").findSome? fun entry =>
    match entry.splitOn ":" with
    | [k, branch] => if k.toNat? == some key.toNat then branch.toNat? else none
    | _ => none

def race {α : Type} (jobs : List (TacticM α)) : TacticM α := do
  let first : IO.Promise (Option Nat) ← IO.Promise.new
  let left ← IO.mkRef jobs.length
  let started ← jobs.zipIdx.mapM fun (job, i) => TacticM.asTask do
    let closed ← tryCatchRuntimeEx (some <$> job) fun _ => return none
    if closed.isSome then first.resolve (some i)
    if (← left.modifyGet fun n => (n - 1, n - 1)) == 0 then first.resolve none
    return closed
  let winner ← IO.wait first.result?
  for (stop, _) in started do stop
  if let some (_, task) := winner.join.bind (started[·]?) then
    if let some closed ← (← IO.wait task) then return closed
  throwError "formal_first: no branch closed the goal"

@[tactic formalFirst] def evalFormalFirst : Tactic := fun stx => do
  let branches := stx[2].getSepArgs
  let key ← goalKey branches.size
  let all := List.range branches.size
  let order := match remembered (formal.memory.get (← getOptions)) key with
    | some pick => if pick < branches.size then pick :: all.filter (· != pick) else all
    | none => all
  let closes (pick : Nat) : TacticM Nat := do
    withoutRecover (evalTactic branches[pick]!)
    return pick
  let pick ← try closes order.head! catch _ => race (order.tail.map closes)
  logInfo m!"formal_first {key}:{pick}"

end FormalGround
