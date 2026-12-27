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

/-- `deep` leaves out the instances that decide a condition, which hold the terms of every sort. -/
partial def visit (deep : Bool) (f : Name → Nat → Expr → MetaM Unit) (e : Expr) : MetaM Unit := do
  match e with
  | .app .. =>
    let args := e.getAppArgs
    if let .const n _ := e.getAppFn then
      unless ignored.contains n do
        for h : i in [0:args.size] do f n i args[i]
    let decides := if e.isAppOfArity ``Decidable.decide 2 then some 1
      else if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then some 2 else none
    visit deep f e.getAppFn
    for h : i in [0:args.size] do
      unless deep && decides == some i do visit deep f args[i]
  | .lam _ d b _ | .forallE _ d b _ => visit deep f d; visit deep f b
  | .letE _ t v b _ => visit deep f t; visit deep f v; visit deep f b
  | .mdata _ b => visit deep f b
  | .proj _ _ b => visit deep f b
  | _ => return

def slots (deep : Bool) (es : Array Expr) : MetaM Slots := do
  let found ← IO.mkRef ({} : Slots)
  for e in es do
    visit deep (fun n i a => do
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

def linked (deep : Bool) (links : Links) (h : Expr) : MetaM Links := do
  let ty ← instantiateMVars (← inferType h)
  forallTelescope ty fun xs body => do
    let mut links := links
    let parts := (← xs.mapM fun x => inferType x).push body
    for x in xs do
      let places ← IO.mkRef (#[] : Array (Name × Nat))
      for part in parts do
        visit deep (fun n i a => do if a == x then places.modify (·.push (n, i))) part
      let places ← places.get
      for place in places do
        let (a, b) := (root links places[0]!, root links place)
        if a != b then links := links.insert b a
    return links

def compared (x : Expr) (xs : Array Expr) (e : Expr) : MetaM (Array Expr) := do
  let found ← IO.mkRef #[]
  let scope ← getLCtx
  let closed (t : Expr) := !t.hasLooseBVars &&
    !t.hasAnyFVar fun v => xs.contains (.fvar v) || !scope.contains v
  Meta.forEachExpr' e fun t => do
    if let some (_, a, b) := t.eq? then
      if a == x && closed b then found.modify (·.push b)
      if b == x && closed a then found.modify (·.push a)
    return true
  found.get

def existential (e : Expr) : Bool := (e.find? (·.isConstOf ``Exists)).isSome

def below (x : Expr) (e : Expr) : MetaM Bool := do
  let some t := e.find? fun t => t.isAppOfArity ``LT.lt 4 && t.getArg! 2 == x | return false
  return (← whnfR (t.getArg! 0)).isConstOf ``Nat

def instances (links : Links) (ground : Slots) (h : Expr) (negated deep : Bool) :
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
      visit deep (fun n i a => do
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
      if deep then
        for t in ← compared x xs rest do unless found.contains t do found := found.push t
      if found.isEmpty || (negated && !deep) then
        for d in ← getLCtx do
          unless d.isImplementationDetail || xs.contains d.toExpr do
            if !found.contains d.toExpr then
              if ← isDefEq d.type xty then found := found.push d.toExpr
      if deep && !existential rest && !found.contains (mkNatLit 0) then
        if ← below x rest then found := found.push (mkNatLit 0)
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

def grounded (g : MVarId) (deep : Bool) (picked : Expr → Bool) : MetaM MVarId := do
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
          let fact ← isProp dom
          if fact || deep then ground := ground.push ty
          if !fact && picked ty then quantified := quantified.push d.toExpr
        | none => ground := ground.push ty
    let found ← slots deep ground
    let links ← quantified.foldlM (linked deep) ({} : Links)
    let mut goal := g
    for h in quantified do
      let negated := (← h.fvarId!.getUserName) == `formal_goal
      for e in ← instances links found h negated deep do
        let (_, next) ← (← goal.assert `inst (← inferType e) e).intro1
        goal := next
    for h in quantified do
      unless (← h.fvarId!.getUserName) == `formal_goal do goal ← goal.tryClear h.fvarId!
    return goal

def refuting (g : MVarId) : MetaM MVarId := do
  let goal ← instantiateMVars (← g.getType)
  splitAll (← if goal.isAppOfArity ``Not 1 then (·.2) <$> g.intro `formal_goal else pure g)

elab "formal_ground" : tactic => liftMetaTactic fun g => do
  return [← grounded (← refuting g) false fun _ => true]

partial def alternatives (g : MVarId) (opened : Expr → Bool := fun _ => true)
    (most : Option Nat := none) : MetaM (List MVarId) := do
  let made ← IO.mkRef 1
  let rec go (g : MVarId) : MetaM (List MVarId) := g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let type ← instantiateMVars d.type
      if type.isAppOfArity ``And 2 || type.isAppOfArity ``Exists 2 ||
          (type.isAppOfArity ``Or 2 && opened type) then
        let next ← g.cases d.fvarId
        made.modify (· + next.size - 1)
        if let some most := most then
          if (← made.get) > most then throwError "too many cases"
        return (← next.toList.mapM fun made => go made.mvarId).flatten
    return [g]
  go g

def mostCases : Nat := 32

/-- `formal_ground`, which first takes the witnesses out of the hypotheses, and also reads the
terms inside a quantified one. -/
elab "formal_witnesses" : tactic => liftMetaTactic fun g => do
  let named ← alternatives (← refuting g) existential mostCases
  let found ← named.mapM fun g => do
    alternatives (← grounded g true existential) existential mostCases
  if found.flatten.length > mostCases then throwError "too many cases"
  found.flatten.mapM fun g => grounded g true fun _ => true

/-- Splits the goal on the condition of an `if` below a binder, also after `simp` rewrote that
condition, where `split` fails. -/
elab "formal_guard" : tactic => do
  let target ← instantiateMVars (← getMainTarget)
  let known ← withMainContext do
    (← getLCtx).foldlM (init := #[]) fun known d => return known.push (← instantiateMVars d.type)
  let some found := target.find? fun e =>
      e.isAppOfArity ``ite 5 && !e.hasLooseBVars &&
        !known.any fun h => h == e.getArg! 1 || h == mkNot (e.getArg! 1)
    | throwError "no condition to split on"
  let guard ← Term.exprToSyntax (found.getArg! 1)
  evalTactic (← `(tactic| (by_cases formal_guard : $guard <;>
    simp only [formal_guard, ↓reduceIte])))

elab "formal_exists" : tactic => do
  unless existential (← instantiateMVars (← getMainTarget)) do throwError "no existential goal"

macro "formal_negate" : tactic => do
  let goal := mkIdent `formal_goal
  `(tactic|
    (formal_exists
     apply Classical.byContradiction
     intro $goal:ident
     (try simp only [not_or, not_exists] at $goal:ident)))

macro "formal_witness" : tactic =>
  `(tactic| (formal_negate
             (try simp only [Classical.not_forall, not_exists] at *)
             formal_witnesses))

/-- Gives each hypothesis that starts with a number, also one inside a conjunction, the numbers `0`
and `i + 1` for each number `i` in scope: the next place on a ring, which no term names. -/
elab "formal_after" : tactic => liftMetaTactic fun g => g.withContext do
  let mut places := #[mkNatLit 0]
  let mut open_ := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← whnfR d.type).isConstOf ``Nat then
      places := places.push (mkNatAdd d.toExpr (mkNatLit 1))
    unless ← isProp d.type do continue
    let mut todo := [(d.toExpr, ← instantiateMVars d.type)]
    repeat
      let (h, t) :: rest := todo | break
      todo := rest
      match t.consumeMData with
      | .app (.app (.const ``And _) a) b =>
        todo := (← mkAppM ``And.left #[h], a) :: (← mkAppM ``And.right #[h], b) :: todo
      | .forallE _ dom _ _ => if (← whnfR dom).isConstOf ``Nat then open_ := open_.push h
      | _ => pure ()
  if open_.size * places.size > 4 * mostCases then throwError "too many cases"
  let mut goal := g
  for h in open_ do
    for place in places do
      let one := mkApp h place
      goal := (← (← goal.assert `formal_at (← inferType one) one).intro1P).2
  return [goal]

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

/-- Fails unless the goal or a hypothesis names a list without duplicates, which both lemmas on
majorities need. -/
elab "formal_majority" : tactic => withMainContext do
  let named (e : Expr) : MetaM Bool := do
    let e ← Sym.unfoldReducible (← instantiateMVars e)
    return (e.find? (·.isConstOf ``List.Nodup)).isSome
  if ← named (← getMainTarget) then return
  for d in ← getLCtx do
    if !d.isImplementationDetail && (← named d.type) then return
  throwError "no list without duplicates"

def disjunction : List Expr → Expr
  | [] => mkConst ``False
  | [e] => e
  | e :: rest => mkApp2 (mkConst ``Or) e (disjunction rest)

/-- The functions that `g` and its hypotheses name and whose values are an enumeration. -/
def enumerated (g : MVarId) : MetaM (Array (Expr × Expr × InductiveVal)) := g.withContext do
  let scope ← getLCtx
  let mut read := #[← instantiateMVars (← g.getType)]
  for d in scope do
    unless d.isImplementationDetail do read := read.push (← instantiateMVars d.type)
  let found ← IO.mkRef #[]
  for e in read do
    Meta.forEachExpr e fun t => do
      if t.hasLooseBVars || t.hasExprMVar || t.hasAnyFVar (!scope.contains ·) then return
      unless t.isApp || t.isFVar do return
      let .forallE _ dom ran _ ← whnfR (← inferType t) | return
      if ran.hasLooseBVars || (← isProp ran) then return
      let .const name _ ← whnfR ran | return
      unless name != ``Bool && (← isEnumType name) do return
      let .inductInfo info ← getConstInfo name | return
      unless info.ctors.length ≤ 8 && !(← found.get).any (·.1 == t) do return
      found.modify (·.push (t, dom, info))
  found.get

/-- A proof that each value of an enumeration is one of its constructors. -/
def exhausted (info : InductiveVal) : MetaM (Expr × Expr) := do
  let holds ← withLocalDeclD `x (mkConst info.name) fun x => do
    mkForallFVars #[x] (disjunction (← info.ctors.mapM fun c => mkEq x (mkConst c)))
  let all ← mkFreshExprMVar holds
  let (x, inner) ← all.mvarId!.intro1
  for made in ← inner.cases x do
    let mut rest := made.mvarId
    repeat
      let target ← rest.getType
      unless target.isAppOfArity ``Or 2 do
        rest.refl
        break
      let some (_, a, b) := target.appFn!.appArg!.eq? | break
      if a == b then
        rest.assign (← mkAppOptM ``Or.inl #[none, some target.appArg!, some (← mkEqRefl a)])
        break
      let next ← mkFreshExprMVar target.appArg!
      rest.assign (← mkAppOptM ``Or.inr #[some target.appFn!.appArg!, none, some next])
      rest := next.mvarId!
  return (holds, ← instantiateMVars all)

/-- Opens a condition on the next step: `next` states the invariants after each action, and the
goal names some actions of type `action`. -/
elab "formal_condition " next:ident action:(ppSpace ident)? : tactic => do
  evalTactic (← `(tactic| repeat' first | (intro _; skip) | apply And.intro))
  let action ← action.mapM fun name => realizeGlobalConstNoOverload name
  let goals ← (← getUnsolvedGoals).mapM fun g => g.withContext do
    let mut goal := g
    let after := (← getLocalDeclFromUserName next.getId).toExpr
    let mut taken := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if action.isSome && (← whnfR d.type).getAppFn.constName? == action then
        taken := taken.push d.fvarId
        let e := mkApp after d.toExpr
        goal := (← (← goal.assert `after (← instantiateForall (← inferType after) #[d.toExpr])
          e).intro1).2
    goal ← goal.tryClear after.fvarId!
    for (f, dom, info) in ← enumerated goal do
      let (holds, all) ← exhausted info
      let (type, value) ← goal.withContext <| withLocalDeclD `x dom fun x => do
        let v := (mkApp f x).headBeta
        return (← mkForallFVars #[x] (← instantiateForall holds #[v]),
          ← mkLambdaFVars #[x] (mkApp all v))
      goal := (← (← goal.assert `values type value).intro1).2
    let mut left := [goal]
    for d in taken do
      left := (← left.mapM fun g => return (← g.cases d).toList.map (·.mvarId)).flatten
    return left
  replaceMainGoal goals.flatten

/-- Splits the hypotheses, and says what each one that holds for each number says about the
first ones. -/
elab "formal_points" : tactic => liftMetaTactic fun g => do
  (← alternatives g).mapM fun g => g.withContext do
    let mut goal := g
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let .forallE _ dom _ _ ← whnfR (← instantiateMVars d.type) | continue
      unless (← whnfR dom).isConstOf ``Nat && (← isProp d.type) do continue
      for value in [0, 1, 2, 3] do
        let e := mkApp d.toExpr (mkNatLit value)
        goal := (← (← goal.assert `point (← inferType e) e).intro1).2
    return goal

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
  let first : IO.Promise Nat ← IO.Promise.new
  let started ← jobs.zipIdx.mapM fun (job, i) => TacticM.asTask do
    let closed ← tryCatchRuntimeEx (some <$> job) fun _ => return none
    if closed.isSome then first.resolve i
    return closed
  let winner ← IO.wait first.result?
  for (stop, _) in started do stop
  if let some (_, task) := winner.bind (started[·]?) then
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
