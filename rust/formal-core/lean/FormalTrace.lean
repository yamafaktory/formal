import Lean

namespace FormalCompare
scoped instance (priority := high) : Lean.FromJson Char := ⟨fun j => do
  let s ← j.getStr?
  match s.toList with
  | [c] => pure c
  | _ => throw s!"expected one character, got {s}"⟩
scoped instance (priority := high) : Lean.FromJson (List Char) :=
  ⟨fun j => (·.toList) <$> j.getStr?⟩
scoped instance (priority := low) {n : Nat} : Lean.ToJson (Fin n) := ⟨fun i => Lean.toJson i.val⟩
scoped instance (priority := low) {n : Nat} : Lean.FromJson (Fin n) := ⟨fun j => do
  let i ← j.getNat?
  if h : i < n then pure ⟨i, h⟩ else throw s!"expected a number below {n}, got {i}"⟩
end FormalCompare

namespace FormalTrace
open Lean Meta Elab

abbrev Show (α : Type) := α → Option Json → Except String Json

structure View (α : Type) where
  json : Show α
  keep : α → α → BaseIO α

structure Part (α : Type) where
  name : String
  optional : Bool
  json : Show α

partial def unmarked (j : Json) : Json :=
  if let .ok fields := j.getObjVal? "formal-structure" then
    let optional := (j.getObjValD "optional").getArr?.toOption.getD #[]
    let fields := (fields.getObj?.toOption.map (·.toList)).getD []
    let present := fields.filter fun (name, value) =>
      !(value.isNull && optional.contains (Json.str name))
    Json.mkObj (present.map fun (name, value) => (name, unmarked value))
  else if let .arr values := j then .arr (values.map unmarked) else j

def plain {α : Type} [ToJson α] : View α where
  json value _ := pure (toJson value)
  keep _ new := pure new

abbrev Table (α β : Type) := IO.Ref (Std.HashMap String (List (α × β)))

unsafe def lookupUnsafe {α β : Type} [ToJson α] [DecidableEq α] (keep : β → BaseIO β)
    (table : Table α β) (f : α → β) (x : α) : β :=
  unsafeBaseIO do
    let key := (toJson x).compress
    let seen := (← table.get).getD key []
    if let some (_, y) := seen.find? (·.1 = x) then return y
    let y ← keep (f x)
    table.modify fun kept => kept.insert key ((x, y) :: kept.getD key [])
    return y

@[implemented_by lookupUnsafe]
def lookup {α β : Type} [ToJson α] [DecidableEq α] (_keep : β → BaseIO β)
    (_table : Table α β) (f : α → β) (x : α) : β :=
  f x

unsafe def sameUnsafe {α : Type} (a b : α) : Bool := ptrAddrUnsafe a == ptrAddrUnsafe b

@[implemented_by sameUnsafe]
def same {α : Type} (_ _ : α) : Bool := false

def tabled {α β : Type} [ToJson α] [DecidableEq α] (value : View β) (old new : α → β) :
    BaseIO (α → β) := do
  if same old new then return old
  let table ← IO.mkRef {}
  return lookup (fun y => value.keep y y) table new

def untabled {α : Type} (_ new : α) : BaseIO α := pure new

def pointwise {α β : Type} [FromJson α] [ToJson α] (path : String)
    (keep : (α → β) → (α → β) → BaseIO (α → β)) (value : View β) : View (α → β) where
  keep := keep
  json f recorded := do
    let pairs ← match recorded with
      | none => pure #[]
      | some (.arr pairs) => pure pairs
      | some other =>
        throw s!"{path}: expected a list of [argument, value] pairs, got {other.compress}"
    let pairs ← pairs.mapM fun
      | .arr #[argument, result] => do
        let x ← (fromJson? argument).mapError (s!"{path}: {·}")
        unless toJson x == argument do
          throw s!"{path}: the argument {argument.compress} reads as {(toJson x).compress}"
        pure (Json.arr #[argument, ← value.json (f x) (some result)])
      | other => throw s!"{path}: expected an [argument, value] pair, got {other.compress}"
    pure (Json.mkObj [("formal-function", Json.arr pairs)])

def both {α β : Type} (first : View α) (second : View β) : View (α × β) where
  json := fun (a, b) recorded => do
    let item (i : Nat) := recorded.bind fun j => j.getArr?.toOption.bind (·[i]?)
    pure (Json.arr #[← first.json a (item 0), ← second.json b (item 1)])
  keep := fun (a, b) (c, d) => return (← first.keep a c, ← second.keep b d)

def along {α β : Type} (name : String) (optional : Bool) (get : α → β) (part : View β) : Part α :=
  ⟨name, optional, fun value => part.json (get value)⟩

def structured {α : Type} (own : Option (α → Json)) (parts : List (Part α))
    (keep : α → α → BaseIO α) : View α where
  keep := keep
  json value recorded := do
    let shown ← parts.mapM fun part => do
      let field := recorded.bind fun j => (j.getObjVal? part.name).toOption
      pure (part.name, ← part.json value field)
    let optional := (parts.filter (·.optional)).map (·.name)
    let marked := Json.mkObj
      [("formal-structure", Json.mkObj shown), ("optional", toJson optional)]
    match own.map (· value) with
    | some whole => pure (if whole == unmarked marked then marked else whole)
    | none => pure marked

def instance? (name : Name) (type : Expr) : MetaM (Option Expr) := do
  if let some found ← synthInstance? (← mkAppM name #[type]) then return some found
  synthInstance? (← mkAppM name #[← whnf type])

mutual

partial def view (type : Expr) (path : String) (within : List Expr) : TermElabM (Expr × Bool) := do
  let json ← instance? ``ToJson type
  let whole ← whnf type
  if let some name := whole.getAppFn.constName? then
    let own := isStructure (← getEnv) name && ((← getEnv).getModuleIdxFor? name).isNone
    if own && !within.contains whole then
      try return ← fieldwise whole name json path (whole :: within)
      catch e => if json.isNone then throw e
  if let some json := json then
    return (← mkAppOptM ``plain #[type, json], false)
  if let .forallE _ argument result _ := whole then
    unless result.hasLooseBVars do
      let some read ← instance? ``FromJson argument
        | throwError "formal cannot read an argument of {path}: Lean derives no JSON for {argument}"
      let some print ← instance? ``ToJson argument
        | throwError "formal cannot print arguments of {path}: Lean derives no JSON for {argument}"
      let (value, _) ← view result path within
      let keep ← match ← synthInstance? (← mkAppM ``DecidableEq #[argument]) with
        | some equal => mkAppOptM ``tabled #[argument, result, print, equal, value]
        | none => mkAppOptM ``untabled #[type]
      return (← mkAppOptM ``pointwise
        #[argument, result, read, print, toExpr path, keep, value], true)
  if whole.isAppOfArity ``Prod 2 then
    let (first, one) ← view whole.getAppArgs[0]! path within
    let (second, two) ← view whole.getAppArgs[1]! path within
    return (← mkAppM ``both #[first, second], one || two)
  let place := if path.isEmpty then "the state" else path
  throwError "formal cannot print {place}: Lean derives no JSON for {type}"

partial def fieldwise (whole : Expr) (name : Name) (json : Option Expr) (path : String)
    (within : List Expr) : TermElabM (Expr × Bool) := do
  let mut parts := #[]
  let mut held := #[]
  for field in getStructureFieldsFlattened (← getEnv) name (includeSubobjectFields := false) do
    let text := field.toString
    let key := (text.dropEndWhile (· == '?')).copy
    let inner := if path.isEmpty then key else s!"{path}.{key}"
    let found ← withLocalDeclD `value whole fun value => do
      let projected ← mkProjection value field
      if ← isProof projected then return none
      let type ← inferType projected
      let optional := key != text && (← whnf type).isAppOf ``Option
      let (shown, holds) ← view type inner within
      let get ← mkLambdaFVars #[value] projected
      return some (← mkAppM ``along #[toExpr key, toExpr optional, get, shown], shown, holds)
    if let some (part, shown, holds) := found then
      parts := parts.push part
      if holds then held := held.push (field, shown)
  let own ← match json with
    | some json => mkAppM ``some #[← mkAppOptM ``toJson #[whole, json]]
    | none => mkAppOptM ``none #[← mkArrow whole (mkConst ``Json)]
  let part ← mkAppM ``Part #[whole]
  let keep ← keeping whole held
  let shown ← mkAppOptM ``structured #[whole, own, ← mkListLit part parts.toList, keep]
  return (shown, !held.isEmpty)

partial def keeping (whole : Expr) (held : Array (Name × Expr)) : TermElabM Expr := do
  let idle ← mkAppOptM ``untabled #[whole]
  if held.isEmpty then return idle
  let expected ← mkArrow whole (← mkArrow whole (← mkAppM ``BaseIO #[whole]))
  let fields := held.map fun (field, _) => mkIdent field
  let values ← held.mapM fun _ => return mkIdent (← mkFreshUserName `kept)
  let old := mkIdent (← mkFreshUserName `old)
  let new := mkIdent (← mkFreshUserName `new)
  let mut body ← `(pure { $new:ident with $[$fields:ident := $values],* })
  for ((field, shown), value) in (held.zip values).reverse do
    let shown ← Term.exprToSyntax shown
    let field := mkIdent field
    body ← `(bind (View.keep $shown (($old).$field) (($new).$field)) fun $value => $body)
  let saved ← saveState
  try
    let kept ← Term.withoutErrToSorry <|
      Term.elabTermEnsuringType (← `(fun $old $new => $body)) expected
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars kept
  catch _ =>
    saved.restore
    return idle

end

elab "formal_view% " state:term : term => do
  let type ← instantiateMVars (← inferType (← Term.elabTermAndSynthesize state none))
  return (← view type "" []).1

open Command in
elab "#formal_try " command:command : command => do
  let before ← get
  let failed ← try
    modify ({ · with messages := {} })
    withScope (fun s => { s with opts := Elab.async.set s.opts false }) (elabCommand command)
    pure (← get).messages.hasErrors
  catch _ => pure true
  if failed then set before else modify ({ · with messages := before.messages })

def states {σ α : Type} (keep : σ → σ → BaseIO σ) (init : σ) (step : σ → α → σ)
    (actions : List α) : BaseIO (Array σ) := do
  let mut state := init
  let mut reached := #[]
  for action in actions do
    state ← keep state (step state action)
    reached := reached.push state
  return reached

def report {σ α : Type} [FromJson α] (view : View σ) (init : σ) (step : σ → α → σ)
    (actions recorded : String) : IO Unit := do
  let answer ← match Json.parse actions >>= fromJson? (α := List α) with
    | .error e => pure ("unread", Json.str e)
    | .ok actions =>
      let reached ← states view.keep init step actions
      let shown := do
        let recorded ← Json.parse recorded >>= (·.getArr?)
        (reached.zip recorded).mapM fun (state, (step : Json)) =>
          view.json state (step.getArr?.toOption.bind (·[0]?))
      pure <| match shown with
      | .ok states => ("states", Json.arr states)
      | .error e => ("misread", Json.str e)
  IO.println s!"formal-trace {(Json.mkObj [answer]).compress}"

end FormalTrace
