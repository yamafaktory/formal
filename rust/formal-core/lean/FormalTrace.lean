import Lean

namespace FormalTrace
open Lean Meta Elab

scoped instance (priority := high) : FromJson Char := ⟨fun j => do
  let s ← j.getStr?
  match s.toList with
  | [c] => pure c
  | _ => throw s!"expected one character, got {s}"⟩
scoped instance (priority := high) : FromJson (List Char) :=
  ⟨fun j => (·.toList) <$> j.getStr?⟩
scoped instance (priority := low) {n : Nat} : ToJson (Fin n) := ⟨fun i => toJson i.val⟩
scoped instance (priority := low) {n : Nat} : FromJson (Fin n) := ⟨fun j => do
  let i ← j.getNat?
  if h : i < n then pure ⟨i, h⟩ else throw s!"expected a number below {n}, got {i}"⟩

abbrev Show (α : Type) := α → Option Json → Except String Json

structure View (α : Type) where
  json : Show α
  keep : α → ST Unit α

structure Part (α : Type) where
  name : String
  optional : Bool
  json : Show α

def plain {α : Type} [ToJson α] : View α where
  json value _ := pure (toJson value)
  keep := pure

abbrev Table (α β : Type) := ST.Ref Unit (Std.HashMap String (List (α × β)))

def run {α : Type} (action : ST Unit α) : α :=
  match action (ST.Internal.Void.mk ()) with
  | .mk value _ => value

def recalled {α β : Type} [ToJson α] [DecidableEq α] (keep : β → ST Unit β)
    (table : Table α β) (f : α → β) (x : α) : β :=
  run do
    let key := (toJson x).compress
    let seen := (← table.get).getD key []
    if let some (_, y) := seen.find? (·.1 = x) then return y
    let y ← keep (f x)
    table.modify fun kept => kept.insert key ((x, y) :: kept.getD key [])
    return y

@[implemented_by recalled]
def lookup {α β : Type} [ToJson α] [DecidableEq α] (_keep : β → ST Unit β)
    (_table : Table α β) (f : α → β) (x : α) : β :=
  f x

def tabled {α β : Type} [ToJson α] [DecidableEq α] (value : View β) (f : α → β) :
    ST Unit (α → β) := do
  let table ← ST.mkRef {}
  return lookup value.keep table f

def untabled {α : Type} (value : α) : ST Unit α := pure value

def pointwise {α β : Type} [FromJson α] [ToJson α] (path : String)
    (keep : (α → β) → ST Unit (α → β)) (value : View β) : View (α → β) where
  keep := keep
  json f recorded := do
    let path := if path.isEmpty then "the state" else path
    let pairs ← match recorded with
      | none => pure #[]
      | some (.arr pairs) => pure pairs
      | some other =>
        throw s!"{path}: expected a list of [argument, value] pairs, got {other.compress}"
    let pairs ← pairs.mapM fun
      | .arr #[argument, result] => do
        let x ← (fromJson? argument).mapError (s!"{path}: {·}")
        if (toJson x).compress.contains "formal-float:" then
          throw s!"{path}: formal cannot compare a function at a Float argument"
        unless toJson x == argument do
          throw s!"{path}: the argument {argument.compress} reads as {(toJson x).compress}"
        pure (Json.arr #[argument, ← value.json (f x) (some result)])
      | other => throw s!"{path}: expected an [argument, value] pair, got {other.compress}"
    pure (Json.mkObj [("formal-function", Json.arr pairs)])

def both {α β : Type} (first : View α) (second : View β) : View (α × β) where
  json := fun (a, b) recorded => do
    let item (i : Nat) := recorded.bind fun j => j.getArr?.toOption.bind (·[i]?)
    pure (Json.arr #[← first.json a (item 0), ← second.json b (item 1)])
  keep := fun (a, b) => return (← first.keep a, ← second.keep b)

def along {α β : Type} (name : String) (optional : Bool) (get : α → β) (part : View β) : Part α :=
  ⟨name, optional, fun value => part.json (get value)⟩

def structured {α : Type} (parts : List (Part α)) (keep : α → ST Unit α) : View α where
  keep := keep
  json value recorded := do
    let shown ← parts.mapM fun part => do
      let field := recorded.bind fun j => (j.getObjVal? part.name).toOption
      pure (part.name, ← part.json value field)
    let optional := (parts.filter (·.optional)).map (·.name)
    pure (Json.mkObj [("formal-structure", Json.mkObj shown), ("optional", toJson optional)])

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
      try return ← fieldwise whole name path (whole :: within)
      catch e => if json.isNone then throw e
    if name == ``Prod then
      try
        let (first, one) ← view whole.getAppArgs[0]! path within
        let (second, two) ← view whole.getAppArgs[1]! path within
        return (← mkAppM ``both #[first, second], one || two)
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
  let place := if path.isEmpty then "the state" else path
  throwError "formal cannot print {place}: Lean derives no JSON for {type}"

partial def fieldwise (whole : Expr) (name : Name) (path : String)
    (within : List Expr) : TermElabM (Expr × Bool) := do
  let mut parts := #[]
  let mut held := #[]
  for field in getStructureFieldsFlattened (← getEnv) name (includeSubobjectFields := false) do
    let .str _ text := field | throwError "formal cannot name the field {field}"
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
  let part ← mkAppM ``Part #[whole]
  let keep ← keeping whole held
  let shown ← mkAppOptM ``structured #[whole, ← mkListLit part parts.toList, keep]
  return (shown, !held.isEmpty)

partial def keeping (whole : Expr) (held : Array (Name × Expr)) : TermElabM Expr := do
  let idle ← mkAppOptM ``untabled #[whole]
  if held.isEmpty then return idle
  let expected ← mkArrow whole (← mkAppM ``ST #[mkConst ``Unit, whole])
  let fields := held.map fun (field, _) => mkIdent field
  let values ← held.mapM fun _ => return mkIdent (← mkFreshUserName `kept)
  let state := mkIdent (← mkFreshUserName `state)
  let mut body ← `(pure { $state:ident with $[$fields:ident := $values],* })
  for ((field, shown), value) in (held.zip values).reverse do
    let shown ← Term.exprToSyntax shown
    let field := mkIdent field
    body ← `(bind (View.keep $shown (($state).$field)) fun $value => $body)
  let saved ← saveState
  try
    let kept ← Term.withoutErrToSorry <|
      Term.elabTermEnsuringType (← `(fun $state => $body)) expected
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars kept
  catch _ =>
    saved.restore
    return idle

end

elab "formal_view% " state:term : term => do
  let type ← instantiateMVars (← inferType (← Term.elabTermAndSynthesize state none))
  return (← view type "" []).1

elab "formal_equal% " state:term : term => do
  let type ← instantiateMVars (← inferType (← Term.elabTermAndSynthesize state none))
  let equal ← mkAppM ``DecidableEq #[type]
  match ← synthInstance? equal with
  | some found => mkAppM ``some #[found]
  | none => mkAppOptM ``none #[equal]

open Command in
elab "#formal_try " command:command : command => do
  let before ← get
  let failed ← try
    modify ({ · with messages := {} })
    withScope (fun s => { s with opts := Elab.async.set s.opts false }) (elabCommand command)
    pure (← get).messages.hasErrors
  catch _ => pure true
  if failed then set before else modify ({ · with messages := before.messages })

partial def fits (spec recorded : Json) : Bool :=
  let fields (j : Json) := (j.getObj?.toOption.map (·.toList)).getD []
  if let .ok (.arr pairs) := spec.getObjVal? "formal-function" then
    let given := recorded.getArr?.toOption.getD #[]
    (pairs.zip given).all fun (pair, given) =>
      fits ((pair.getArrVal? 1).toOption.getD .null) ((given.getArrVal? 1).toOption.getD .null)
  else if let .ok whole := spec.getObjVal? "formal-structure" then
    let optional := (spec.getObjValD "optional").getArr?.toOption.getD #[]
    recorded.getObj?.toOption.isSome
      && (fields recorded).all (fun (name, _) => (whole.getObjVal? name).toOption.isSome)
      && (fields whole).all fun (name, value) =>
        match (recorded.getObjVal? name).toOption with
        | some given => fits value given
        | none => value.isNull || !optional.contains (Json.str name)
  else match spec, recorded with
    | .arr values, .arr given =>
      values.size == given.size && (values.zip given).all fun (value, given) => fits value given
    | .obj _, .obj _ =>
      (fields spec).length == (fields recorded).length && (fields spec).all fun (name, value) =>
        ((recorded.getObjVal? name).toOption.map (fits value)).getD false
    | .str text, .num given =>
      match (text.dropPrefix? "formal-float:").bind (·.toNat?) with
      | some bits => given.toFloat == Float.ofBits bits.toUInt64
      | none => false
    | _, _ => spec == recorded

structure Logged (α : Type) where
  action : Option α
  state : Option Json

inductive Explained (σ α : Type) where
  | via (path : List (α × σ))
  | tooMany (step : Nat)

def explain {σ α : Type} (view : View σ) (equal : Option (DecidableEq σ)) (candidates : List α)
    (budget : Nat) (init : σ) (step : σ → α → σ) (steps : List (Logged α)) :
    ExceptT String (ST Unit) (Explained σ α) := do
  let searching := steps.any (·.action.isNone)
  let mut paths : Array (List (α × σ)) := #[[]]
  let mut taken := 0
  for (logged, place) in steps.zipIdx do
    if logged.action.isNone && candidates.isEmpty then
      throw s!"step {place} names no action, and the list of actions to try is empty"
    let mut next := #[]
    let mut seen : Std.HashMap String (List σ) := {}
    let mut rejected := none
    for path in paths do
      let state := (path.head?.map (·.2)).getD init
      for action in (logged.action.map ([·])).getD candidates do
        let reached ← view.keep (step state action)
        let path := (action, reached) :: path
        if searching then
          if logged.action.isNone || paths.size > 1 then
            taken := taken + 1
            if taken > budget then return .tooMany place
          let shown ← view.json reached logged.state
          if let some recorded := logged.state then
            unless fits shown recorded do
              rejected := rejected <|> some path
              continue
          if let some equal := equal then
            let key := shown.compress
            let alike := seen.getD key []
            if alike.any fun other => (equal other reached).decide then continue
            seen := seen.insert key (reached :: alike)
        next := next.push path
    if next.isEmpty then return .via (rejected.getD []).reverse
    paths := next
  return .via (paths[0]?.getD []).reverse

def logged {α : Type} [FromJson α] (actions recorded : String) :
    Except (String × String) (List (Logged α)) := do
  let first (step : Json) := step.getArr?.toOption.bind (·[0]?)
  let actions ← (Json.parse actions >>= (·.getArr?)).mapError (("unread", ·))
  let recorded ← (Json.parse recorded >>= (·.getArr?)).mapError (("misread", ·))
  (actions.zip recorded).toList.mapM fun (action, state) => do
    let action ← ((first action).mapM fromJson?).mapError (("unread", ·))
    return { action, state := first state }

def report {σ α : Type} [FromJson α] [ToJson α] (view : View σ)
    (equal : Option (DecidableEq σ)) (candidates : List α) (budget : Nat) (init : σ)
    (step : σ → α → σ) (actions recorded : String) : IO Unit := do
  let answer := do
    let steps ← logged (α := α) actions recorded
    let found ← (run (explain view equal candidates budget init step steps).run).mapError
      (("misread", ·))
    match found with
    | .tooMany place => return [("too_many", toJson place)]
    | .via path =>
      let shown ← ((path.zip steps).mapM fun ((reached : α × σ), (logged : Logged α)) =>
        view.json reached.2 logged.state).mapError (("misread", ·))
      return [("states", toJson shown), ("taken", toJson (path.map (Prod.fst (α := α) (β := σ))))]
  let answer := match answer with
    | .ok answer => answer
    | .error (kind, reason) => [(kind, Json.str reason)]
  IO.println s!"formal-trace {(Json.mkObj answer).compress}"

end FormalTrace
