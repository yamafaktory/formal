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

structure Part (α : Type) where
  name : String
  optional : Bool
  json : Show α

def plain {α : Type} [ToJson α] : Show α := fun value _ => pure (toJson value)

abbrev Table (α β : Type) := ST.Ref Unit (Std.HashMap UInt64 (List (α × β)))

def run {α : Type} (action : ST Unit α) : α :=
  match action (ST.Internal.Void.mk ()) with
  | .mk value _ => value

def recalled {α β : Type} [DecidableEq α] (hash : α → UInt64) (keep : β → ST Unit β)
    (table : Table α β) (f : α → β) (x : α) : β :=
  run do
    let key := hash x
    let seen := (← table.get).getD key []
    if let some (_, y) := seen.find? (·.1 = x) then return y
    let y ← keep (f x)
    table.modify fun kept => kept.insert key ((x, y) :: kept.getD key [])
    return y

@[implemented_by recalled]
def lookup {α β : Type} [DecidableEq α] (_hash : α → UInt64) (_keep : β → ST Unit β)
    (_table : Table α β) (f : α → β) (x : α) : β :=
  f x

def tabled {α β : Type} [DecidableEq α] (hash : α → UInt64) (keep : β → ST Unit β)
    (f : α → β) : ST Unit (α → β) := do
  let table ← ST.mkRef {}
  return lookup hash keep table f

def untabled {α : Type} (value : α) : ST Unit α := pure value

def keptList {α : Type} (keep : α → ST Unit α) (values : List α) : ST Unit (List α) :=
  values.mapM keep

def alike {α : Type} (_ : α) : UInt64 := 0

def pointwise {α β : Type} [FromJson α] [ToJson α] (path : String) (value : Show β) :
    Show (α → β) :=
  fun f recorded => do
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
        pure (Json.arr #[argument, ← value (f x) (some result)])
      | other => throw s!"{path}: expected an [argument, value] pair, got {other.compress}"
    pure (Json.mkObj [("formal-function", Json.arr pairs)])

def both {α β : Type} (first : Show α) (second : Show β) : Show (α × β) :=
  fun (a, b) recorded => do
    let item (i : Nat) := recorded.bind fun j => j.getArr?.toOption.bind (·[i]?)
    pure (Json.arr #[← first a (item 0), ← second b (item 1)])

def along {α β : Type} (name : String) (optional : Bool) (get : α → β) (part : Show β) : Part α :=
  ⟨name, optional, fun value => part (get value)⟩

def structured {α : Type} (parts : List (Part α)) : Show α :=
  fun value recorded => do
    let shown ← parts.mapM fun part => do
      let field := recorded.bind fun j => (j.getObjVal? part.name).toOption
      pure (part.name, ← part.json value field)
    let optional := (parts.filter (·.optional)).map (·.name)
    pure (Json.mkObj [("formal-structure", Json.mkObj shown), ("optional", toJson optional)])

def instance? (name : Name) (type : Expr) : MetaM (Option Expr) := do
  if let some found ← synthInstance? (← mkAppM name #[type]) then return some found
  synthInstance? (← mkAppM name #[← whnf type])

def ownStructure? (whole : Expr) : MetaM (Option Name) := do
  let some name := whole.getAppFn.constName? | return none
  let own := isStructure (← getEnv) name && ((← getEnv).getModuleIdxFor? name).isNone
  return if own then some name else none

def dataFields (whole : Expr) (name : Name) : MetaM (Array (Name × Expr × Expr)) :=
  withLocalDeclD `value whole fun value => do
    let fields := getStructureFieldsFlattened (← getEnv) name (includeSubobjectFields := false)
    fields.filterMapM fun field => do
      let projected ← mkProjection value field
      if ← isProof projected then return none
      return some (field, ← inferType projected, ← mkLambdaFVars #[value] projected)

mutual

partial def view (type : Expr) (path : String) (within : List Expr) : MetaM Expr := do
  let json ← instance? ``ToJson type
  let whole ← whnf type
  if let some name ← ownStructure? whole then
    if !within.contains whole then
      try return ← fieldwise whole name path (whole :: within)
      catch e => if json.isNone then throw e
  if whole.isAppOfArity ``Prod 2 then
    try
      let first ← view whole.getAppArgs[0]! path within
      let second ← view whole.getAppArgs[1]! path within
      return ← mkAppM ``both #[first, second]
    catch e => if json.isNone then throw e
  if let some json := json then return ← mkAppOptM ``plain #[type, json]
  if let .forallE _ argument result _ := whole then
    unless result.hasLooseBVars do
      let some read ← instance? ``FromJson argument
        | throwError "formal cannot read an argument of {path}: Lean derives no JSON for {argument}"
      let some print ← instance? ``ToJson argument
        | throwError "formal cannot print arguments of {path}: Lean derives no JSON for {argument}"
      let value ← view result path within
      return ← mkAppOptM ``pointwise #[argument, result, read, print, toExpr path, value]
  let place := if path.isEmpty then "the state" else path
  throwError "formal cannot print {place}: Lean derives no JSON for {type}"

partial def fieldwise (whole : Expr) (name : Name) (path : String) (within : List Expr) :
    MetaM Expr := do
  let parts ← (← dataFields whole name).mapM fun (field, type, get) => do
    let .str _ text := field | throwError "formal cannot name the field {field}"
    let key := (text.dropEndWhile (· == '?')).copy
    let inner := if path.isEmpty then key else s!"{path}.{key}"
    if type.hasFVar then throwError "formal cannot print {inner}: its type needs another field"
    let optional := key != text && (← whnf type).isAppOf ``Option
    mkAppM ``along #[toExpr key, toExpr optional, get, ← view type inner within]
  mkAppOptM ``structured #[whole, ← mkListLit (← mkAppM ``Part #[whole]) parts.toList]

end

def rebuilt (whole : Expr) (info : InductiveVal) (keeps : List (Name × Nat × Expr)) :
    MetaM Expr := do
  let levels := whole.getAppFn.constLevels!
  let params := whole.getAppArgs
  let answer ← mkAppM ``ST #[mkConst ``Unit, whole]
  withLocalDeclD `state whole fun state => do
    let minors ← info.ctors.mapM fun name => do
      let made := mkAppN (mkConst name levels) params
      forallTelescope (← inferType made) fun fields _ => do
        let rec go (values : Array Expr) : List (Name × Nat × Expr) → MetaM Expr
          | [] => mkAppOptM ``Pure.pure #[mkApp (mkConst ``ST) (mkConst ``Unit), none, whole,
              mkAppN made values]
          | (at_, i, keep) :: rest => do
            if at_ != name then return ← go values rest
            withLocalDeclD `kept (← inferType fields[i]!) fun kept => do
              let next ← mkLambdaFVars #[kept] (← go (values.set! i kept) rest)
              mkAppM ``Bind.bind #[mkApp keep fields[i]!, next]
        mkLambdaFVars fields (← go fields keeps)
    let motive ← mkLambdaFVars #[state] answer
    let cases := mkConst (mkCasesOnName info.name) (Level.one :: levels)
    let body := mkAppN cases (params ++ #[motive, state] ++ minors.toArray)
    let keep ← mkLambdaFVars #[state] body
    check keep
    return keep

partial def keeper? (type : Expr) (within : List Expr) : MetaM (Option Expr) := do
  let whole ← whnf type
  if let .forallE _ argument result _ := whole then
    if result.hasLooseBVars then return none
    let some equal ← instance? ``DecidableEq argument | return none
    let hash ← match ← instance? ``Hashable argument with
      | some found => mkAppOptM ``Hashable.hash #[argument, found]
      | none => mkAppOptM ``alike #[argument]
    let keep := (← keeper? result within).getD (← mkAppOptM ``untabled #[result])
    return some (← mkAppOptM ``tabled #[argument, result, equal, hash, keep])
  if whole.isAppOfArity ``List 1 then
    let some keep ← keeper? whole.getAppArgs[0]! within | return none
    return some (← mkAppM ``keptList #[keep])
  let some name := whole.getAppFn.constName? | return none
  let some (.inductInfo info) := (← getEnv).find? name | return none
  let own := ((← getEnv).getModuleIdxFor? name).isNone ||
    [``Prod, ``Option, ``Sum, ``Except].contains name
  if !own || info.numIndices != 0 || within.contains whole then return none
  let mut held := []
  for ctor in info.ctors do
    let made := mkAppN (mkConst ctor whole.getAppFn.constLevels!) whole.getAppArgs
    let types ← forallTelescope (← inferType made) fun fields _ => fields.mapM (inferType ·)
    for (type, i) in types.toList.zipIdx do
      if type.hasFVar then continue
      if let some keep ← keeper? type (whole :: within) then held := held ++ [(ctor, i, keep)]
  let mut found := none
  let mut kept := []
  for one in held do
    try
      found := some (← rebuilt whole info (kept ++ [one]))
      kept := kept ++ [one]
    catch _ => pure ()
  return found

elab "formal_view% " state:term : term => do
  let type ← instantiateMVars (← inferType (← Term.elabTermAndSynthesize state none))
  view type "" []

elab "formal_keep% " state:term : term => do
  let type ← instantiateMVars (← inferType (← Term.elabTermAndSynthesize state none))
  match ← keeper? type [] with
  | some keep => return keep
  | none => mkAppOptM ``untabled #[type]

elab "formal_equal% " state:term : term => do
  let type ← instantiateMVars (← inferType (← Term.elabTermAndSynthesize state none))
  let equal ← mkAppM ``DecidableEq #[type]
  match ← synthInstance? equal with
  | some found => mkAppM ``some #[found]
  | none => mkAppOptM ``none #[equal]

def folded {σ α : Type} (keep : σ → ST Unit σ) (init : σ) (step : σ → α → σ)
    (actions : List α) : σ :=
  run (actions.foldlM (fun state action => keep (step state action)) init)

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

def explain {σ α : Type} (view : Show σ) (keep : σ → ST Unit σ)
    (equal : Option (DecidableEq σ)) (candidates : List α) (budget : Nat) (init : σ)
    (step : σ → α → σ) (steps : List (Logged α)) :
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
        let reached ← keep (step state action)
        let path := (action, reached) :: path
        if searching then
          if logged.action.isNone || paths.size > 1 then
            taken := taken + 1
            if taken > budget then return .tooMany place
          let shown ← view reached logged.state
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

def report {σ α : Type} [FromJson α] [ToJson α] (view : Show σ)
    (keep : σ → ST Unit σ) (equal : Option (DecidableEq σ)) (candidates : List α)
    (budget : Nat) (init : σ)
    (step : σ → α → σ) (actions recorded : String) : IO Unit := do
  let answer := do
    let steps ← logged (α := α) actions recorded
    let found ← (run (explain view keep equal candidates budget init step steps).run).mapError
      (("misread", ·))
    match found with
    | .tooMany place => return [("too_many", toJson place)]
    | .via path =>
      let shown ← ((path.zip steps).mapM fun ((reached : α × σ), (logged : Logged α)) =>
        view reached.2 logged.state).mapError (("misread", ·))
      return [("states", toJson shown), ("taken", toJson (path.map (Prod.fst (α := α) (β := σ))))]
  let answer := match answer with
    | .ok answer => answer
    | .error (kind, reason) => [(kind, Json.str reason)]
  IO.println s!"formal-trace {(Json.mkObj answer).compress}"

open Command in
elab "#formal_fold " fold:ident init:ident step:ident : command =>
    withScope (fun scope => { scope with opts := scope.opts.setBool `Elab.async false }) <|
    liftTermElabM do
  let saved ← getEnv
  try
    let fold ← realizeGlobalConstNoOverload fold
    let init ← mkConstWithLevelParams (← realizeGlobalConstNoOverload init)
    let step ← mkConstWithLevelParams (← realizeGlobalConstNoOverload step)
    let some keep ← keeper? (← inferType init) [] | return
    let mut kept := fold ++ `formal_kept
    while (← getEnv).contains kept do kept := kept.str "next"
    addAndCompile <| .defnDecl {
      name := kept, levelParams := [], type := (← getConstInfo fold).type
      value := ← mkAppM ``folded #[keep, init, step], hints := .abbrev, safety := .safe }
    setEnv (← ofExcept (Compiler.setImplementedBy (← getEnv) fold kept))
  catch _ => setEnv saved

open Command in
def ownNames : CommandElabM (Array Name) := do
  let names := (← getEnv).constants.foldStage2 (fun names name _ => names.push name) #[]
  let own := fun (name : Name) =>
    let name := (privateToUserName? name).getD name
    !name.isInternalDetail && name.getRoot != `FormalRefute && name.getRoot != `Temporal
  return (names.filter own).qsort Name.lt

def drawsAlone (info : InductiveVal) : Bool :=
  !info.isRec && info.numNested == 0 && info.all.length == 1 && info.numIndices == 0 &&
    info.numParams == 0 && info.type.isSort && !info.type.isProp

open Command in
def derive (type : Name) (handler : Name) : CommandElabM Unit := do
  let known ← liftTermElabM do
    try return (← synthInstance? (← mkAppM handler #[mkConst type])).isSome catch _ => return true
  if known then return
  let handler ← `(Parser.Command.derivingClass| $(mkCIdent handler):ident)
  elabCommand (← `(#formal_try deriving instance $handler for $(mkCIdent type)))

def decide? (name : Name) (info : DefinitionVal) : TermElabM Bool := do
  let levels := info.levelParams.map mkLevelParam
  let some (type, value) ← forallTelescope info.type fun args result => do
      if args.isEmpty || !result.isProp then return none
      let condition := mkAppN (mkConst name levels) args
      let goal ← mkAppM ``Decidable #[condition]
      if (← synthInstance? goal).isSome then return none
      let made ← Term.withoutErrToSorry <| Term.elabTermEnsuringType
        (← `(by delta $(mkCIdent name); first | infer_instance | (split <;> infer_instance))) goal
      Term.synthesizeSyntheticMVarsNoPostponing
      let made ← instantiateMVars made
      if made.hasSorry || made.hasMVar then return none
      return some (← mkForallFVars args goal, ← mkLambdaFVars args made)
    | return false
  let instance_ := name ++ `formal_decides
  addAndCompile <| .defnDecl {
    name := instance_, levelParams := info.levelParams, type, value
    hints := .abbrev, safety := .safe }
  addInstance instance_ .global (eval_prio low)
  return true

open Command in
elab "#formal_searchable" : command =>
    withScope (fun scope => { scope with opts := scope.opts.setBool `Elab.async false }) do
  let names ← ownNames
  let env ← getEnv
  let types := names.filter fun name => match env.find? name with
    | some (.inductInfo info) => drawsAlone info
    | _ => false
  for _ in [0:4] do
    for type in types do
      for handler in [``Repr, `Plausible.Shrinkable, `Plausible.Arbitrary] do
        derive type handler
  for _ in [0:4] do
    let mut found := false
    for name in names do
      let some (.defnInfo info) := env.find? name | continue
      let before ← get
      try
        if ← liftTermElabM (decide? name info) then found := true
      catch _ => set before
    unless found do break

end FormalTrace
