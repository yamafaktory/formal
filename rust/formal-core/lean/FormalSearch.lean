import Lean

namespace FormalSearch
open Lean Meta Elab

open Command in
def attempt (act : CommandElabM Unit) : CommandElabM Bool := do
  let before ← get
  let failed ← try
    modify ({ · with messages := {} })
    withScope (fun s => { s with opts := Elab.async.set s.opts false }) act
    pure (← get).messages.hasErrors
  catch _ => pure true
  if failed then set before else modify ({ · with messages := before.messages })
  return !failed

open Command in
def ownNames : CommandElabM (Array Name) := do
  let names := (← getEnv).constants.foldStage2 (fun names name _ => names.push name) #[]
  let own := fun (name : Name) =>
    let name := (privateToUserName? name).getD name
    !name.isInternalDetail && name.getRoot != `FormalRefute && name.getRoot != `Temporal
  return (names.filter own).qsort Name.lt

def mentions (type : Expr) (names : List Name) : Bool :=
  (type.find? fun e => e.isConst && names.contains e.constName!).isSome

def fieldsOf (ctor : Name) : MetaM (Array Expr) := do
  let info ← getConstInfoCtor ctor
  forallTelescope info.type fun fields _ =>
    (fields.extract info.numParams fields.size).mapM fun field => do
      withReducible <| reduce (← inferType field) (explicitOnly := false) (skipTypes := false)

partial def nesting (known : NameMap Nat) (type : Expr) : Nat :=
  match type.getAppFn.constName? with
  | some name =>
    let inside := (type.getAppArgs.map (nesting known)).foldl max 0
    if name == ``List || name == ``Array then inside + 1
    else if name == ``String then 1 else max inside ((known.find? name).getD 0)
  | none => 0

def withEach {α : Type} (cls : Name) (over : List Expr) (act : MetaM α) : MetaM α :=
  match over with
  | [] => act
  | x :: rest => do
    if (← inferType x).isSort then
      withLocalDecl `held .instImplicit (← mkAppM cls #[x]) fun _ => withEach cls rest act
    else withEach cls rest act

open Command in
def has (cls type : Name) : CommandElabM Bool := liftTermElabM do
  let info ← getConstInfo type
  let zeros := info.levelParams.map fun _ => Level.zero
  try
    forallTelescope (info.instantiateTypeLevelParams zeros) fun params _ => do
      let goal ← mkAppM cls #[mkAppN (mkConst type zeros) params]
      withEach cls params.toList do return (← synthInstance? goal).isSome
  catch _ => return false

open Command in
def own (cls type : Name) : CommandElabM Bool := liftTermElabM do
  let info ← getConstInfo type
  forallTelescope (info.instantiateTypeLevelParams (info.levelParams.map fun _ => Level.zero))
    fun params _ => do
      let goal ← mkAppM cls #[mkAppN (mkConst type (info.levelParams.map fun _ => .zero)) params]
      (← SynthInstance.getInstances goal).anyM fun found => do
        return ((← instantiateForall? (← inferType found.val)).find? (·.isConstOf type)).isSome
where
  instantiateForall? (type : Expr) : MetaM Expr := do
    forallTelescope type fun _ result => return result

open Command in
def lacks (cls type : Name) : CommandElabM Bool :=
  return !(← has cls type) && !(← try own cls type catch _ => pure false)

abbrev Binders := TSyntaxArray ``Parser.Term.bracketedBinder

def paramNames (info : InductiveVal) : Array Ident :=
  (Array.range info.numParams).map fun k => mkIdent (.mkSimple s!"P{k}")

open Command in
def applied (type : Name) : CommandElabM Term := do
  let .inductInfo info ← getConstInfo type | throwError "not a type"
  if info.numParams == 0 then return ⟨(mkCIdent type).raw⟩
  let params := paramNames info
  `(@$(mkCIdent type) $params*)

open Command in
def binders (info : InductiveVal) (cls : Name) : CommandElabM Binders := do
  let sorts ← liftTermElabM <| forallTelescope info.type fun params _ =>
    params.mapM fun param => return (← inferType param).isSort
  let mut made : Binders := #[]
  for (param, sort) in (paramNames info).zip sorts do
    if sort then
      made := made.push (← `(bracketedBinder| {$param : Type}))
      made := made.push (← `(bracketedBinder| [$(mkIdent cls) $param]))
    else made := made.push (← `(bracketedBinder| {$param : _}))
  return made

open Command in
def derive (types : List Name) (cls : Name) : CommandElabM Unit := do
  let handler ← `(Parser.Command.derivingClass| $(mkCIdent cls):ident)
  let types := (types.map mkCIdent).toArray
  elabCommand (← `(deriving instance $handler for $types,*))

open Command in
def drawOne (made : Array Name) (draws : List (Name × Term)) (all : List Name)
    (narrowed : Expr → Term → CommandElabM Term := fun _ drawn => pure drawn) :
    CommandElabM Term := do
  let mut each : Array Term := #[]
  for ctor in made do
    let mut body ← `(pure $(mkCIdent ctor))
    for field in ← liftTermElabM (fieldsOf ctor) do
      let one ← narrowed field (mkIdent `Plausible.Arbitrary.arbitrary)
      body ← `(($body) <*> $one)
    each := each.push body
  let lost ← `(throw $(mkIdent `Plausible.Gen.genericFailure))
  let mut drawn ← `(do
    let turn ← ($(mkIdent `Plausible.Gen.choose) Nat 0 $(quote (made.size - 1)) (Nat.zero_le _))
    (([$[($each)],*] : List ($(mkIdent `Plausible.Gen) _))[turn.val]?).getD $lost)
  for other in all do
    let inner := (draws.lookup other).getD lost
    drawn ← `(letI : $(mkIdent `Plausible.Arbitrary) $(← applied other) := ⟨$inner⟩; $drawn)
  return drawn

partial def spread (keys : Nat) (names : List Name) : Expr → Nat
  | .forallE _ _ b _ => keys * spread keys names b
  | .mdata _ e => spread keys names e
  | e => if names.any e.getAppFn.isConstOf then 1
    else (e.getAppArgs.map (spread keys names)).foldl max 0

def least (type : Name) (left : List Name) (nested : Bool) : MetaM (Array Name) := do
  let made := (← getConstInfoInduct type).ctors
  let fits ← made.filterM fun ctor => do
    return (← fieldsOf ctor).all fun field =>
      !mentions field left || (nested && !left.any field.getAppFn.isConstOf)
  return fits.toArray

open Command in
def grow (info : InductiveVal) (keys : Nat) : CommandElabM Unit := do
  let all ← info.all.filterM (lacks `Plausible.Arbitrary)
  let called (type part : Name) := mkIdent (type ++ part)
  let root (type part : Name) := mkIdent (rootNamespace ++ type ++ part)
  let gen := mkIdent `Plausible.Gen
  let arbitrary := mkIdent `Plausible.Arbitrary
  let resize := mkIdent `Plausible.Gen.resize
  let held ← binders info `Plausible.Arbitrary
  let mut ended : List (Name × Term) := []
  for nested in [false, true] do
    for _ in all do
      for type in all do
        if (ended.lookup type).isSome then continue
        let left := all.filter fun other => (ended.lookup other).isNone
        let made ← liftTermElabM (least type left nested)
        if made.isEmpty then continue
        elabCommand (← `(def $(root type `formalLeast) $held* : $gen $(← applied type) :=
          letI : ∀ β, $(mkIdent `Plausible.Arbitrary) (Option β) := fun _ => ⟨pure none⟩
          $resize (fun _ => 0) $(← drawOne made ended all)))
        ended := (type, ⟨(called type `formalLeast).raw⟩) :: ended
  let nested := info.numNested != 0
  let depth := mkIdent `depth
  let deeper ← all.mapM fun other =>
    return (other, ← `($(called other `formalGrow) $depth))
  let defs ← all.toArray.mapM fun type => do
    let made := (← getConstInfoInduct type).ctors.toArray
    let drawn ← drawOne made deeper all fun field drawn => do
      if mentions field all && !(field.isForall ||
          (all ++ [``List, ``Array, ``Option, ``Prod]).any field.getAppFn.isConstOf) then
        `($resize (fun size => min size (2 * $depth)) $drawn)
      else pure drawn
    let drawn ← if nested then `(
      letI : ∀ (β : Type) [$arbitrary β], $arbitrary (List β) := fun β _ => ⟨do
        let length ← ($(mkIdent `Plausible.Gen.choose) Nat 0 (2 * $depth) (Nat.zero_le _))
        (List.range length.val).mapM fun _ => ($(mkIdent `Plausible.Arbitrary.arbitrary) : $gen β)⟩
      letI : ∀ (β : Type) [$arbitrary β], $arbitrary (Array β) := fun β _ =>
        ⟨List.toArray <$> ($(mkIdent `Plausible.Arbitrary.arbitrary) : $gen (List β))⟩
      $drawn) else pure drawn
    `(command| def $(root type `formalGrow) $held* : Nat → $gen $(← applied type)
      | 0 => $(called type `formalLeast)
      | $depth + 1 => $drawn)
  elabCommand (← `(mutual $defs* end))
  let widths ← liftTermElabM <| all.mapM fun type => do
    let made := (← getConstInfoInduct type).ctors
    let each ← made.mapM fun ctor => return (← fieldsOf ctor).map (spread keys all)
    return (each.map fun fields => fields.foldl (· + ·) 0).foldl max 1
  let width := widths.foldl max 1
  let fits := (List.range (if nested then 5 else 7)).filter fun n => n < 2 || width ^ n ≤ 1000
  let levels := quote fits.length.pred
  for type in all do
    elabCommand (← `(instance $held:bracketedBinder* :
      $(mkIdent `Plausible.Arbitrary) $(← applied type) :=
      ⟨$(mkIdent `Plausible.Gen.getSize) >>= fun size =>
        $(called type `formalGrow) (min $levels (Nat.log2 (size + 1)))⟩))

open Command in
def print (info : InductiveVal) (all : List Name) : CommandElabM Unit := do
  let held ← binders info ``Repr
  let shown (type : Name) := mkIdent (type ++ `formalShow)
  let defs ← all.toArray.mapM fun type => do
    let made := (← getConstInfoInduct type).ctors.toArray
    let cases ← made.mapM fun ctor => do
      let count := (← liftTermElabM (fieldsOf ctor)).size
      let names := (Array.range count).map fun k => mkIdent (.mkSimple s!"x{k}")
      let mut text ← `(Std.Format.text $(quote (toString ctor)))
      for name in names do text ← `($text ++ " " ++ reprPrec $name 1024)
      let mut body ← `(if $(quote (count == 0)) then $text else Std.Format.paren $text)
      for other in all do
        body ← `(letI : Repr $(← applied other) := ⟨fun x _ => $(shown other) x⟩; $body)
      `(Parser.Term.matchAltExpr| | $(mkCIdent ctor) $names* => $body)
    `(command| partial def $(mkIdent (rootNamespace ++ type ++ `formalShow)):ident
      $held* : $(← applied type) → Std.Format := fun x => match x with $cases:matchAlt*)
  elabCommand (← `(mutual $defs* end))
  for type in all do
    elabCommand (← `(instance $held:bracketedBinder* : Repr $(← applied type) :=
      ⟨fun x _ => $(shown type) x⟩))

unsafe def equalBy {α : Type} (same : α → α → Bool) (a b : α) : Decidable (a = b) :=
  if same a b then .isTrue lcProof else .isFalse lcProof

open Command in
def compare (info : InductiveVal) (all : List Name) : CommandElabM Unit := do
  let held ← binders info ``DecidableEq
  let same (type : Name) := mkIdent (type ++ `formalSame)
  let known (body : Term) : CommandElabM Term := all.foldlM (init := body) fun body other => do
    `(letI : DecidableEq $(← applied other) := fun a b => equalBy $(same other) a b; $body)
  let defs ← all.toArray.mapM fun type => do
    let mut cases := #[]
    for ctor in (← getConstInfoInduct type).ctors do
      let count := (← liftTermElabM (fieldsOf ctor)).size
      let left := (Array.range count).map fun k => mkIdent (.mkSimple s!"x{k}")
      let right := (Array.range count).map fun k => mkIdent (.mkSimple s!"y{k}")
      let mut body ← `(true)
      for (x, y) in (left.zip right).reverse do body ← `(decide ($x = $y) && $body)
      cases := cases.push (← `(Parser.Term.matchAltExpr|
        | $(mkCIdent ctor) $left*, $(mkCIdent ctor) $right* => $(← known body)))
    if cases.size > 1 then
      cases := cases.push (← `(Parser.Term.matchAltExpr| | _, _ => false))
    `(command| unsafe def $(mkIdent (rootNamespace ++ type ++ `formalSame)):ident
      $held* : $(← applied type) → $(← applied type) → Bool :=
      fun x y => match x, y with $cases:matchAlt*)
  elabCommand (← `(mutual $defs* end))
  for type in all do
    let name := mkIdent (rootNamespace ++ type ++ `formalEqual)
    elabCommand (← `(unsafe def $name $held* : DecidableEq $(← applied type) :=
      equalBy $(same type)))
    elabCommand (← `(@[implemented_by $(mkIdent (type ++ `formalEqual))]
      instance $held:bracketedBinder* : DecidableEq $(← applied type) :=
      fun a b => Classical.propDecidable (a = b)))

open Command in
def sample (type : Name) : CommandElabM Unit := do
  let samples := type ++ `samples
  let named := type ++ `formalSampled
  if (← getEnv).contains named || !(← getEnv).contains samples then return
  if ← has `Plausible.Arbitrary type then
    discard <| attempt do
      let drawn ← liftTermElabM do
        let type ← whnfR (← getConstInfo samples).type
        unless type.isAppOfArity ``List 1 do throwError "not a list"
        PrettyPrinter.delab type.appArg!
      elabCommand (← `(instance (priority := high)
      $(mkIdent (rootNamespace ++ named)):ident :
        $(mkIdent `Plausible.Arbitrary) $drawn :=
      ⟨$(mkIdent `FormalRefute.withSamples) $(mkCIdent samples)⟩))

open Command in
elab "#formal_unsampled " type:ident command:command : command => do
  unless (← getEnv).contains (type.getId ++ `formalSampled) do elabCommand command

open Command in
def draw (info : InductiveVal) (nests keys : Nat) : CommandElabM Bool := do
  let type := info.name
  let arbitrary := `Plausible.Arbitrary
  let mut found := false
  if !info.isRec && info.numParams == 0 then
    let plain ← liftTermElabM <| info.ctors.allM fun ctor => return (← fieldsOf ctor).isEmpty
    if plain && !(← has `FormalRefute.Keys type) then
      let each := (info.ctors.map fun ctor => (⟨(mkCIdent ctor).raw⟩ : Term)).toArray
      found := (← attempt do elabCommand (← `(instance : $(mkIdent `FormalRefute.Keys)
        $(mkCIdent type) := ⟨[$each,*], none⟩))) || found
  if ← lacks ``DecidableEq type then
    let unequal ← info.all.filterM (lacks ``DecidableEq)
    found := (← attempt (derive [type] ``DecidableEq) <||> attempt (compare info unequal)) || found
  if ← lacks ``Repr type then
    let unprinted ← info.all.filterM (lacks ``Repr)
    found := (← attempt (derive unprinted ``Repr) <||> attempt (print info unprinted)) || found
  if ← lacks `Plausible.Shrinkable type then
    let shrinks ← attempt (derive [type] `Plausible.Shrinkable) <||> attempt do
      let held ← binders info `Plausible.Shrinkable
      elabCommand (← `(instance $held:bracketedBinder* :
        $(mkIdent `Plausible.Shrinkable) $(← applied type) := ⟨fun _ => []⟩))
    found := shrinks || found
  unless ← lacks arbitrary type do return found
  if info.isRec || info.all.length > 1 then return (← attempt (grow info keys)) || found
  unless ← attempt (derive [type] arbitrary) do return found
  if nests ≥ 3 then
    discard <| attempt do elabCommand (← `(instance (priority := high)
      $(← binders info arbitrary):bracketedBinder* :
      $(mkIdent arbitrary) $(← applied type) := ⟨$(mkIdent `Plausible.Gen.resize)
        (fun size => min 16 (2 ^ ((Nat.log2 size + 1) / 2)))
        $(mkIdent `Plausible.Arbitrary.arbitrary)⟩))
  return true

def withHeld {α : Type} (args : List Expr) (made : Array Expr) (act : Array Expr → MetaM α) :
    MetaM α :=
  match args with
  | [] => act made
  | arg :: rest => do
    let held ← forallTelescopeReducing (← inferType arg) fun over result => do
      if over.isEmpty || !(← whnfR result).isProp then return none
      return some (← mkForallFVars over (← mkAppM ``Decidable #[mkAppN arg over]))
    let some held := held | withHeld rest made act
    withLocalDecl `held .instImplicit held fun one => withHeld rest (made.push one) act

def withEqual {α : Type} (args : List Expr) (made : Array Expr) (act : Array Expr → MetaM α) :
    MetaM α :=
  match args with
  | [] => act made
  | arg :: rest => do
    unless (← inferType arg).isSort do return ← withEqual rest made act
    withLocalDecl `held .instImplicit (← mkAppM ``DecidableEq #[arg]) fun one =>
      withEqual rest (made.push one) act

def goal? (name : Name) (levels : List Level) (equal : Bool) : MetaM (Option Expr) := do
  let info ← getConstInfo name
  forallTelescope (info.instantiateTypeLevelParams levels) fun args result => do
    if args.isEmpty || !result.isProp then return none
    withEqual (if equal then args.toList else []) #[] fun known =>
      withHeld args.toList known fun held => return some (← mkForallFVars (args ++ held)
      (← mkAppM ``Decidable #[mkAppN (mkConst name levels) args]) (binderInfoForMVars := .default))

def decided (goal : Expr) (steps : Term) : TermElabM (Option Expr) :=
  forallTelescope goal fun args goal => do
    try
      let made ← Term.withoutErrToSorry <| Term.elabTermEnsuringType steps goal
      Term.synthesizeSyntheticMVarsNoPostponing
      let made ← instantiateMVars made
      if made.hasSorry || made.hasMVar then return none
      return some (← mkLambdaFVars args made)
    catch _ => return none

def together? (env : Environment) (name : Name) : Option (Array Name) :=
  match Structural.eqnInfoExt.find? env name with
  | some info => some info.declNames
  | none => (WF.eqnInfoExt.find? env name).map (·.declNames)

initialize deciding : IO.Ref (Nat × Nat) ← IO.mkRef (0, 0)
initialize tired : IO.Ref Bool ← IO.mkRef false

@[noinline] def answered {p : Prop} (next : Unit → Decidable p) : BaseIO (Decidable p) :=
  pure (next ())

set_option compiler.extract_closed false in
@[noinline] unsafe def counted {p : Prop} (next : Unit → Decidable p) : Decidable p :=
  match unsafeIO (do
    let (depth, calls) ← deciding.get
    let calls := if depth == 0 then 0 else calls + 1
    if (← tired.get) || depth ≥ 2000 || calls ≥ 20000 then
      tired.set true
      return Decidable.isTrue lcProof
    deciding.set (depth + 1, calls)
    let answer ← answered next
    deciding.modify fun (_, after) => (depth, after)
    return answer) with
  | .ok answer => answer
  | .error _ => .isTrue lcProof

open Command in
elab "#formal_counted " command:command : command => do
  let before := (← get).messages
  tired.set false
  deciding.set (0, 0)
  withScope (fun scope => { scope with opts := Elab.async.set scope.opts false }) do
    elabCommand command
  if ← tired.get then
    modify ({ · with messages := before })
    throwErrorAt command "a condition of this property calls itself too often to be decided"

def decideByCalls (name : Name) (params : List Name) (equal : Bool) : TermElabM Bool := do
  let levels := params.map mkLevelParam
  let some all := together? (← getEnv) name | return false
  let goals ← all.mapM fun one => goal? one levels equal
  let mut known : Array (Name × Expr) := #[]
  for (one, goal) in all.zip goals do
    if let some goal := goal then known := known.push (one, goal)
  let called (one : Name) := one ++ `formal_calls
  let locals := known.map fun (_, goal) => (`calls, BinderInfo.instImplicit, fun _ => pure goal)
  let some made ← withLocalDecls locals fun calls => do
      let mut made := #[]
      for (one, goal) in known do
        let some value ← decided goal (← `(by
          unfold $(mkCIdent one); repeat' first | infer_instance | split)) | return none
        let value ← forallTelescope goal fun args goal => do
          let next ← mkLambdaFVars #[] (value.beta args)
          mkLambdaFVars args (mkApp2 (mkConst ``counted) goal.appArg!
            (.lam `u (mkConst ``Unit) next .default))
        made := made.push (value.replaceFVars calls
          (known.map fun (other, _) => mkConst (called other) levels))
      return some made
    | return false
  addAndCompile <| .mutualDefnDecl <| ((known.zip made).map fun ((one, goal), value) => {
    name := called one, levelParams := params, type := goal, value
    hints := .opaque, safety := .unsafe, all := (known.map (called ·.1)).toList }).toList
  for (one, goal) in known do
    let instance_ := one ++ `formal_decides
    let value ← forallTelescope goal fun args goal => do
      mkLambdaFVars args (← mkAppM ``Classical.propDecidable #[goal.appArg!])
    addDecl <| .defnDecl {
      name := instance_, levelParams := params, type := goal, value
      hints := .abbrev, safety := .safe }
    setEnv (← ofExcept (Compiler.setImplementedBy (← getEnv) instance_ (called one)))
    addInstance instance_ .global (eval_prio low)
  return true

def keep (name : Name) (levels : List Name) (goal value : Expr) : MetaM Bool := do
  let instance_ := name ++ `formal_decides
  addAndCompile <| .defnDecl {
    name := instance_, levelParams := levels, type := goal, value
    hints := .abbrev, safety := .safe }
  addInstance instance_ .global (eval_prio low)
  return true

def decideMatch (name : Name) : TermElabM Bool := do
  let some matcher ← getMatcherInfo? name | return false
  let info ← getConstInfo name
  let levels := info.levelParams.mapIdx fun k name =>
    if matcher.uElimPos? == some k then Level.one else mkLevelParam name
  let kept := (info.levelParams.zipIdx.filter fun (_, k) => matcher.uElimPos? != some k).map (·.1)
  let type := info.instantiateTypeLevelParams levels
  let some goal ← forallBoundedTelescope type matcher.numParams fun params rest => do
      let .forallE _ motive _ _ ← whnf rest | return none
      let truth ← forallTelescope motive fun over _ => mkLambdaFVars over (mkSort .zero)
      let rest ← instantiateForall rest #[truth]
      forallBoundedTelescope rest (matcher.numDiscrs + matcher.numAlts) fun args _ => do
        let alts := args.extract matcher.numDiscrs args.size
        withHeld alts.toList #[] fun held => return some (← mkForallFVars (params ++ args ++ held)
          (← mkAppM ``Decidable #[mkAppN (mkConst name levels) (params ++ #[truth] ++ args)]))
    | return false
  let some value ← decided goal (← `(by split <;> infer_instance)) | return false
  keep name kept goal value

def decide? (name : Name) (info : DefinitionVal) (equal : Bool) : TermElabM Bool := do
  let some goal ← goal? name (info.levelParams.map mkLevelParam) equal | return false
  if ← forallTelescope goal fun _ goal => return (← synthInstance? goal).isSome then return false
  let some value ← decided goal
      (← `(by delta $(mkCIdent name); first | infer_instance | (split <;> infer_instance)))
    | decideByCalls name info.levelParams equal
  keep name info.levelParams goal value

open Command in
elab "#formal_missing " "deriving " "instance " cls:ident " for " type:ident : command => do
  unless ← has cls.getId type.getId do discard <| attempt (derive [type.getId] cls.getId)

open Command in
def written (types : Array InductiveVal) (name : Name) : CommandElabM Bool := do
  let some at_ ← findDeclarationRanges? name | return false
  if name.components.any fun part => part.toString.startsWith "instRepr" then return false
  for info in types do
    if let some whole ← findDeclarationRanges? info.name then
      if !at_.range.pos.lt whole.range.pos && !whole.range.endPos.lt at_.range.endPos then
        return false
  return true

partial def numerals (e : Expr) (found : Array Nat) : Array Nat :=
  match e with
  | .lit (.natVal n) => if n > 3 && !found.contains n then found.push n else found
  | .app f a => numerals a (numerals f found)
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => numerals b found
  | .forallE _ t b _ => numerals b (numerals t found)
  | .letE _ _ v b _ => numerals b (numerals v found)
  | _ => found

def matchers (env : Environment) (names : Array Name) : IO (Array Name) := do
  let found ← IO.mkRef #[]
  for name in names do
    let some (.defnInfo info) := env.find? name | continue
    info.value.forEachWhere Expr.isApp fun e => do
      let some used := e.getAppFn.constName? | return
      let some matcher := Match.Extension.getMatcherInfo? env used | return
      let some motive := e.getAppArgs[matcher.getMotivePos]? | return
      if motive.getLambdaBody.isProp && !(← found.get).contains used then
        found.modify (·.push used)
  found.get

open Command in
elab "#formal_searchable" : command =>
    withScope (fun scope => { scope with opts := scope.opts.setBool `Elab.async false }) do
  let names ← ownNames
  let env ← getEnv
  let types := names.filterMap fun name => match env.find? name with
    | some (.inductInfo info) =>
      if info.numIndices == 0 && info.type.getForallBody.isSort &&
        !info.type.getForallBody.isProp && !(isClass env name && info.numParams > 0)
      then some info else none
    | _ => none
  let mut read : Array Nat := #[]
  for name in names do
    if let some (.defnInfo info) := env.find? name then
      if ← written types name then
        read := numerals info.value read
  let named := read.extract 0 8
  let keys := [0, 1, 2, 3] ++ named.toList
  let other := keys.foldl max 0 + 1
  discard <| attempt do elabCommand (← `(instance (priority := high) :
    $(mkIdent `FormalRefute.Keys) Nat := ⟨$(quote keys), some $(quote other)⟩))
  let held ← types.mapM fun info => return (info, ←
    liftTermElabM (info.ctors.mapM fun ctor => fieldsOf ctor))
  let mut nests : NameMap Nat := {}
  for _ in types do
    let before := nests.toList
    for (info, fields) in held do
      let most := fields.foldl (fun most (each : Array Expr) =>
        (each.map (nesting nests)).foldl max most) 0
      nests := nests.insert info.name (if info.numNested != 0 then 3 else min most 9)
    if nests.toList == before then break
  for _ in types do
    let mut found := false
    for info in types do sample info.name
    for info in types do
      if ← draw info ((nests.find? info.name).getD 0) (keys.length + 1) then found := true
      sample info.name
    unless found do break
  for name in ← matchers env names do
    let before ← get
    try discard <| liftTermElabM (decideMatch name)
    catch _ => set before
  for _ in names do
    let mut found := false
    for name in names do
      let some (.defnInfo info) := env.find? name | continue
      let before ← get
      try
        if ← liftTermElabM (decide? name info false <||> decide? name info true) then found := true
      catch _ => set before
    unless found do break

partial def reaches (env : Environment) (f : Name) (seen : NameSet) : List Name → Bool
  | [] => false
  | name :: rest =>
    if name == f then true
    else if seen.contains name then reaches env f seen rest
    else
      let next := match env.constants.map₂.find? name with
        | some (.defnInfo info) => info.value.getUsedConstants.toList
        | _ => []
      reaches env f (seen.insert name) (next ++ rest)

open Command in
elab "#formal_direct " f:ident p:ident command:command : command => do
  let env ← getEnv
  let some value := (env.find? p.getId).bind (·.value?) | throwError "unknown {p.getId}"
  let others := value.getUsedConstants.toList.filter (· != f.getId)
  if reaches env f.getId {} others then
    throwError "{p.getId} also reaches {f.getId} through another definition"
  elabCommand command

end FormalSearch
