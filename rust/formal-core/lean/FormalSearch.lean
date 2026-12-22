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
  forallTelescope (← getConstInfoCtor ctor).type fun fields _ =>
    fields.mapM fun field => do
      withReducible <| reduce (← inferType field) (explicitOnly := false) (skipTypes := false)

partial def nesting (known : NameMap Nat) (type : Expr) : Nat :=
  match type.getAppFn.constName? with
  | some name =>
    let inside := (type.getAppArgs.map (nesting known)).foldl max 0
    if name == ``List || name == ``Array then inside + 1
    else if name == ``String then 1 else max inside ((known.find? name).getD 0)
  | none => 0

open Command in
def has (cls type : Name) : CommandElabM Bool := liftTermElabM do
  try return (← synthInstance? (← mkAppM cls #[mkConst type])).isSome catch _ => return false

open Command in
def derive (types : List Name) (cls : Name) : CommandElabM Unit := do
  let handler ← `(Parser.Command.derivingClass| $(mkCIdent cls):ident)
  let types := (types.map mkCIdent).toArray
  elabCommand (← `(deriving instance $handler for $types,*))

open Command in
def drawOne (made : Array Name) (draws : List (Name × Term)) (all : List Name) :
    CommandElabM Term := do
  let mut each : Array Term := #[]
  for ctor in made do
    let mut body ← `(pure $(mkCIdent ctor))
    for _ in ← liftTermElabM (fieldsOf ctor) do
      body ← `(($body) <*> $(mkIdent `Plausible.Arbitrary.arbitrary))
    each := each.push body
  let lost ← `(throw $(mkIdent `Plausible.Gen.genericFailure))
  let mut drawn ← `(do
    let turn ← ($(mkIdent `Plausible.Gen.choose) Nat 0 $(quote (made.size - 1)) (Nat.zero_le _))
    (([$[($each)],*] : List ($(mkIdent `Plausible.Gen) _))[turn.val]?).getD $lost)
  for other in all do
    let inner := (draws.lookup other).getD lost
    drawn ← `(letI : $(mkIdent `Plausible.Arbitrary) $(mkCIdent other) := ⟨$inner⟩; $drawn)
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
  let all ← info.all.filterM fun type => return !(← has `Plausible.Arbitrary type)
  let called (type part : Name) := mkIdent (type ++ part)
  let root (type part : Name) := mkIdent (rootNamespace ++ type ++ part)
  let gen := mkIdent `Plausible.Gen
  let arbitrary := mkIdent `Plausible.Arbitrary
  let resize := mkIdent `Plausible.Gen.resize
  let mut ended : List (Name × Term) := []
  for nested in [false, true] do
    for _ in all do
      for type in all do
        if (ended.lookup type).isSome then continue
        let left := all.filter fun other => (ended.lookup other).isNone
        let made ← liftTermElabM (least type left nested)
        if made.isEmpty then continue
        elabCommand (← `(def $(root type `formalLeast) : $gen $(mkCIdent type) :=
          letI : ∀ β, $(mkIdent `Plausible.Arbitrary) (Option β) := fun _ => ⟨pure none⟩
          $resize (fun _ => 0) $(← drawOne made ended all)))
        ended := (type, ⟨(called type `formalLeast).raw⟩) :: ended
  let nested := info.numNested != 0
  let depth := mkIdent `depth
  let deeper ← all.mapM fun other =>
    return (other, ← `($(called other `formalGrow) $depth))
  let defs ← all.toArray.mapM fun type => do
    let made := (← getConstInfoInduct type).ctors.toArray
    let drawn ← drawOne made deeper all
    let drawn ← if nested then `(
      letI : ∀ (β : Type) [$arbitrary β], $arbitrary (List β) := fun β _ => ⟨do
        let length ← ($(mkIdent `Plausible.Gen.choose) Nat 0 (2 * $depth) (Nat.zero_le _))
        (List.range length.val).mapM fun _ => ($(mkIdent `Plausible.Arbitrary.arbitrary) : $gen β)⟩
      letI : ∀ (β : Type) [$arbitrary β], $arbitrary (Array β) := fun β _ =>
        ⟨List.toArray <$> ($(mkIdent `Plausible.Arbitrary.arbitrary) : $gen (List β))⟩
      $drawn) else pure drawn
    `(command| def $(root type `formalGrow) : Nat → $gen $(mkCIdent type)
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
    elabCommand (← `(instance : $(mkIdent `Plausible.Arbitrary) $(mkCIdent type) :=
      ⟨$(mkIdent `Plausible.Gen.getSize) >>= fun size =>
        $(called type `formalGrow) (min $levels (Nat.log2 (size + 1)))⟩))

open Command in
def print (all : List Name) : CommandElabM Unit := do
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
        body ← `(letI : Repr $(mkCIdent other) := ⟨fun x _ => $(shown other) x⟩; $body)
      `(Parser.Term.matchAltExpr| | $(mkCIdent ctor) $names* => $body)
    `(command| partial def $(mkIdent (rootNamespace ++ type ++ `formalShow)):ident :
      $(mkCIdent type) → Std.Format := fun x => match x with $cases:matchAlt*)
  elabCommand (← `(mutual $defs* end))
  for type in all do
    elabCommand (← `(instance : Repr $(mkCIdent type) := ⟨fun x _ => $(shown type) x⟩))

open Command in
def sample (type : Name) : CommandElabM Unit := do
  let samples := type ++ `samples
  let named := type ++ `formalSampled
  if (← getEnv).contains named || !(← getEnv).contains samples then return
  if ← has `Plausible.Arbitrary type then
    discard <| attempt do elabCommand (← `(instance (priority := high)
      $(mkIdent (rootNamespace ++ named)):ident :
        $(mkIdent `Plausible.Arbitrary) $(mkCIdent type) :=
      ⟨$(mkIdent `FormalRefute.withSamples) $(mkCIdent samples)⟩))

open Command in
elab "#formal_unsampled " type:ident command:command : command => do
  unless (← getEnv).contains (type.getId ++ `formalSampled) do elabCommand command

open Command in
def draw (info : InductiveVal) (nests keys : Nat) : CommandElabM Bool := do
  let type := info.name
  let arbitrary := `Plausible.Arbitrary
  let mut found := false
  if !info.isRec then
    let plain ← liftTermElabM <| info.ctors.allM fun ctor => return (← fieldsOf ctor).isEmpty
    if plain && !(← has `FormalRefute.Keys type) then
      let each := (info.ctors.map fun ctor => (⟨(mkCIdent ctor).raw⟩ : Term)).toArray
      found := (← attempt do elabCommand (← `(instance : $(mkIdent `FormalRefute.Keys)
        $(mkCIdent type) := ⟨[$each,*], none⟩))) || found
  unless ← has ``DecidableEq type do
    found := (← attempt (derive [type] ``DecidableEq)) || found
  unless ← has ``Repr type do
    let unprinted ← info.all.filterM fun other => return !(← has ``Repr other)
    found := (← attempt (derive unprinted ``Repr) <||> attempt (print unprinted)) || found
  unless ← has `Plausible.Shrinkable type do
    let shrinks ← attempt (derive [type] `Plausible.Shrinkable) <||> attempt do
      elabCommand (← `(instance : $(mkIdent `Plausible.Shrinkable) $(mkCIdent type) :=
        ⟨fun _ => []⟩))
    found := shrinks || found
  if ← has arbitrary type then return found
  if info.isRec || info.all.length > 1 then return (← attempt (grow info keys)) || found
  unless ← attempt (derive [type] arbitrary) do return found
  if nests ≥ 3 then
    discard <| attempt do elabCommand (← `(instance (priority := high) :
      $(mkIdent arbitrary) $(mkCIdent type) := ⟨$(mkIdent `Plausible.Gen.resize)
        (fun size => min 16 (2 ^ ((Nat.log2 size + 1) / 2)))
        $(mkIdent `Plausible.Arbitrary.arbitrary)⟩))
  return true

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

open Command in
elab "#formal_searchable" : command =>
    withScope (fun scope => { scope with opts := scope.opts.setBool `Elab.async false }) do
  let names ← ownNames
  let env ← getEnv
  let types := names.filterMap fun name => match env.find? name with
    | some (.inductInfo info) =>
      if info.numParams == 0 && info.numIndices == 0 && info.type.isSort && !info.type.isProp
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
  for _ in names do
    let mut found := false
    for name in names do
      let some (.defnInfo info) := env.find? name | continue
      let before ← get
      try
        if ← liftTermElabM (decide? name info) then found := true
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
