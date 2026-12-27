import FormalAudit
import LeanExport.Basic
import LeanExport.Parse

open Lean Elab Command

namespace FormalCheck

def exportedAlways : List Name :=
  [``Nat, ``Char.ofNat, ``String.ofList, ``Eq, `Quot, ``Quot.mk, ``Quot.lift, ``Quot.ind]

elab "#formal_export " nonce:str : command => do
  let env ← getEnv
  let locals := env.constants.map₂.toList
  let imported (n : Name) := (env.getModuleIdxFor? n).isSome
  let literals := exportedAlways.filter imported
  let seen : NameHashSet := locals.foldl (init := literals.foldl NameHashSet.insert {})
    fun seen (_, info) =>
      info.getUsedConstantsAsSet.toList.foldl (init := seen) fun seen n =>
        if imported n then seen.insert n else seen
  let recursors : NameMap NameSet := locals.foldl (init := {}) fun map (_, info) =>
    match info with
    | .recInfo v => v.all.foldl (init := map) fun map i =>
        map.insert i ((map.find? i).getD {} |>.insert v.name)
    | _ => map
  let buffer ← IO.mkRef {}
  let dump : LeanExport.M Unit := do
    LeanExport.dumpMetadata
    modify fun st => { st with visitedConstants := seen, recursorMap := recursors }
    for (name, _) in locals do
      modify fun st => { st with noMDataExprs := {} }
      LeanExport.dumpConstant name
  IO.withStdout (IO.FS.Stream.ofBuffer buffer) (LeanExport.M.run env dump)
  logInfo m!"formal-export {nonce.getString}\n{String.fromUTF8! (← buffer.get).data}"

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

partial def renamed (f : Name → Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => some (.const (f n) ls)
    | .proj s i b => some (.proj (f s) i (renamed f b))
    | _ => none

def renameInfo (f : Name → Name) : ConstantInfo → ConstantInfo
  | .axiomInfo v => .axiomInfo { v with name := f v.name, type := renamed f v.type }
  | .defnInfo v => .defnInfo { v with
      name := f v.name
      type := renamed f v.type
      value := renamed f v.value
      all := v.all.map f }
  | .thmInfo v => .thmInfo { v with
      name := f v.name
      type := renamed f v.type
      value := renamed f v.value
      all := v.all.map f }
  | .opaqueInfo v => .opaqueInfo { v with
      name := f v.name
      type := renamed f v.type
      value := renamed f v.value
      all := v.all.map f }
  | .quotInfo v => .quotInfo { v with name := f v.name, type := renamed f v.type }
  | .inductInfo v => .inductInfo { v with
      name := f v.name
      type := renamed f v.type
      all := v.all.map f
      ctors := v.ctors.map f }
  | .ctorInfo v => .ctorInfo { v with
      name := f v.name
      type := renamed f v.type
      induct := f v.induct }
  | .recInfo v => .recInfo { v with
      name := f v.name
      type := renamed f v.type
      all := v.all.map f
      rules := v.rules.map fun rule =>
        { rule with ctor := f rule.ctor, rhs := renamed f rule.rhs } }

def closure (fresh : Std.HashMap Name ConstantInfo) (roots : List Name) :
    Std.HashMap Name ConstantInfo := Id.run do
  let mut kept : Std.HashMap Name ConstantInfo := {}
  let mut todo := roots
  repeat
    match todo with
    | [] => break
    | name :: rest =>
      todo := rest
      if kept.contains name then continue
      let some info := fresh[name]? | continue
      kept := kept.insert name info
      todo := info.getUsedConstantsAsSet.toList ++ todo
      if let .inductInfo v := info then todo := v.all ++ v.ctors ++ todo
      if let .ctorInfo v := info then todo := v.induct :: todo
      if let .recInfo v := info then todo := v.all ++ todo
  return kept

def foreignAxioms (env : Kernel.Environment) (name : Name) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [name]
  let mut foreign := #[]
  repeat
    match todo with
    | [] => break
    | used :: rest =>
      todo := rest
      if seen.contains used then continue
      seen := seen.insert used
      match env.find? used with
      | some (.axiomInfo _) => unless standardAxioms.contains used do foreign := foreign.push used
      | some info => todo := info.getUsedConstantsAsSet.toList ++ todo
      | none => foreign := foreign.push used
  return foreign

def declared (env : Environment) (text : String) :
    IO (Std.HashMap Name ConstantInfo × Array Name) := do
  let stream := IO.FS.Stream.ofBuffer (← IO.mkRef { data := text.toUTF8 })
  let exported ← LeanExport.parseStream stream
  let here (n : Name) : Name :=
    match privateToUserName? n with
    | some user => if (env.getModuleIdxFor? n).isSome then n else mkPrivateName env user
    | none => n
  let known := env.toKernelEnv
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  let mut order := #[]
  for name in exported.constOrder do
    if let some info := exported.constMap[name]? then
      let name := here name
      if (known.find? name).isNone then
        fresh := fresh.insert name (renameInfo here info)
        order := order.push name
  return (fresh, order)

def problems (env : Environment) (fresh : Std.HashMap Name ConstantInfo) (order : Array Name)
    (within : Option Name) (scopes : List Name) (properties : List Name) :
    IO (Array String × Option (Kernel.Environment × List Name)) := do
  let ours (name : Name) : Bool :=
    let user := (privateToUserName? name).getD name
    within.all fun scope => scope.isPrefixOf user || !scopes.any (·.isPrefixOf user)
  let vouched := if properties.isEmpty then
      order.toList.filter fun name =>
        (fresh[name]?).any (fun info => !info.isUnsafe && !info.isPartial) && ours name
    else properties.map (· ++ `holds)
  let checked ← match (← (env.toKernelEnv.replay (closure fresh vouched)).toBaseIO) with
    | .ok checked => pure checked
    | .error e => return (#[s!"the kernel refuses it: {e}"], none)
  let mut found := #[]
  for property in properties do
    let holds := property ++ `holds
    match checked.find? holds, checked.find? property with
    | some (.thmInfo v), some stated =>
      unless v.levelParams.length == stated.levelParams.length &&
          v.type == mkConst property (v.levelParams.map mkLevelParam) do
        found := found.push s!"`{holds}` does not state `{property}`"
    | _, _ => found := found.push s!"there is no theorem `{holds}`"
  for name in vouched do
    let foreign := foreignAxioms checked name
    unless foreign.isEmpty do found := found.push s!"`{name}` rests on {foreign.toList}"
  return (found, some (checked, vouched))

def plainWord (text : String) : Bool :=
  match text.toList with
  | first :: rest => isIdFirst first && rest.all isIdRest
  | [] => false

def plainName : Name → Bool
  | .str parent text => plainWord text && plainName parent
  | .num parent _ => plainName parent
  | .anonymous => true

def plainBinder (name : Name) : Name :=
  match name.eraseMacroScopes with
  | .str .anonymous text => if plainWord text then name else `x
  | _ => `x

def withPlainBinders (type : Expr) : CoreM Expr :=
  Core.transform type (post := fun
    | .lam name type body info => return .done (.lam (plainBinder name) type body info)
    | .forallE name type body info => return .done (.forallE (plainBinder name) type body info)
    | .letE name type value body nondep =>
      return .done (.letE (plainBinder name) type value body nondep)
    | e => return .done e)

def readable (env : Environment) (levels : List Name) (type : Expr) : Bool :=
  levels.all (plainName ·.eraseMacroScopes) && type.getUsedConstants.all fun name =>
    (env.getModuleIdxFor? name).isSome || plainName ((privateToUserName? name).getD name)

def settled (read : Expr) : MetaM Bool := do
  if read.hasLevelMVar || read.hasSyntheticSorry then return false
  (← Meta.getMVars read).allM fun hole => do
    let type ← instantiateMVars (← hole.getType)
    return !type.hasExprMVar && (← Meta.isProp type)

def readsBack (levels : List Name) (type : Expr) (text : String) : MetaM Bool := do
  let .ok term := Parser.runParserCategory (← getEnv) `term text | return false
  if (term.find? (·.isOfKind ``Parser.Term.byTactic)).isSome then return false
  let before ← Core.getAndEmptyMessageLog
  let same ← Term.TermElabM.run' <| Term.withLevelNames levels <| Term.withoutErrToSorry <|
    withEnableInfoTree false <| withOptions (fun options =>
      options.set `exponentiation.threshold (0 : Nat) |>.set `shiftLeft.threshold (0 : Nat)) do
      let read ← Term.elabType term
      Term.synthesizeSyntheticMVarsNoPostponing
      let read ← instantiateMVars read
      if ← settled read then Meta.withReducibleAndInstances <| Meta.isDefEq read type
      else return false
  let failed := (← Core.getAndEmptyMessageLog).hasErrors
  Core.setMessageLog before
  return same && !failed

def within (heartbeats : Nat) (otherwise : α) (work : MetaM α) : MetaM α := do
  let log ← Core.getMessageLog
  tryCatchRuntimeEx
    (withCurrHeartbeats <| withTheReader Core.Context
      (fun context => { context with maxHeartbeats := heartbeats * 1000 }) work)
    fun _ => do
      Core.setMessageLog log
      return otherwise

def spelled (options : Options) (type : Expr) : MetaM (Option String) := do
  let text := toString (← withOptions (fun _ => options) (Meta.ppExpr type))
  return if text.startsWith "failed to pretty print" then none else some text

def shortest (deadline : Nat) (levels : List Name) (type : Expr) (options : List Options) :
    MetaM (Option String) := do
  unless readable (← getEnv) levels type do return none
  options.findSomeM? fun options => within 40000 none do
    if (← IO.monoMsNow) > deadline then return none
    let some text ← spelled options type | return none
    return if ← readsBack levels type text then some text else none

def unread (text : String) : String :=
  s!"{text} [Lean did not read this text back as the same statement]"

def statement (deadline : Nat) (levels : List Name) (type : Expr) :
    MetaM String := within 400000 (unread "…") do
  let type ← withPlainBinders type
  let short := (← getOptions).set `pp.maxSteps (20000 : Nat) |>.setBool `pp.deepTerms true
  let binders := short.setBool `pp.funBinderTypes true
  let numerals := binders.setBool `pp.numericTypes true
  let analyzed := binders.setBool `pp.analyze true |>.setBool `pp.analyze.trustOfNat false
    |>.setBool `pp.analyze.trustOfScientific false
  let explicit := binders.setBool `pp.explicit true |>.setBool `pp.proofs true
  let plain := explicit.setBool `pp.notation false
  let levelled := analyzed.setBool `pp.universes true
  let full := plain.setBool `pp.universes true
  let options := [short, binders, numerals, analyzed, explicit, plain, levelled, full]
  if let some text ← shortest deadline levels type options then return text
  let text ← within 40000 none (spelled full type)
  return unread (text.getD "…")

def withDeclared (env : Environment) (fresh : Std.HashMap Name ConstantInfo) :
    Except Kernel.Exception Environment :=
  fresh.toList.foldlM (init := env) fun env (name, info) => do
    if env.contains name || info.isUnsafe || info.isPartial then return env
    env.addDeclCore 0 0 (doCheck := false) (cancelTk? := none) <| match info with
      | .defnInfo v => .defnDecl v
      | _ => .axiomDecl { info.toConstantVal with isUnsafe := false }

def proved (env : Environment) (fresh : Std.HashMap Name ConstantInfo)
    (checked : Kernel.Environment) (vouched : List Name) : CommandElabM (Array Json) := do
  let plain (name : Name) := (privateToUserName? name).getD name
  let user (name : Name) := (plain name).toString
  let deadline := (← IO.monoMsNow) + 15000
  liftCoreM <| withEnv env do
    let mut shown := #[]
    for name in vouched do
      if let some (.thmInfo v) := checked.find? name then
        unless (plain name).isInternalDetail do
          let statement ← Meta.MetaM.run' (statement deadline v.levelParams v.type)
          let uses := v.type.getUsedConstants.filter fresh.contains
          shown := shown.push <| Json.mkObj [
            ("name", user name),
            ("statement", statement),
            ("uses", Json.arr (uses.map (Json.str ∘ user)))]
    return shown

def certificates : List Name := [``Nat.pow, ``Nat.div]

def recursorsOf (env : Environment) (roots : List Name) : NameMap NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut found : NameMap NameSet := {}
  let mut todo := roots ++ exportedAlways
  repeat
    match todo with
    | [] => break
    | name :: rest =>
      todo := rest
      if seen.contains name then continue
      seen := seen.insert name
      let some info := env.find? name | continue
      todo := info.getUsedConstantsAsSet.toList ++ todo
      match info with
      | .inductInfo v =>
        let mut recs : NameSet := {}
        for i in v.all do
          recs := recs.insert (i ++ `rec)
          let mut n := 1
          while env.contains (i ++ .mkSimple s!"rec_{n}") do
            recs := recs.insert (i ++ .mkSimple s!"rec_{n}")
            n := n + 1
        for i in v.all do found := found.insert i recs
        todo := v.all ++ v.ctors ++ recs.toList ++ todo
      | .ctorInfo v => todo := v.induct :: todo
      | .recInfo v =>
        todo := v.rules.foldl (fun acc r => r.rhs.getUsedConstants.toList ++ acc) v.all ++ todo
      | _ => pure ()
  return found

def fullExport (checked : Kernel.Environment) (roots : List Name) : IO String := do
  let env := Environment.ofKernelEnv checked
  let buffer ← IO.mkRef {}
  let dump : LeanExport.M Unit := do
    modify fun st => { st with recursorMap := recursorsOf env roots }
    LeanExport.dumpMetadata
    for name in roots do
      modify fun st => { st with noMDataExprs := {} }
      LeanExport.dumpConstant name
  IO.withStdout (IO.FS.Stream.ofBuffer buffer) (LeanExport.M.run env dump)
  return String.fromUTF8! (← buffer.get).data

syntax (name := formalRecheck) "#formal_recheck " str str str (ppSpace ident)* : command

@[command_elab formalRecheck] def elabRecheck : CommandElab := fun stx => do
  let some nonce := stx[1].isStrLit? | throwUnsupportedSyntax
  let some file := stx[2].isStrLit? | throwUnsupportedSyntax
  let some within := stx[3].isStrLit? | throwUnsupportedSyntax
  let properties := stx[4].getArgs.toList.map (·.getId)
  let named := within.splitOn " " |>.filter (· ≠ "")
  let scopes := match named with
    | [] => [("", none)]
    | names => names.map fun scope => (scope, some scope.toName)
  let env ← getEnv
  let (fresh, order) ← declared env (← IO.FS.readFile file)
  let shown ← if properties.isEmpty then
      liftCoreM <| ofExceptKernelException (withDeclared env fresh)
    else pure env
  let mut verdicts := #[]
  for (scope, prefix?) in scopes do
    let (found, replayed) ← problems env fresh order prefix? (named.map (·.toName)) properties
    let statements ← match replayed with
      | some (checked, vouched) =>
        if found.isEmpty then
          let written ← fullExport checked (certificates ++ vouched)
          logInfo m!"formal-replay {nonce} {scope}\n{written}"
        if properties.isEmpty then proved shown fresh checked vouched else pure #[]
      | none => pure #[]
    verdicts := verdicts.push
      (scope, Json.mkObj [("problems", Json.arr (found.map Json.str)),
        ("proved", Json.arr statements)])
  logInfo m!"formal-recheck {nonce} {(Json.mkObj verdicts.toList).compress}"

end FormalCheck
