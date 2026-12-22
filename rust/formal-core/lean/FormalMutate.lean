import Lean

namespace FormalMutate
open Lean Meta Elab Command

partial def positive (e : Expr) : Bool :=
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``OfNat.ofNat, #[_, .lit (.natVal n), _] => n > 0
  | some ``Nat.succ, #[_] => true
  | some ``HAdd.hAdd, #[t, _, _, _, _, k] => t.isConstOf ``Nat && positive k
  | _, _ => false

def options (e : Expr) : MetaM (Array (String × Expr)) := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  let some name := fn.constName? | return #[]
  let int (t : Expr) := t.isConstOf ``Int
  match name, args with
  | ``HMod.hMod, #[t, _, _, _, a, b] =>
    if int t && positive b then
      return #[("`Int.tmod` for `%`", mkApp2 (mkConst ``Int.tmod) a b)]
    if int t then
      return #[("`Int.fmod` for `%`", mkApp2 (mkConst ``Int.fmod) a b),
        ("`Int.tmod` for `%`", mkApp2 (mkConst ``Int.tmod) a b)]
    return #[]
  | ``HDiv.hDiv, #[t, _, _, _, a, b] =>
    if int t && positive b then
      return #[("`Int.tdiv` for `/`", mkApp2 (mkConst ``Int.tdiv) a b)]
    if int t then
      return #[("`Int.fdiv` for `/`", mkApp2 (mkConst ``Int.fdiv) a b),
        ("`Int.tdiv` for `/`", mkApp2 (mkConst ``Int.tdiv) a b)]
    return #[]
  | ``LT.lt, #[_, _, a, b] => return #[("`≤` for `<`", ← mkAppM ``LE.le #[a, b])]
  | ``LE.le, #[_, _, a, b] => return #[("`<` for `≤`", ← mkAppM ``LT.lt #[a, b])]
  | ``HAdd.hAdd, #[_, _, _, _, a, b] => return #[("`-` for `+`", ← mkAppM ``HSub.hSub #[a, b])]
  | ``HSub.hSub, #[_, _, _, _, a, b] => return #[("`+` for `-`", ← mkAppM ``HAdd.hAdd #[a, b])]
  | ``OfNat.ofNat, #[t, .lit (.natVal n), _] =>
    return #[(s!"`{n + 1}` for `{n}`", ← mkNumeral t (n + 1))]
  | _, _ => return #[]

def mutate (value : Expr) (target : Option Nat) : MetaM (Array String × Expr) := do
  let seen ← IO.mkRef (#[] : Array String)
  let result ← Meta.transform value (post := fun e => do
    let found ← try options e catch _ => pure #[]
    let before := (← seen.get).size
    seen.modify (· ++ found.map (·.1))
    match target with
    | some k =>
      if before ≤ k ∧ k < before + found.size then
        return .done found[k - before]!.2
      return .continue
    | none => return .continue)
  return (← seen.get, result)

def repair (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let args := e.getAppArgs
    let place := match e.getAppFn.constName? with
      | some ``ite => some (1, 2) | some ``dite => some (1, 2)
      | some ``Decidable.decide => some (0, 1) | _ => none
    let some (c, i) := place | return .continue
    let some cond := args[c]? | return .continue
    unless args.size > i do return .continue
    try
      let inst ← synthInstance (mkApp (mkConst ``Decidable) cond)
      return .done (mkAppN e.getAppFn (args.set! i inst))
    catch _ => return .continue)

def mutantName (f : Name) (k : Nat) : Name := f ++ Name.mkSimple s!"formal_mutant_{k}"

def define (f : Name) (k : Nat) : CommandElabM Bool := do
  let some ci := (← getEnv).find? f | return false
  let some value := ci.value? | return false
  liftTermElabM do
    let (_, mutated) ← mutate value (some k)
    let mutated ← repair (← instantiateMVars mutated)
    try
      addAndCompile <| .defnDecl {
        name := mutantName f k, levelParams := ci.levelParams, type := ci.type,
        value := mutated, hints := .opaque, safety := .safe }
      return true
    catch _ => return false

partial def lint (guards : List Expr) (e : Expr) : MetaM (Array String) := do
  let guarded (b : Expr) := guards.any fun c => (c.find? (· == b)).isSome
  match e with
  | .lam n t b bi | .forallE n t b bi =>
    withLocalDecl n bi t fun x => lint guards (b.instantiate1 x)
  | .letE n t v b _ => do
    let found ← lint guards v
    withLetDecl n t v fun x => return found ++ (← lint guards (b.instantiate1 x))
  | .mdata _ b | .proj _ _ b => lint guards b
  | .app .. =>
    let args := e.getAppArgs
    match e.getAppFn.constName?, args with
    | some ``ite, #[_, c, _, t, f] | some ``dite, #[_, c, _, t, f] =>
      return (← lint guards c) ++ (← lint (c :: guards) t) ++ (← lint (c :: guards) f)
    | _, _ => pure ()
    let mut found := #[]
    match e.getAppFn.constName?, args with
    | some ``HSub.hSub, #[t, _, _, _, a, b] =>
      if t.isConstOf ``Nat && !guarded a && !guarded b then
        found := found.push "Nat subtraction stops at 0"
    | some op@``HDiv.hDiv, #[t, _, _, _, _, b] | some op@``HMod.hMod, #[t, _, _, _, _, b] =>
      if (t.isConstOf ``Nat || t.isConstOf ``Int) && !positive b && !guarded b then
        let sign := if op == ``HDiv.hDiv then "/" else "%"
        found := found.push s!"`{sign}` with no guard that the divisor is not 0"
    | _, _ => pure ()
    for a in args do found := found ++ (← lint guards a)
    return found
  | _ => return #[]

def defineAll (f : Name) (value : Expr) : CommandElabM (Array (Nat × String)) := do
  let (sites, _) ← liftTermElabM (mutate value none)
  let mut defined := #[]
  for h : k in [0:sites.size] do
    if ← define f k then defined := defined.push (k, sites[k])
  return defined

def sameAnswers {α β : Type} (answer : β → String) (f : α → β) (drawn : List α)
    (mutants : List (String × (α → β))) : IO Unit := do
  let drawn := drawn.map fun x => (x, answer (f x))
  for (label, mutant) in mutants do
    IO.println (label ++ toString (drawn.all fun (x, given) => answer (mutant x) == given))

syntax (name := formalMutate) "#formal_mutate " ident : command

@[command_elab formalMutate] def elabMutate : CommandElab := fun stx => do
  let f := stx[1].getId
  let some ci := (← getEnv).find? f | throwError "unknown {f}"
  let some value := ci.value? | throwError "{f} has no value"
  let lints ← liftTermElabM (lint [] value)
  for said in lints.toList.eraseDups do
    logInfo m!"formal-lint {f}\x1f{said}"
  let mutants ← (← defineAll f value).mapM fun (k, said) =>
    `(($(quote s!"formal-mutant {f}\x1f{k}\x1f{said}\x1f"), $(mkIdent (`_root_ ++ mutantName f k))))
  if mutants.isEmpty then return
  elabCommand (← `(command|
    open $(mkIdent `FormalCompare):ident in
    #eval sameAnswers (fun x => $(mkIdent `FormalDraw.answer) (Lean.toJson x))
      $(mkIdent (`_root_ ++ f)) $(mkIdent (`_root_ ++ f ++ `formal_drawn)) [$mutants,*]))

syntax (name := formalSeparate) "#formal_separate " ident term : command

@[command_elab formalSeparate] def elabSeparate : CommandElab := fun stx => do
  let f := stx[1].getId
  let some ci := (← getEnv).find? f | return
  let some value := ci.value? | return
  let mutants ← (← defineAll f value).mapM fun (k, _) =>
    `(($(quote k), $(mkIdent (`_root_ ++ mutantName f k))))
  let label := s!"formal-separate {f} "
  let drawn := mkIdent (`_root_ ++ f ++ `formal_drawn)
  let pool : Term := ⟨stx[2]⟩
  elabCommand (← `(command|
    open $(mkIdent `FormalCompare):ident in
    #eval IO.println ($(quote label) ++ ($(mkIdent `FormalDraw.separated) $(mkIdent (`_root_ ++ f))
      [$mutants,*] $drawn $pool).compress)))

def weakName (p : Name) (n : Nat) : Name := p ++ Name.mkSimple s!"formal_weak_{n}"

syntax (name := formalWeak) "#formal_weak " ident num num ident* : command

@[command_elab formalWeak] def elabWeak : CommandElab := fun stx => do
  let f := stx[1].getId
  let some k := stx[2].isNatLit? | throwError "no mutant"
  let some n := stx[3].isNatLit? | throwError "no position"
  unless ← define f k do return
  for p in stx[4].getArgs.map (·.getId) do
    let some ci := (← getEnv).find? p | continue
    let some value := ci.value? | continue
    unless (value.find? (·.isConstOf f)).isSome do continue
    let mutant := mkConst (mutantName f k)
    let weak := value.replace fun e => if e.isConstOf f then some mutant else none
    liftCoreM <| addDecl <| .defnDecl {
      name := weakName p n, levelParams := ci.levelParams, type := ci.type, value := weak,
      hints := .abbrev, safety := .safe }

end FormalMutate
