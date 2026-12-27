import Lean

namespace FormalLearn
open Lean Elab Meta Term

partial def conjuncts (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then conjuncts e.appFn!.appArg! ++ conjuncts e.appArg! else [e]

def keyEquations (c : Expr) : List (Expr × Expr) :=
  (conjuncts c).filterMap fun e =>
    if e.isAppOfArity ``Eq 3 then some (e.appFn!.appArg!, e.appArg!) else none

def mentions (st : Name) (s : Expr) (field : Name) (e : Expr) : Bool :=
  (e.find? fun x => x.isAppOf (st ++ field) && x.getAppNumArgs ≥ 1 && x.getArg! 0 == s).isSome

def arm (step s act : Expr) : MetaM (Option Expr) := do
  let e := mkApp2 step s act
  let some e ← unfoldDefinition? e | return none
  let e := e.headBeta
  let .reduced e ← reduceMatcher? e | return some e
  return some e.headBeta

def shown (e : Expr) : MetaM String :=
  withOptions (fun o => o.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true) do
    return toString (← ppExpr e)

def emptyAt (field : Name) (s : Expr) (keys : Array Expr) (value c : Expr) :
    MetaM (Option (List Nat)) :=
  forallTelescope c fun bound e => do
    unless !bound.isEmpty && e.isAppOfArity ``Eq 3 do return none
    let entry := e.appFn!.appArg!
    let args := entry.getAppArgs
    unless entry.isAppOf field && args.size == keys.size + 1 && args[0]! == s do return none
    if ← isDefEq e.appArg! value then return none
    let places := List.range keys.size
    let free := places.filter fun p => bound.contains args[p + 1]!
    let named := free.map (args[· + 1]!)
    unless named.length == bound.size && named.eraseDups == named do return none
    let shared := places.filter (!free.contains ·)
    return if shared.all fun p => args[p + 1]! == keys[p]! then some shared else none

def once (field : Name) (s : Expr) (keys : Array Expr) (value : Expr) (shared : List Nat) :
    MetaM String := do
  let rest := (List.range keys.size).filter (!shared.contains ·)
  let typed (tag : String) (ks : List Nat) := ks.toArray.mapIdxM fun j p => do
    return (Name.mkSimple s!"{tag}{j}", ← inferType keys[p]!)
  let decls := (← typed "k" shared) ++ (← typed "a" rest) ++ (← typed "b" rest)
  withLocalDeclsDND decls fun vars => do
    let left := vars.extract shared.length (shared.length + rest.length)
    let right := vars.extract (shared.length + rest.length) vars.size
    let args (side : Array Expr) := (List.range keys.size).toArray.map fun p =>
      match shared.idxOf? p, rest.idxOf? p with
      | some j, _ => vars[j]!
      | none, some j => side[j]!
      | none, none => keys[p]!
    let premise (side : Array Expr) := do
      mkEq (← mkAppM field (#[s] ++ args side)) value
    let equal ← (left.zip right).toList.mapM fun (a, b) => mkEq a b
    shown (← mkForallFVars vars
      (← mkArrow (← premise left) (← mkArrow (← premise right) (mkAndN equal))))

def histories (stName stepName actName initName : Name) : MetaM (Array String) := do
  let env ← getEnv
  let some (.inductInfo ind) := env.find? actName | throwError "no inductive {actName}"
  let fields := getStructureFields env stName
  let mut out := #[]
  for ctor in ind.ctors do
    let cinfo ← getConstInfoCtor ctor
    let found ← forallTelescope cinfo.type fun xs _ =>
      withLocalDeclD `s (Lean.mkConst stName) fun s => do
        let some body ← arm (Lean.mkConst stepName) s (mkAppN (Lean.mkConst ctor) xs) | return #[]
        let body ← instantiateMVars (← zetaReduce body)
        unless body.isAppOfArity ``ite 5 do return #[]
        let guard := body.getArg! 1
        let updated := body.getArg! 3
        unless updated.isAppOfArity (stName ++ `mk) fields.size do return #[]
        let mut writes : Array (Name × Array Expr × Expr) := #[]
        for h : i in [0:fields.size] do
          let field := fields[i]
          let value := updated.getArg! i
          if (← isDefEq value (← mkAppM (stName ++ field) #[s])) then continue
          let write ← lambdaTelescope value fun ks inner => do
            let (equations, v) :=
              if inner.isAppOfArity ``ite 5 && !ks.isEmpty then
                (keyEquations (inner.getArg! 1), inner.getArg! 3)
              else ([], inner)
            let mut keys := #[]
            for k in ks do
              let some (_, t) := equations.find? (·.1 == k) | return none
              unless t.isFVar && xs.contains t do return none
              keys := keys.push t
            if v.containsFVar s.fvarId! || ks.any (v.containsFVar ·.fvarId!) then return none
            return some (keys, v)
          if let some (keys, v) := write then writes := writes.push (field, keys, v)
        let mut acc := #[]
        for (f, fk, fv) in writes do
          if xs.any (fv.containsFVar ·.fvarId!) then continue
          let flags ← writes.filterMapM fun (g, gk, _) => do
            if g == f || gk.isEmpty || gk.size ≥ fk.size || !gk.all fk.contains then return none
            let flag ← mkAppM (stName ++ g) (#[s] ++ gk)
            let guarded ← (conjuncts guard).anyM fun c =>
              if c.isAppOfArity ``Eq 3 then isDefEq c.appFn!.appArg! flag else pure false
            return if guarded then some (gk.toList.map (fk.idxOf ·)) else none
          let unwritten ← (conjuncts guard).filterMapM (emptyAt (stName ++ f) s fk fv)
          for shared in (flags.toList ++ unwritten).eraseDups do
            acc := acc.push (← once (stName ++ f) s fk fv shared)
        let changed := writes.map (·.1)
        let stable := (conjuncts guard).filter fun c => !changed.any (mentions stName s · c)
        for (field, keys, v) in writes do
          let made ← withLocalDeclsDND (← keys.mapIdxM fun j k => do
              return (Name.mkSimple s!"k{j}", ← inferType k)) fun ks => do
            let replace (e : Expr) : Expr :=
              (keys.zip ks).foldl (fun e (t, k) => e.replaceFVar t k) e
            let start ← whnfD (← mkAppM (stName ++ field) (#[Lean.mkConst initName] ++ ks))
            if ← isDefEq start (replace v) then return []
            let others ← (writes.filter (·.1 != field)).mapM fun (g, gk, gv) => do
              mkEq (← mkAppM (stName ++ g) (#[s] ++ gk)) gv
            let facts := (stable ++ others.toList).map replace
            let value := replace v
            let rest := xs.filter fun x => !keys.contains x
            let univ := rest.filter fun x => value.containsFVar x.fvarId!
            let exist := rest.filter fun x =>
              !univ.contains x && facts.any (·.containsFVar x.fvarId!)
            let premise ← mkEq (← mkAppM (stName ++ field) (#[s] ++ ks)) value
            let body ← exist.foldrM (fun x acc => do
              mkAppM ``Exists #[← mkLambdaFVars #[x] acc]) (mkAndN facts)
            let alone := facts.filter fun fact => !exist.any (fact.containsFVar ·.fvarId!)
            let bodies := (if facts.isEmpty then [] else [body]) ++
              (if exist.isEmpty || alone.isEmpty then [] else [mkAndN alone])
            bodies.mapM fun body => do
              shown (← mkForallFVars (ks ++ univ) (← mkArrow premise body))
          acc := acc ++ made
        return acc
    out := out ++ found
  return out

open Command in
elab "#formal_history " mark:str st:ident step:ident act:ident init:ident : command =>
  liftTermElabM do
    let stName ← realizeGlobalConstNoOverloadWithInfo st
    let stepName ← realizeGlobalConstNoOverloadWithInfo step
    let actName ← realizeGlobalConstNoOverloadWithInfo act
    let initName ← realizeGlobalConstNoOverloadWithInfo init
    for c in ← histories stName stepName actName initName do
      logInfo m!"{mark.getString} {c}"

end FormalLearn
