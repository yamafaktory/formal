import FormalLearnBreaking
import FormalLearnChoose
import FormalLearnHistory

namespace FormalLearn
open Lean Elab Meta Term FormalFinite

def levels {σ α : Type} [BEq σ] [Hashable σ] [Draw σ] (init : σ) (step : σ → α → σ)
    (actions : List α) (depth budget : Nat) : Array (Array σ) := Id.run do
  let mut seen : Std.HashSet σ := (∅ : Std.HashSet σ).insert init
  let mut all := #[init]
  let mut frontier := #[init]
  let mut out := #[all]
  for _ in [0:depth] do
    let mut next := #[]
    for s in frontier do
      for a in actions do
        let t := step s a
        unless all.size > budget || unmoved s t || seen.contains t do
          let t := Draw.keep t
          seen := seen.insert t
          all := all.push t
          next := next.push t
    frontier := next
    out := out.push all
  return out

def runs {σ α : Type} [BEq σ] [Hashable σ] [Draw σ] (init : σ) (step : σ → α → σ)
    (actions : Array (Array α)) (known : Array σ) (count length : Nat) : Array σ := Id.run do
  let mut seen : Std.HashSet σ := known.foldl (·.insert ·) ∅
  let mut out := known
  for run in [0:count] do
    let mut s := init
    for at_ in [0:length] do
      for try_ in [0:30] do
        let some a := picked actions (mixed (30 * (run * length + at_) + try_)) | break
        let t := step s a
        if unmoved s t then continue
        let t := Draw.keep t
        s := t
        unless seen.contains t do
          seen := seen.insert t
          out := out.push t
        break
  return out

def reach {σ α : Type} [BEq σ] [Hashable σ] [Draw σ] (init : σ) (step : σ → α → σ)
    (actions : List α) (budget : Nat) : Array σ :=
  let all := (levels init step actions budget budget).back!
  if all.size ≤ budget then all else runs init step #[actions.toArray] all 100 30

def layersOf (n : Nat) (pre post : Array (Array Nat)) (targetPre targetPost : Nat)
    (cands : Array (Array Clause)) (depth rounds : Nat) : Option (List (List Clause)) := Id.run do
  let full := 2 ^ n - 1
  let mut goal : List Clause := []
  let mut out : List (List Clause) := [[]]
  for back in [0:depth] do
    let i := depth - 1 - back
    let lasting := cands.getD (cands.size - 1) #[]
    let cs := lasting ++ cands.getD i #[]
    let bads := full ^^^ goal.foldl (fun b c => b &&& truth full post c) targetPost
    let preC := cs.map (truth full pre)
    let mut okPre := targetPre
    let mut chosen : List Nat := []
    for _ in [0:rounds] do
      let bad := okPre &&& bads
      if bad == 0 then break
      let mut best := (0, 0)
      for j in [0:cs.size] do
        if j == lasting.size && best.2 > 0 then break
        let hit := count (bad &&& (full ^^^ preC.getD j full)) n
        if hit > best.2 then best := (j, hit)
      if best.2 == 0 then return none
      chosen := chosen ++ [best.1]
      okPre := okPre &&& preC.getD best.1 full
    if okPre &&& bads != 0 then return none
    goal := chosen.map fun j => cs.getD j []
    out := goal :: out
  return some out

def layers [Bound] {σ α : Type} [BEq σ] [Draw σ] (states : Array σ) (step : σ → α → σ)
    (actions : List α) (target : σ → Bool) (lang : Lang σ) (cands : Array (Array Clause))
    (depth rounds : Nat) :
    Option (List (List Clause)) :=
  let pairs := moves states step actions ++ states.map fun s => (s, s)
  let after := pairs.map (·.2)
  let before := Task.spawn fun _ => table lang (pairs.map (·.1))
  let post := table lang after
  let pre := before.get
  let targetPre := pack (pairs.map (·.1)) target
  let targetPost := pack after target
  (List.range depth).findSome? fun back =>
    layersOf pairs.size pre post targetPre targetPost cands (depth - back) rounds

def readClauses (text : String) : List Clause :=
  (text.splitOn "]").filterMap fun part =>
    let lits := ((part.splitOn "(").drop 1).filterMap fun lit =>
      match lit.splitOn ", " with
      | i :: p :: _ => i.toNat?.map fun i => (i, p.startsWith "true")
      | _ => none
    if lits.isEmpty then none else some lits

structure Limits where
  mark : String
  learn : Nat
  check : Nat
  literals : Nat
  near : Nat
  drawn : Nat
  block : Nat
  most : Nat
  rounds : Nat

/-- How many steps the learner looks at while it chooses the clauses with the fewest fields. -/
def mostSteps : Nat := 5000000

@[nospecialize] def serve [Bound] {σ α : Type} [BEq σ] [Hashable σ] [Draw σ] [Shown σ] [Shown α]
    (limits : Limits) (kind : α → Nat) (init : σ) (step : σ → α → σ) (actions : List α)
    (judged : List (String × (σ → Option (List String)))) (conditions : List String)
    (lang : Lang σ) (holes : Nat) (stage clauses : String) : IO Unit := do
  let started ← IO.monoMsNow
  let invariants := judged.map fun (name, judge) => (name, fun s => (judge s).isNone)
  let target := fun s => invariants.all (·.2 s)
  let kept := invariants.filter (!conditions.contains ·.1)
  let cs := readClauses clauses
  let deep := holes == 4
  let wide := holes != 0 && !deep
  let reach := fun budget =>
    let known := reach init step actions budget
    if !deep || known.size ≤ budget then known
    else runs init step (alike kind actions) known 300 40
  if stage == "candidates" && lang.atoms.isEmpty then return
  if stage == "candidates" then
    let reached ← IO.lazyPure fun _ => reach limits.learn
    let found ← IO.lazyPure fun _ => FormalLearn.clauses lang reached limits.literals
      (if deep then 5 * pairs else pairs)
    let found ← IO.lazyPure fun _ =>
      if wide then blocking lang (draw σ limits.block) found else found
    IO.println s!"{limits.mark} {repr found.toList}"
  else if stage == "surviving" then
    let reached ← IO.lazyPure fun _ => reach limits.check
    let tab ← IO.lazyPure fun _ => table lang reached
    let full := 2 ^ reached.size - 1
    IO.println s!"{limits.mark} {repr (cs.filter fun c => truth full tab c == full)}"
  else if stage == "choosing" then
    let cs := cs.toArray
    let reached ← IO.lazyPure fun _ => reach limits.learn
    let all ← IO.lazyPure fun _ => near reached limits.near ++ draw σ limits.drawn
    let holds := fun s => kept.all (·.2 s)
    let (cs, chosen) ← if deep then do
        let pool ← IO.lazyPure fun _ =>
          let pool := all.filter holds
          sample (pool ++ drift (sample pool 6000) step (alike kind actions) holds 6)
            (max 12000 (mostSteps / (actions.length + 1)))
        fewest pool step actions target lang cs limits.most 400 (started + mostWidening)
      else IO.lazyPure fun _ =>
        (cs, choose all step actions holds target lang cs limits.most limits.rounds)
    for i in lang.mirrors cs chosen do
      IO.println s!"{limits.mark} {text lang (cs.getD i [])}"
  else if stage == "breaking" then
    let reached ← IO.lazyPure fun _ => reach limits.learn
    let print (parts : List String) := IO.println s!"{limits.mark} {"\x1f".intercalate parts}"
    let asked := clauses.splitOn "\n"
    for (name, judge) in judged do
      unless asked.contains name do continue
      if let some (trace, at_) := walk init step actions judge 12 limits.near then
        let trace := s!"[{", ".intercalate (trace.map Shown.text)}]"
        print [name, " ".intercalate at_, trace]
      let found ← IO.lazyPure fun _ =>
        breaking reached limits.near 100 step actions invariants fun s => (judge s).isNone
      if let some (s, a, t) := found then
        let at_ := " ".intercalate ((judge t).getD [])
        print [name, at_, Shown.text s, Shown.text a, Shown.text t]

elab "#formal_maybe " c:command : command => do
  let saved ← get
  try
    Command.elabCommand c
    if (← get).messages.hasErrors then set saved
  catch _ => set saved

end FormalLearn
