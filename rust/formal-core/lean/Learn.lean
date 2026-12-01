namespace FormalLearn
open Lean Elab Meta Term FormalFinite

structure Atom (σ : Type) where
  text : String
  eval : σ → Array Nat → Bool
  ground : Array Nat → String

instance {σ : Type} : Inhabited (Atom σ) := ⟨⟨"", fun _ _ => false, fun _ => ""⟩⟩

def tuples (n k : Nat) : List (Array Nat) :=
  (List.range k).foldl (fun acc _ => acc.flatMap fun t => (List.range n).map fun x => t.push x) [#[]]

abbrev Sorts := Std.HashMap String String

partial def root (m : Sorts) (k : String) : String :=
  match m.get? k with
  | some p => if p == k then k else root m p
  | none => k

def join (m : Sorts) (a b : String) : Sorts :=
  let (ra, rb) := (root m a, root m b)
  if ra == rb then m else m.insert ra rb

partial def infer (st : Name) (r : IO.Ref Sorts) (e : Expr) : MetaM (Option String) := do
  let unify (a b : Option String) : MetaM Unit := do
    if let (some a, some b) := (a, b) then r.modify (join · a b)
  match e with
  | .mdata _ b => infer st r b
  | .fvar id => return some s!"x{id.name}"
  | .lam n d b bi =>
    discard <| infer st r d
    withLocalDecl n bi d fun x => do discard <| infer st r (b.instantiate1 x)
    return none
  | .forallE n d b bi =>
    discard <| infer st r d
    withLocalDecl n bi d fun x => do discard <| infer st r (b.instantiate1 x)
    return none
  | .letE _ _ v b _ =>
    discard <| infer st r v
    infer st r (b.instantiate1 v)
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let .const n _ := f | do
      for a in args do discard <| infer st r a
      return none
    if n == ``Eq || n == ``Ne || n == ``LT.lt || n == ``LE.le || n == ``GT.gt || n == ``GE.ge then
      let k := args.size
      let a ← infer st r args[k-2]!
      let b ← infer st r args[k-1]!
      unify a b
      return none
    if n == ``ite then
      discard <| infer st r args[1]!
      let a ← infer st r args[args.size-2]!
      let b ← infer st r args[args.size-1]!
      unify a b
      return a <|> b
    if n == st ++ `mk then
      for (field, a) in (getStructureFields (← getEnv) st).zip args do
        lambdaTelescope a fun xs body => do
          for h : i in [0:xs.size] do
            unify (some s!"x{xs[i].fvarId!.name}") (some s!"{field}.{i}")
          unify (← infer st r body) (some s!"{field}.r")
      return none
    if n.getPrefix == st && (getStructureFields (← getEnv) st).contains (n.componentsRev.headD .anonymous) then
      let field := n.componentsRev.headD .anonymous
      for h : i in [1:args.size] do
        unify (← infer st r args[i]!) (some s!"{field}.{i-1}")
      return some s!"{field}.r"
    for a in args do discard <| infer st r a
    return none
  | .proj s i b =>
    discard <| infer st r b
    if s == st then return (getStructureFields (← getEnv) st)[i]?.map fun f => s!"{f}.r"
    return none
  | _ => return none

structure Lang (σ : Type) where
  vars : Nat
  atoms : List (Atom σ)

elab "formal_lang " t:ident k:num holes:num " from " cs:ident* : term => do
  let n ← realizeGlobalConstNoOverload t
  let k := k.getNat
  let env ← getEnv
  let r ← IO.mkRef ({} : Sorts)
  for c in cs do
    let c ← realizeGlobalConstNoOverload c
    if let some v := (← getConstInfo c).value? then
      let v ← Meta.transform v (pre := fun e => do
        match ← matchMatcherApp? e with
        | some app => return .visit (mkAppN (mkConst `alts) app.alts)
        | none => return .continue)
      discard <| infer n r v
  let sorts ← r.get
  let mut names : Array String := #[]
  let mut fields : Array (Name × Array String × Name × String) := #[]
  for f in getStructureFields env n do
    let ty ← inferType (mkConst (n ++ f))
    let (ok, arity, res) ← forallTelescope ty fun xs b => do
      let ds ← (xs.extract 1 xs.size).mapM fun x => do return (← whnf (← inferType x)).isConstOf ``Nat
      return (ds.all id, xs.size - 1, ((← whnf b).constName?).getD .anonymous)
    unless ok do continue
    let ps := (List.range arity).toArray.map fun i => root sorts s!"{f}.{i}"
    let rs := root sorts s!"{f}.r"
    for p in ps do unless names.contains p do names := names.push p
    if res == ``Nat then unless names.contains rs do names := names.push rs
    fields := fields.push (f, ps, res, rs)
  let var (p : String) (j : Nat) := (names.idxOf p) * k + j
  let mut out : Array (TSyntax `term) := #[]
  for si in List.range names.size do
    for i in List.range k do
      for j in List.range k do
        if i < j then
          let (a, b) := (si * k + i, si * k + j)
          out := out.push (← `(Atom.mk $(quote s!"v{a} = v{b}") (fun _ v => v[$(quote a)]! == v[$(quote b)]!) (fun v => s!"= {v[$(quote a)]!} {v[$(quote b)]!}")))
  for (f, ps, res, rs) in fields do
    let pid := mkIdent (n ++ f)
    for idx in tuples k ps.size do
      let vs := (ps.zip idx).map fun (p, j) => var p j
      let args ← vs.mapM fun i => `(v[$(quote i)]!)
      let base := if vs.isEmpty then s!"s.{f}" else s!"s.{f} {String.intercalate " " (vs.toList.map fun i => s!"v{i}")}"
      if res == ``Bool then
        out := out.push (← `(Atom.mk $(quote s!"{base} = true") (fun s v => $pid s $args*) (fun v => $(quote s!"{f} ") ++ toString ([$args,*] : List Nat))))
      else if res == ``Nat then
        for j in List.range k do
          let w := var rs j
          out := out.push (← `(Atom.mk $(quote s!"{base} < v{w}") (fun s v => decide ($pid s $args* < v[$(quote w)]!)) (fun v => $(quote s!"{f}< ") ++ toString ([$(args.push (← `(v[$(quote w)]!))),*] : List Nat))))
      else if let some (.inductInfo info) := env.find? res then
        for c in info.ctors do
          let .ctorInfo made ← getConstInfo c | continue
          if made.numFields != 0 then continue
          let m := mkIdent c
          out := out.push (← `(Atom.mk $(quote s!"{base} = {c}")
            (fun s v => match ($pid s $args*) with | $m => true | _ => false)
            (fun v => $(quote s!"{f}={c} ") ++ toString ([$args,*] : List Nat))))
  for (f, ps, res, _) in fields do
    if res != ``Bool || holes.getNat == 0 then continue
    let pid := mkIdent (n ++ f)
    for hole in List.range ps.size do
      for idx in tuples k (ps.size - 1) do
        let js := idx.toList.take hole ++ [0] ++ idx.toList.drop hole
        let vs := (ps.toList.zip js).map fun (p, j) => var p j
        let args ← vs.zipIdx.toArray.mapM fun (i, at_) =>
          if at_ == hole then `(w) else `(v[$(quote i)]!)
        let shown := vs.zipIdx.map fun (i, at_) => if at_ == hole then "w" else s!"v{i}"
        let base := s!"s.{f} {String.intercalate " " shown}"
        let rest := args.eraseIdxIfInBounds hole
        out := out.push (← `(Atom.mk $(quote s!"(∃ w, {base} = true)")
          (fun s v => (List.range size).any fun w => $pid s $args*)
          (fun v => $(quote s!"∃{f}{hole} ") ++ toString ([$rest,*] : List Nat))))
  elabTerm (← `(Lang.mk $(quote (names.size * k)) [$out,*])) (some (← mkAppM ``Lang #[mkConst n]))

def text {σ : Type} (atoms : Array (Atom σ)) (c : List (Nat × Bool)) (k : Nat) : String :=
  let lits := c.map fun (i, p) => if p then atoms[i]!.text else s!"¬({atoms[i]!.text})"
  let body := " ∨ ".intercalate lits
  let used := (List.range k).filter fun i =>
    lits.any fun l => ((l.splitOn s!"v{i}").drop 1).any fun rest =>
      match rest.toList.head? with | some d => !d.isDigit | none => true
  if used.isEmpty then body
  else s!"∀ {" ".intercalate (used.map fun i => s!"v{i}")} : Nat, {body}"

class Draw (α : Type) where
  count : Nat
  nth : Nat → α

instance (priority := low) {α : Type} [Samples α] : Draw (Option α) :=
  ⟨(Samples.all (α := Option α)).length, fun i => ((Samples.all (α := Option α))[i]?).join⟩

def drawn {α : Type} (a : α) (rest : List α) : Draw α :=
  ⟨rest.length + 1, fun i => (a :: rest).getD i a⟩

instance : Draw Nat := drawn 0 ((List.range size).drop 1)
instance : Draw Int := drawn 0 ((Samples.all (α := Int)).drop 1)
instance : Draw Bool := drawn false [true]
instance {α β : Type} [Draw α] [Draw β] : Draw (α × β) :=
  ⟨Draw.count α * Draw.count β, fun i =>
    (Draw.nth (i % Draw.count α), Draw.nth (i / Draw.count α))⟩
instance {β : Type} [Draw β] : Draw (Nat → β) :=
  ⟨Draw.count β ^ size, fun i n =>
    if n < size then Draw.nth (i / Draw.count β ^ n % Draw.count β) else Draw.nth 0⟩

elab "formal_draw " t:ident : term => do
  let n ← realizeGlobalConstNoOverload t
  let .inductInfo info ← getConstInfo n | throwError "not an inductive type"
  let ctors ← info.ctors.mapM getConstInfoCtor
  let type ← mkAppM ``Draw #[mkConst n]
  if ctors.all (·.numFields == 0) then
    let all ← ctors.toArray.mapM fun c => `($(mkIdent c.name))
    if h : 0 < all.size then
      elabTerm (← `(drawn $(all[0]) [$(all.extract 1 all.size),*])) (some type)
    else throwError "an empty type"
  else
    let [ctor] := ctors | throwError "several constructors that take arguments"
    let types ← forallTelescope (← inferType (mkConst ctor.name)) fun xs _ => xs.mapM fun x => inferType x
    let mut made : TSyntax `term ← `($(mkIdent ctor.name))
    let mut rest : TSyntax `term ← `(i)
    let mut total : TSyntax `term ← `(1)
    for ty in types do
      let ty ← exprToSyntax ty
      made ← `($made (Draw.nth ($rest % Draw.count $ty)))
      rest ← `($rest / Draw.count $ty)
      total ← `($total * Draw.count $ty)
    let body ← `(Draw.mk $total (fun i => $made))
    elabTerm body (some type)

def mixed (i : Nat) : Nat :=
  let word := fun (k : Nat) =>
    let a : UInt64 := UInt64.ofNat (4 * i + k) * 0x9E3779B97F4A7C15
    let b := (a ^^^ (a >>> 30)) * 0xBF58476D1CE4E5B9
    let c := (b ^^^ (b >>> 27)) * 0x94D049BB133111EB
    (c ^^^ (c >>> 31)).toNat
  (List.range 4).foldl (fun acc k => (acc <<< 64) ||| word k) 0

def draw (σ : Type) [Draw σ] (most : Nat) : Array σ :=
  let n := Draw.count σ
  (Array.range (min n most)).map fun i => Draw.nth (if n ≤ most then i else mixed i % n)

def pack {σ : Type} (states : Array σ) (f : σ → Bool) : Nat := Id.run do
  let mut out := 0
  let mut part := 0
  let mut shift := 0
  let mut n := 0
  for s in states do
    if f s then part := part ||| (1 <<< n)
    n := n + 1
    if n == 256 then
      out := out ||| (part <<< shift)
      shift := shift + 256
      part := 0
      n := 0
  return out ||| (part <<< shift)

def count (bits width : Nat) : Nat := Id.run do
  let mut total := 0
  let mut rest := bits
  for _ in [0 : width / 64 + 1] do
    let mut x : UInt64 := UInt64.ofNat (rest % 18446744073709551616)
    let m1 : UInt64 := 0x5555555555555555
    let m2 : UInt64 := 0x3333333333333333
    let m4 : UInt64 := 0x0f0f0f0f0f0f0f0f
    let h : UInt64 := 0x0101010101010101
    x := x - ((x >>> 1) &&& m1)
    x := (x &&& m2) + ((x >>> 2) &&& m2)
    x := (x + (x >>> 4)) &&& m4
    total := total + ((x * h) >>> 56).toNat
    rest := rest >>> 64
  return total

def sample {σ : Type} (all : List σ) (most : Nat) : List σ :=
  let n := all.length
  if n ≤ most then all else
    let arr := all.toArray
    (List.range most).filterMap fun i => arr[(i * 7919 + 13) % n]?

def table {σ : Type} (states : Array σ) (atoms : Array (Atom σ)) (ts : Array (Array Nat)) :
    Array (Array Nat) := Id.run do
  let mut memo : Std.HashMap String Nat := ∅
  let mut out := #[]
  for a in atoms do
    let mut row := #[]
    for t in ts do
      let key := a.ground t
      match memo.get? key with
      | some b => row := row.push b
      | none =>
        let b := pack states fun s => a.eval s t
        memo := memo.insert key b
        row := row.push b
    out := out.push row
  return out

def truth (full : Nat) (tab : Array (Array Nat)) (width : Nat) (c : List (Nat × Bool)) : Nat :=
  (List.range width).foldl (fun acc t =>
    if acc == 0 then 0 else
    acc &&& c.foldl (fun o (i, p) =>
      let b := (tab.getD i #[]).getD t 0
      o ||| (if p then b else full ^^^ b)) 0) full

def clauses {σ : Type} (n k : Nat) (atoms : List (Atom σ)) (reached : Array σ) (longest : Nat) :
    Array (List (Nat × Bool)) := Id.run do
  let ts := (tuples n k).toArray
  let wide := reached.size
  let full := 2 ^ (wide * ts.size) - 1
  let tab := table reached atoms.toArray ts
  let lits : Array (Nat × Bool × Nat) := (Array.range atoms.length).flatMap fun i =>
    let row := tab.getD i #[]
    let b := row.foldr (fun part acc => (acc <<< wide) ||| part) 0
    #[(i, true, b), (i, false, full ^^^ b)]
  let mut found : Array (List (Nat × Bool)) := #[]
  let mut level : Array (List (Nat × Bool) × Nat × Nat) := #[([], 0, 0)]
  for _ in [0:longest] do
    let mut next : Array (List (Nat × Bool) × Nat × Nat) := #[]
    let known := found
    for (c, from_, b) in level do
      for x in [from_:lits.size] do
        let (i, p, bx) := lits[x]!
        if c.any (·.1 == i) then continue
        let u := b ||| bx
        if u == b then continue
        let c' := c ++ [(i, p)]
        if u == full then
          unless known.any fun d => d.length < c'.length && d.all c'.contains do
            found := found.push c'
        else next := next.push (c', x + 1, u)
    level := next
    if level.size * lits.size > 300000 then break
  return found

def blocking {σ : Type} (states : Array σ) (atoms : Array (Atom σ)) (ts : Array (Array Nat))
    (cs : Array (List (Nat × Bool))) : Array (List (Nat × Bool)) :=
  let full := 2 ^ states.size - 1
  let tab := table states atoms ts
  cs.filter fun c => truth full tab ts.size c != full

def choose {σ α : Type} (all : Array σ) (step : σ → α → σ) (actions : List α) (target : σ → Bool)
    (atoms : Array (Atom σ)) (ts : Array (Array Nat)) (cs : Array (List (Nat × Bool)))
    (most rounds : Nat) : List Nat := Id.run do
  let mut chosen : List Nat := []
  let mut pool := all.filter target
  for pass in [0:3] do
    let states := (sample pool.toList most).toArray
    let n := states.size
    let full := 2 ^ n - 1
    let pre := table states atoms ts
    let preC := cs.map (truth full pre ts.size)
    let posts := actions.map fun a =>
      let after := states.map fun s => step s a
      (pack after target, (table after atoms ts))
    let mut okPre := chosen.foldl (fun b i => b &&& preC.getD i full) full
    let mut okPost := posts.map fun (b, tab) =>
      chosen.foldl (fun b i => b &&& truth full tab ts.size (cs.getD i [])) b
    for _ in [0:rounds] do
      let bad := okPre &&& okPost.foldl (fun o b => o ||| (full ^^^ b)) 0
      if bad == 0 then break
      let mut best := (0, 0)
      for i in [0:cs.size] do
        let hit := count (bad &&& (full ^^^ preC.getD i full)) n
        if hit > best.2 then best := (i, hit)
      if best.2 == 0 then return chosen
      let c := cs.getD best.1 []
      chosen := chosen ++ [best.1]
      okPre := okPre &&& preC.getD best.1 full
      okPost := (okPost.zip posts).map fun (b, (_, tab)) => b &&& truth full tab ts.size c
    if pass == 2 || n == pool.size then break
    let part := table pool atoms ts
    let whole := 2 ^ pool.size - 1
    let kept := chosen.foldl (fun b i => b &&& truth whole part ts.size (cs.getD i [])) whole
    pool := ((Array.range pool.size).zip pool).filterMap fun (i, s) =>
      if kept.testBit i then some s else none
  return chosen

def levels {σ α : Type} [BEq σ] [Hashable σ] (init : σ) (step : σ → α → σ) (actions : List α)
    (depth budget : Nat) : Array (Array σ) := Id.run do
  let mut seen : Std.HashSet σ := (∅ : Std.HashSet σ).insert init
  let mut all := #[init]
  let mut frontier := #[init]
  let mut out := #[all]
  for _ in [0:depth] do
    let mut next := #[]
    for s in frontier do
      for a in actions do
        let t := step s a
        unless seen.contains t || all.size > budget do
          seen := seen.insert t
          all := all.push t
          next := next.push t
    frontier := next
    out := out.push all
  return out

def layers {σ α : Type} (states : Array σ) (step : σ → α → σ) (actions : List α) (target : σ → Bool)
    (atoms : Array (Atom σ)) (ts : Array (Array Nat)) (cands : Array (Array (List (Nat × Bool))))
    (depth rounds : Nat) : Option (List (List (List (Nat × Bool)))) := Id.run do
  let n := states.size
  let full := 2 ^ n - 1
  let pre := table states atoms ts
  let targetPre := pack states target
  let posts := actions.map fun a =>
    let after := states.map fun s => step s a
    (pack after target, table after atoms ts)
  let mut goal : List (List (Nat × Bool)) := []
  let mut out : List (List (List (Nat × Bool))) := [[]]
  for back in [0:depth] do
    let i := depth - 1 - back
    let lasting := cands.getD (cands.size - 1) #[]
    let cs := lasting ++ cands.getD i #[]
    let okPost := posts.map fun (b, tab) => goal.foldl (fun b c => b &&& truth full tab ts.size c) b
    let bads := okPost.foldl (fun o b => o ||| (full ^^^ b)) 0
    let preC := cs.map (truth full pre ts.size)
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

end FormalLearn
