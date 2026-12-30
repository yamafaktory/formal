import FormalFinite

namespace FormalLearn
open Lean Elab Meta Term FormalFinite

structure Atom (σ : Type) where
  text : String
  eval : σ → Array Nat → Bool
  key : String
  args : Array Nat
  shape : Nat

instance {σ : Type} : Inhabited (Atom σ) := ⟨⟨"", fun _ _ => false, "", #[], 0⟩⟩

def Atom.ground {σ : Type} (a : Atom σ) (t : Array Nat) : String :=
  let args := a.args.map (t[·]!)
  let (left, right) := (args.extract 0 (args.size / 2), args.extract (args.size / 2) args.size)
  if a.key.startsWith "=" && toString right < toString left then s!"{a.key} {right ++ left}"
  else s!"{a.key} {args}"

def tuples (n k : Nat) : List (Array Nat) :=
  (List.range k).foldl
    (fun acc _ => acc.flatMap fun t => (List.range n).map fun x => t.push x) [#[]]

abbrev Sorts := Std.HashMap String String

partial def root (m : Sorts) (k : String) : String :=
  match m.get? k with
  | some p => if p == k then k else root m p
  | none => k

def join (m : Sorts) (a b : String) : Sorts :=
  let (ra, rb) := (root m a, root m b)
  if ra == rb then m else m.insert ra rb

partial def infer (st : Name) (r : IO.Ref Sorts) (order : IO.Ref (Array String))
    (numerals : IO.Ref (Array Nat)) (e : Expr) : MetaM (Option String) := do
  let unify (a b : Option String) : MetaM Unit := do
    if let (some a, some b) := (a, b) then r.modify (join · a b)
  if let some value := e.nat? then
    numerals.modify (·.push value)
    return some s!"#{value} {(← numerals.get).size}"
  match e with
  | .mdata _ b => infer st r order numerals b
  | .fvar id => return some s!"x{id.name}"
  | .lam n d b bi =>
    discard <| infer st r order numerals d
    withLocalDecl n bi d fun x => do discard <| infer st r order numerals (b.instantiate1 x)
    return none
  | .forallE n d b bi =>
    discard <| infer st r order numerals d
    withLocalDecl n bi d fun x => do discard <| infer st r order numerals (b.instantiate1 x)
    return none
  | .letE n d v b _ =>
    let held ← infer st r order numerals v
    withLetDecl n d v fun x => do
      unify (some s!"x{x.fvarId!.name}") held
      infer st r order numerals (b.instantiate1 x)
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let .const n _ := f | do
      for a in args do discard <| infer st r order numerals a
      return none
    if n == ``Eq || n == ``Ne || n == ``LT.lt || n == ``LE.le || n == ``GT.gt || n == ``GE.ge then
      let k := args.size
      let a ← infer st r order numerals args[k-2]!
      let b ← infer st r order numerals args[k-1]!
      unify a b
      unless n == ``Eq || n == ``Ne do
        for side in [a, b] do if let some side := side then order.modify (·.push side)
      return none
    if n == ``List.length then return ← infer st r order numerals args[1]!
    if n == ``ite then
      discard <| infer st r order numerals args[1]!
      let a ← infer st r order numerals args[args.size-2]!
      let b ← infer st r order numerals args[args.size-1]!
      unify a b
      return a <|> b
    if n == st ++ `mk then
      for (field, a) in (getStructureFields (← getEnv) st).zip args do
        lambdaTelescope a fun xs body => do
          for h : i in [0:xs.size] do
            unify (some s!"x{xs[i].fvarId!.name}") (some s!"{field}.{i}")
          unify (← infer st r order numerals body) (some s!"{field}.r")
      return none
    if n.getPrefix == st &&
        (getStructureFields (← getEnv) st).contains (n.componentsRev.headD .anonymous) then
      let field := n.componentsRev.headD .anonymous
      for h : i in [1:args.size] do
        unify (← infer st r order numerals args[i]!) (some s!"{field}.{i-1}")
      return some s!"{field}.r"
    for a in args do discard <| infer st r order numerals a
    return none
  | .proj s i b =>
    discard <| infer st r order numerals b
    if s == st then return (getStructureFields (← getEnv) st)[i]?.map fun f => s!"{f}.r"
    return none
  | _ => return none

def together : Nat := 5

structure Shape where
  counts : Array Nat
  ordered : Array Bool
deriving Inhabited

def Shape.vars (h : Shape) : Nat := h.counts.foldl (· + ·) 0

def Shape.blocks (h : Shape) : List (Nat × Nat × Bool) :=
  (h.counts.toList.zip h.ordered.toList).foldl (fun (out, start) (n, ordered) =>
    (out ++ [(start, n, ordered)], start + n)) ([], 0) |>.1

def pick (n k : Nat) (ordered : Bool) : List (Array Nat) :=
  (tuples n k).filter fun t => (List.range k).all fun i => (List.range i).all fun j =>
    if ordered then t[j]! < t[i]! else t[j]! != t[i]!

def Shape.tuples (h : Shape) (n : Nat) : Array (Array Nat) :=
  (h.blocks.foldl (fun acc (_, k, ordered) =>
    acc.flatMap fun t => (pick n k ordered).map fun u => t ++ u) [#[]]).toArray

def Shape.guards (h : Shape) : List String :=
  h.blocks.flatMap fun (start, n, ordered) =>
    if ordered then (List.range (n - 1)).map fun i => s!"v{start + i} < v{start + i + 1}"
    else (List.range n).flatMap fun i => (List.range i).map fun j => s!"v{start + j} ≠ v{start + i}"

def Shape.images (small big : Shape) : List (Array Nat) :=
  if (small.counts.zip big.counts).all (fun (a, b) => a ≤ b) then
    (small.blocks.zip big.blocks).foldl (fun acc ((_, k, ordered), (start, n, _)) =>
      acc.flatMap fun t => (pick n k ordered).map fun u => t ++ u.map (start + ·)) [#[]]
  else []

def shapesUpTo (most : Array Nat) (ordered : Array Bool) (total : Nat) : Array Shape :=
  let all := most.foldl (fun acc k => acc.flatMap fun c =>
    let left := total - c.foldl (· + ·) 0
    (List.range (min k left + 1)).map fun n => c.push n) [#[]]
  let all := all.map fun c => Shape.mk c ordered
  ((List.range (total + 1)).flatMap fun n => all.filter fun h => h.vars == n).toArray

def mostShapes : Nat := 300

def shapes (most : Array Nat) (ordered : Array Bool) (total : Nat) : Array Shape := Id.run do
  let mut found := shapesUpTo most ordered 0
  for n in [1:total + 1] do
    let more := shapesUpTo most ordered n
    if more.size > mostShapes then break
    found := more
  return found

structure Lang (σ : Type) where
  shapes : Array Shape
  atoms : List (Atom σ)

elab "formal_lang " t:ident k:num holes:num " from " cs:ident* : term => do
  let n ← realizeGlobalConstNoOverload t
  let k := k.getNat
  let equal := holes.getNat == 4
  let env ← getEnv
  let space := n.getPrefix
  let r ← IO.mkRef ({} : Sorts)
  let order ← IO.mkRef (#[] : Array String)
  let numerals ← IO.mkRef (#[] : Array Nat)
  let called ← IO.mkRef (#[] : Array Name)
  let flat (v : Expr) : MetaM Expr := Meta.transform v (pre := fun e => do
    if let some app ← matchMatcherApp? e then return .visit (mkAppN (mkConst `alts) app.alts)
    if let .const c us := e.getAppFn then
      if c.getPrefix == space then
        if let some (.defnInfo info) := env.find? c then
          called.modify (·.push c)
          return .visit ((info.value.instantiateLevelParams info.levelParams us).beta e.getAppArgs)
    return .continue)
  let mut existential := false
  for (c, at_) in cs.toList.zipIdx do
    let c ← realizeGlobalConstNoOverload c
    if let some v := (← getConstInfo c).value? then
      let v ← flat v
      existential := existential || (at_ != 0 && (v.find? (·.isConstOf ``Exists)).isSome)
      discard <| infer n r order numerals v
  let isNat (e : Expr) : MetaM Bool := return (← whnf e).isConstOf ``Nat
  let mut predicates : Array (Name × Array String × Bool) := #[]
  for c in ((← called.get).toList.eraseDups.toArray.qsort (·.toString < ·.toString)) do
    let some (.defnInfo info) := env.find? c | continue
    let found ← forallTelescope info.type fun xs b => do
      let some x := xs[0]? | return none
      unless (← inferType x).isConstOf n && xs.size > 1 do return none
      unless ← xs.allM (fun x => return (← x.fvarId!.getBinderInfo).isExplicit) do return none
      let given ← (xs.extract 1 xs.size).allM (fun x => do isNat (← inferType x))
      unless given do return none
      let app := mkAppN (mkConst c) xs
      let bool := (← whnf b).isConstOf ``Bool
      unless bool do
        unless b.isProp do return none
        let .some _ ← trySynthInstance (← mkAppM ``Decidable #[app]) | return none
      let body ← flat app
      if (body.find? fun e => (e.isForall && !e.isArrow) || e.isConstOf ``Exists).isSome then
        return none
      discard <| infer n r order numerals body
      return some (xs.extract 1 xs.size |>.map fun x => s!"x{x.fvarId!.name}", bool)
    if let some (ps, bool) := found then predicates := predicates.push (c, ps, bool)
  let sorts ← r.get
  let compared := ((← order.get).map (root sorts)).toList
  let preds := predicates.map fun (c, ps, bool) => (c, ps.map (root sorts), bool)
  let mut names : Array String := #[]
  let mut fields : Array (Name × Array String × Name × String) := #[]
  for f in getStructureFields env n do
    let ty ← inferType (mkConst (n ++ f))
    let (ok, arity, res) ← forallTelescope ty fun xs b => do
      let ds ← (xs.extract 1 xs.size).mapM fun x => do isNat (← inferType x)
      let b ← whnf b
      let res := if equal && b.isAppOf ``List then some ``List else b.constName?
      return (ds.all id, xs.size - 1, res.getD .anonymous)
    unless ok do continue
    let ps := (List.range arity).toArray.map fun i => root sorts s!"{f}.{i}"
    let rs := root sorts s!"{f}.r"
    for p in ps do unless names.contains p do names := names.push p
    if res == ``Nat || (res == ``List && compared.contains rs) then
      unless names.contains rs do names := names.push rs
    fields := fields.push (f, ps, res, rs)
  let preds := preds.filter fun (_, ps, _) => ps.all names.contains
  let widest (p : String) :=
    (fields.map (·.2.1) ++ preds.map (·.2.1)).foldl (fun m ps => max m (ps.filter (· == p)).size) k
  let all := shapes (names.map widest) (names.map compared.contains) together
  let mut out : Array (TSyntax `term) := #[]
  let numerals ← numerals.get
  let numbered := if holes.getNat ≥ 3 then numerals.toList.zipIdx 1 else []
  let constants (p : String) : List Nat :=
    let same := numbered.filter fun (value, at_) => root sorts s!"#{value} {at_}" == p
    (same.map (·.1)).eraseDups.take 4
  let mut comparing := decide (holes.getNat < 2)
  for (h, at_) in all.toList.zipIdx do
    let id := quote at_
    let blocks := h.blocks.toArray
    let places (p : String) : List Nat := match blocks[names.idxOf p]? with
      | some (start, n, _) => (List.range n).map (start + ·)
      | none => []
    let choices (ps : Array String) : List (Array Nat) :=
      ps.foldl (fun acc p => acc.flatMap fun t => (places p).map fun i => t.push i) [#[]]
    let nth (i : Nat) : TermElabM (TSyntax `term) := `(v[$(quote i)]!)
    let value (f res : Name) (vs : Array Nat) : String :=
      let base := " ".intercalate (s!"s.{f}" :: vs.toList.map fun i => s!"v{i}")
      if res == ``List then s!"({base}).length" else base
    let number (f res : Name) (args : Array (TSyntax `term)) : TermElabM (TSyntax `term) :=
      let id := mkIdent (n ++ f)
      if res == ``List then `(List.length ($id s $args*)) else `($id s $args*)
    for p in names do
      for i in places p do
        for c in constants p do
          comparing := true
          out := out.push (← `(Atom.mk $(quote s!"v{i} = {c}")
            (fun _ v => v[$(quote i)]! == $(quote c))
            $(quote s!"#{c}") $(quote #[i]) $id))
    for (f, ps, res, rs) in fields do
      let pid := mkIdent (n ++ f)
      for vs in choices ps do
        let args ← vs.mapM nth
        let base := value f res vs
        if res == ``Bool then
          out := out.push (← `(Atom.mk $(quote s!"{base} = true") (fun s v => $pid s $args*)
            $(quote s!"{f}") $(quote vs) $id))
        else if res == ``Nat || res == ``List then
          let here ← number f res args
          for w in places rs do
            if equal && !compared.contains rs then
              comparing := true
              out := out.push (← `(Atom.mk $(quote s!"{base} = v{w}")
                (fun s v => $here == v[$(quote w)]!) $(quote s!"{f}=")
                $(quote (vs.push w)) $id))
              continue
            out := out.push (← `(Atom.mk $(quote s!"{base} < v{w}")
              (fun s v => decide ($here < v[$(quote w)]!)) $(quote s!"{f}<")
              $(quote (vs.push w)) $id))
            if holes.getNat != 0 && compared.contains rs then
              out := out.push (← `(Atom.mk $(quote s!"v{w} < {base}")
                (fun s v => decide (v[$(quote w)]! < $here)) $(quote s!"<{f}")
                $(quote (vs.push w)) $id))
          let numerals := if res == ``List then (0 :: constants rs).eraseDups else constants rs
          for c in numerals do
            comparing := true
            out := out.push (← `(Atom.mk $(quote s!"{base} = {c}")
              (fun s v => $here == $(quote c)) $(quote s!"{f}#{c}") $(quote vs) $id))
          if (holes.getNat == 2 || equal) && compared.contains rs then
            for (g, gs, gres, grs) in fields do
              unless (gres == ``Nat || gres == ``List) && grs == rs do continue
              for ws in choices gs do
                if f == g && vs == ws then continue
                let other ← number g gres (← ws.mapM nth)
                let right := value g gres ws
                comparing := true
                out := out.push (← `(Atom.mk $(quote s!"{base} < {right}")
                  (fun s v => decide ($here < $other)) $(quote s!"{f}<{g}")
                  $(quote (vs ++ ws)) $id))
                if s!"{f} {vs}" < s!"{g} {ws}" then
                  out := out.push (← `(Atom.mk $(quote s!"{base} = {right}")
                    (fun s v => decide ($here = $other))
                    $(quote (if f == g then s!"={f}" else s!"{f}={g}"))
                    $(quote (vs ++ ws)) $id))
        else if let some (.inductInfo info) := env.find? res then
          for c in info.ctors do
            let .ctorInfo made ← getConstInfo c | continue
            if made.numFields != 0 then continue
            let m := mkIdent c
            out := out.push (← `(Atom.mk $(quote s!"{base} = {c}")
              (fun s v => match ($pid s $args*) with | $m => true | _ => false)
              $(quote s!"{f}={c}") $(quote vs) $id))
      if res == ``Bool && holes.getNat != 0 then
        for hole in List.range ps.size do
          for vs in choices (ps.eraseIdxIfInBounds hole) do
            let rest ← vs.mapM nth
            let args := (rest.extract 0 hole).push (← `(w)) ++ rest.extract hole rest.size
            let shown := vs.toList.map (fun i => s!"v{i}")
            let shown := shown.take hole ++ ["w"] ++ shown.drop hole
            unless equal do
              out := out.push (← `(Atom.mk
                $(quote s!"(∃ w, s.{f} {String.intercalate " " shown} = true)")
                (fun s v => (List.range bound).any fun w => $pid s $args*)
                $(quote s!"∃{f}{hole}") $(quote vs) $id))
            for (g, gs, gres, grs) in fields do
              unless gs.isEmpty && gres == ``Nat && compared.contains grs do continue
              unless ps[hole]? == some grs do continue
              let most := mkIdent (n ++ g)
              if equal then
                comparing := true
                out := out.push (← `(Atom.mk
                  $(quote s!"(∃ w, w < s.{g} ∧ s.{f} {String.intercalate " " shown} = false)")
                  (fun s v => (List.range (min bound ($most s))).any fun w => !($pid s $args*))
                  $(quote s!"∃{f}{hole}<{g}") $(quote vs) $id))
                continue
              out := out.push (← `(Atom.mk
                $(quote s!"(∃ w, w ≤ s.{g} ∧ s.{f} {String.intercalate " " shown} = true)")
                (fun s v => (List.range (min bound ($most s + 1))).any fun w => $pid s $args*)
                $(quote s!"∃{f}{hole}≤{g}") $(quote vs) $id))
      if res == ``Bool && holes.getNat == 3 && existential then
        for second in List.range ps.size do
          for first in List.range second do
            for vs in choices ((ps.eraseIdxIfInBounds second).eraseIdxIfInBounds first) do
              comparing := true
              let rest ← vs.mapM nth
              let fill {α : Type} (known : Array α) (w u : α) : Array α :=
                (known.insertIdxIfInBounds first w).insertIdxIfInBounds second u
              let shown := " ".intercalate (fill (vs.map fun i => s!"v{i}") "w" "u").toList
              let args := fill rest (← `(w)) (← `(u))
              out := out.push (← `(Atom.mk $(quote s!"(∃ w u, s.{f} {shown} = true)")
                (fun s v => (List.range bound).any fun w =>
                  (List.range bound).any fun u => $pid s $args*)
                $(quote s!"∃{f}{first},{second}") $(quote vs) $id))
    for (c, ps, bool) in preds do
      for vs in choices ps do
        let args ← vs.mapM nth
        let base := s!"_root_.{c} s {String.intercalate " " (vs.toList.map fun i => s!"v{i}")}"
        let shown := if bool then s!"{base} = true" else base
        out := out.push (← `(Atom.mk $(quote shown) (fun s v => decide ($(mkIdent c) s $args*))
          $(quote s!"{c}") $(quote vs) $id))
  unless comparing do out := #[]
  let mut shown : Array (TSyntax `term) := #[]
  for h in all do shown := shown.push (← `(Shape.mk $(quote h.counts) $(quote h.ordered)))
  let mut listed ← `([])
  for part in List.range (out.size / 100 + 1) do
    listed ← `($listed ++ [$(out.extract (part * 100) (part * 100 + 100)),*])
  elabTerm (← `(Lang.mk #[$shown,*] ($listed))) none

def text {σ : Type} (lang : Lang σ) (c : List (Nat × Bool)) : String :=
  let atoms := lang.atoms.toArray
  let lits := c.map fun (i, p) => if p then atoms[i]!.text else s!"¬({atoms[i]!.text})"
  let body := " ∨ ".intercalate lits
  let shape := (lang.shapes)[match c with | (i, _) :: _ => atoms[i]!.shape | [] => 0]!
  let vars := (List.range shape.vars).map fun i => s!"v{i}"
  if vars.isEmpty then body
  else s!"∀ {" ".intercalate vars} : Nat, {String.join (shape.guards.map (· ++ " → "))}({body})"

end FormalLearn
