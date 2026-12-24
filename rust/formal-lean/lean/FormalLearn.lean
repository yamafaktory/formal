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
  | .letE _ _ v b _ =>
    discard <| infer st r order numerals v
    infer st r order numerals (b.instantiate1 v)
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

class Draw (α : Type) where
  count : Nat
  nth : Nat → α
  vary : Nat → α → α := fun i _ => nth (i % count)
  tables : α → α × Unit := fun a => (a, ())

/-- The value with a table for each function in it, so that a lookup does not run every step that
led to the value. `Draw.tables` gives a pair, because Lean compiles a definition that gives a
function to one that builds the table at each lookup. -/
@[noinline] def Draw.keep {α : Type} [Draw α] (a : α) : α := (Draw.tables a).1

instance (priority := low) {α : Type} [Samples α] : Draw (Option α) :=
  { count := (Samples.all (α := Option α)).length
    nth := fun i => ((Samples.all (α := Option α))[i]?).join }

def drawn {α : Type} (a : α) (rest : List α) : Draw α :=
  { count := rest.length + 1, nth := fun i => (a :: rest).getD i a }

instance [Bound] : Draw Nat := drawn 0 ((List.range bound).drop 1)
instance [Bound] : Draw Int := drawn 0 ((Samples.all (α := Int)).drop 1)
instance : Draw Bool := drawn false [true]
instance {α β : Type} [Draw α] [Draw β] : Draw (α × β) :=
  ⟨Draw.count α * Draw.count β, fun i =>
    (Draw.nth (i % Draw.count α), Draw.nth (i / Draw.count α)),
    fun i (a, b) => if i % 2 == 0 then (Draw.vary (i / 2) a, b) else (a, Draw.vary (i / 2) b),
    fun (a, b) => (((Draw.tables a).1, (Draw.tables b).1), ())⟩

@[noinline] def looked {β : Type} (row : Array (β × Unit)) (f : Nat → β) (n : Nat) : β :=
  match row[n]? with
  | some b => b.1
  | none => f n

instance [Bound] {β : Type} [Draw β] : Draw (Nat → β) :=
  ⟨Draw.count β ^ bound, fun i n =>
    if n < bound then Draw.nth (i / Draw.count β ^ n % Draw.count β) else Draw.nth 0,
    fun i f n => if n == i % bound then Draw.vary (i / bound) (f n) else f n,
    fun f => (looked ((Array.range bound).map fun n => Draw.tables (f n)) f, ())⟩

def listAt {β : Type} [Draw β] : Nat → Nat → List β
  | 0, _ => []
  | most + 1, i =>
    if i == 0 then [] else
    let n := Draw.count β
    Draw.nth ((i - 1) % n) :: listAt most ((i - 1) / n)

instance [Bound] {β : Type} [Draw β] : Draw (List β) :=
  ⟨(List.range (bound + 1)).foldl (fun total _ => total * Draw.count β + 1) 0, listAt bound,
    fun i l => match i % 3 with
      | 0 => l.drop 1
      | 1 => l ++ [Draw.nth (i / 3 % Draw.count β)]
      | _ => l.modify (i / 3 % l.length) (Draw.vary (i / 3 / l.length)),
    fun l => (l.map fun a => (Draw.tables a).1, ())⟩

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
    let one := ctors.length == 1
    let mut drawn : Option (TSyntax `term × TSyntax `term) := none
    let mut varied : Array (TSyntax ``Parser.Term.matchAlt) := #[]
    let mut kept : Array (TSyntax ``Parser.Term.matchAlt) := #[]
    for ctor in ctors.reverse do
      let types ← forallTelescope (← inferType (mkConst ctor.name)) fun xs _ =>
        xs.mapM fun x => inferType x
      let mut value : TSyntax `term ← `($(mkIdent ctor.name))
      let mut rest : TSyntax `term ← `(i)
      let mut total : TSyntax `term ← `(1)
      for ty in types do
        let ty ← exprToSyntax ty
        value ← `($value (Draw.nth ($rest % Draw.count $ty)))
        rest ← `($rest / Draw.count $ty)
        total ← `($total * Draw.count $ty)
      drawn ← match drawn with
        | none => pure (some (total, value))
        | some (count, made) => pure (some (← `($total + $count),
            ← `(if i < $total then $value else (fun i => $made) (i - $total))))
      let fields := (List.range types.size).toArray.map fun j => mkIdent (.mkSimple s!"x{j}")
      let ways := if one then types.size else types.size + 1
      let mut here : TSyntax `term ← `(again (i / $(quote ways)))
      for j in List.range types.size do
        let args ← fields.mapIdxM fun at_ x =>
          if at_ == j then `(Draw.vary (i / $(quote ways)) $x) else `($x)
        here ← `(if i % $(quote ways) == $(quote j) then $(mkIdent ctor.name) $args* else $here)
      let named := mkIdent ctor.name
      varied := varied.push (← `(Parser.Term.matchAltExpr| | $named $fields* => $here))
      let parts ← fields.mapM fun x => `((Draw.tables $x).1)
      kept := kept.push
        (← `(Parser.Term.matchAltExpr| | $named $fields* => ($named $parts*, ())))
    let some (count, made) := drawn | throwError "an empty type"
    let body ← `(
      let count := $count
      let nth := fun i => $made
      let again := fun i => nth (i % count)
      Draw.mk count nth (fun i s => match s with $varied:matchAlt*)
        (fun s => match s with $kept:matchAlt*))
    elabTerm body (some type)

abbrev small {n : Nat} : Draw (Fin (n + 1)) := drawn 0 ((List.finRange (n + 1)).drop 1)

@[noinline] def found {α β : Type} [BEq α] (keys : List α) (row : Array (β × Unit)) (f : α → β)
    (a : α) : β :=
  looked row (fun _ => f a) (keys.idxOf a)

abbrev keyed {α β : Type} [Samples α] [BEq α] [Draw β] : Draw (α → β) :=
  let keys : List α := Samples.all
  ⟨Draw.count β ^ keys.length, fun i a =>
    let n := keys.idxOf a
    if n < keys.length then Draw.nth (i / Draw.count β ^ n % Draw.count β) else Draw.nth 0,
    fun i f a =>
      let n := max keys.length 1
      if keys.idxOf a == i % n then Draw.vary (i / n) (f a) else f a,
    fun f => (found keys (keys.toArray.map fun a => Draw.tables (f a)) f, ())⟩

def mostTables : Nat := 256

def mixed (i : Nat) : Nat :=
  let word := fun (k : Nat) =>
    let a : UInt64 := UInt64.ofNat (4 * i + k) * 0x9E3779B97F4A7C15
    let b := (a ^^^ (a >>> 30)) * 0xBF58476D1CE4E5B9
    let c := (b ^^^ (b >>> 27)) * 0x94D049BB133111EB
    (c ^^^ (c >>> 31)).toNat
  (List.range 4).foldl (fun acc k => (acc <<< 64) ||| word k) 0

def tables (α β : Type) [Samples α] [BEq α] [Samples β] : List (α → β) :=
  let keys := (Samples.all (α := α)).toArray
  let values := (Samples.all (α := β)).toArray
  let size := values.size
  (List.range (min (size ^ keys.size) mostTables)).filterMap fun i =>
    let i := if size ^ keys.size ≤ mostTables then i else mixed i % size ^ keys.size
    let row := (Array.range keys.size).filterMap fun k => values[i / size ^ k % size]?
    values[0]?.map fun first a =>
      match keys.findIdx? (· == a) with
      | some k => row.getD k first
      | none => first

instance (priority := low) {α β : Type} [Samples α] [BEq α] [Samples β] : Samples (α → β) :=
  ⟨tables α β⟩

def draw (σ : Type) [Draw σ] (most : Nat) : Array σ :=
  let n := Draw.count σ
  (Array.range (min n most)).map fun i => Draw.keep (Draw.nth (if n ≤ most then i else mixed i % n))

def chosen (total most : Nat) : List Nat :=
  if total ≤ most then List.range total
  else List.range (most / 2) ++ (List.range (most - most / 2)).map fun i => mixed i % total

elab "formal_some " t:ident : term => do
  let n ← realizeGlobalConstNoOverload t
  let .inductInfo info ← getConstInfo n | throwError "not an inductive type"
  let mut out ← `([])
  for c in info.ctors.reverse do
    let types ← forallTelescope (← getConstInfoCtor c).type fun xs _ => xs.mapM fun x => inferType x
    let xs := (Array.range types.size).map fun i => mkIdent (.mkSimple s!"x{i}")
    let all := (Array.range types.size).map fun i => mkIdent (.mkSimple s!"all{i}")
    let mut total ← `(1)
    for a in all do total ← `($total * Array.size $a)
    let mut body ← `(some ($(mkIdent c) $xs*))
    for (x, a) in (xs.zip all).reverse do
      body ← `((($a)[i % Array.size $a]?).bind fun $x => let i := i / Array.size $a; $body)
    let mut made ← `((chosen $total 4000).filterMap fun i => $body)
    for (a, type) in all.zip types do
      made ← `(let $a := List.toArray (Samples.all (α := $(← exprToSyntax type))); $made)
    out ← `($made ++ $out)
  elabTerm out (some (← mkAppM ``List #[mkConst n]))

partial def holdsFunction (type : Expr) (seen : List Name := []) : MetaM Bool := do
  let type ← whnf type
  if type.isForall then return !(← isProp type)
  if ← type.getAppArgs.anyM fun arg => do
    if (← inferType arg).isType then holdsFunction arg seen else return false then return true
  let .const n us := type.getAppFn | return false
  if seen.contains n then return false
  let some (.inductInfo info) := (← getEnv).find? n | return false
  info.ctors.anyM fun c => do
    let made ← instantiateForall (← instantiateTypeLevelParams (← getConstInfo c).toConstantVal us)
      (type.getAppArgs.extract 0 info.numParams)
    forallTelescope made fun xs _ => xs.anyM fun x => do holdsFunction (← inferType x) (n :: seen)

/-- Each value of a type, or a sample of them when the type holds a function. -/
elab "formal_listed " t:ident : term => do
  let n ← realizeGlobalConstNoOverload t
  let body ← if ← holdsFunction (mkConst n) then `(formal_some $t) else `(formal_samples $t)
  elabTerm body (some (← mkAppM ``List #[mkConst n]))

def near {σ : Type} [Draw σ] (reached : Array σ) (most : Nat) : Array σ :=
  if reached.isEmpty then #[] else
  (Array.range most).filterMap fun i => (reached[mixed (2 * i) % reached.size]?).map fun s =>
    Draw.keep ((List.range (1 + i % 2)).foldl
      (fun s k => Draw.vary (mixed (2 * i + 1 + k * most * 2)) s) s)

class Shown (α : Type) where
  text : α → String

instance (priority := low) {α : Type} : Shown α := ⟨fun _ => "?"⟩
instance {α : Type} [Repr α] : Shown α := ⟨fun a => (repr a).pretty 1000000000⟩

class Beyond (α : Type) where
  key : Option α

instance (priority := low) {α : Type} : Beyond α := ⟨none⟩
instance : Beyond Nat := ⟨some 1000003⟩
instance : Beyond Int := ⟨some 1000003⟩

abbrev Row := List String × String

class Cells (α : Type) where
  cells : α → List Row

instance (priority := low) {α : Type} [Repr α] : Cells α :=
  ⟨fun a => [([], (repr a).pretty 1000000000)]⟩

def usual (values : List (List Row)) : List Row :=
  (values.eraseDups.foldl (fun (best : List Row × Nat) value =>
    let n := values.count value
    if n > best.2 then (value, n) else best) ([], 0)).1

instance {α β : Type} [Samples α] [Repr α] [Beyond α] [Cells β] : Cells (α → β) :=
  ⟨fun f =>
    let known : List (String × List Row) := Samples.all.map fun a => (reprStr a, Cells.cells (f a))
    let rest := match Beyond.key (α := α) with
      | some a => Cells.cells (f a)
      | none => usual (known.map (·.2))
    let all : List (String × List Row) := known ++ [("_", rest)]
    all.flatMap fun (key, rows) =>
      rows.map fun (keys, value) => (key :: keys, value)⟩

def needed (rows : List Row) : List Row :=
  rows.foldr (fun row kept =>
    let covers := fun (other : Row) => (other.1.zip row.1).all fun (a, b) => a == "_" || a == b
    if (kept.find? covers).any (·.2 == row.2) then kept else row :: kept) []

instance (priority := low) {α β : Type} [Cells (α → β)] : Repr (α → β) where
  reprPrec f prec :=
    let text := match needed (Cells.cells f) with
      | [(keys, value)] => s!"fun {" ".intercalate keys} => {value}"
      | rows => "fun " ++ " ".intercalate (rows.map fun (keys, value) =>
          s!"| {", ".intercalate keys} => {value}")
    Repr.addAppParen text prec

def simplest {σ α : Type} [Shown σ] (found : List (σ × α × σ)) : Option (σ × α × σ) :=
  (found.foldl (fun (best : Option (Nat × σ × α × σ)) one =>
    let n := (Shown.text one.1).length
    match best with
    | some (least, _) => if n < least then some (n, one) else best
    | none => some (n, one)) none).map (·.2)

def breaking {σ α : Type} [Draw σ] [Shown σ] (reached : Array σ) (near most : Nat)
    (step : σ → α → σ) (actions : List α) (invariants : List (String × (σ → Bool)))
    (holds : σ → Bool) : Option (σ × α × σ) := Id.run do
  for changes in [1, 2] do
    let mut found := []
    for i in [0:near] do
      if found.length ≥ most then break
      let some base := reached[i / 8 % reached.size]? | break
      let s := (List.range changes).foldl (fun s k => Draw.vary (mixed (2 * i + k)) s) base
      unless invariants.all (·.2 s) do continue
      if let some a := actions.find? fun a => !holds (step s a) then
        found := (s, a, step s a) :: found
    if let some step := simplest found then return some step
  return none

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

def sample {σ : Type} (all : Array σ) (most : Nat) : Array σ :=
  let n := all.size
  if n ≤ most then all else (Array.range most).filterMap fun i => all[(i * 7919 + 13) % n]?

abbrev Clause := List (Nat × Bool)

def table [Bound] {σ : Type} (lang : Lang σ) (states : Array σ) : Array (Array Nat) := Id.run do
  let tuples := lang.shapes.map (·.tuples bound)
  let mut memo : Std.HashMap String Nat := ∅
  let mut out := #[]
  for a in lang.atoms do
    let mut row := #[]
    for t in tuples[a.shape]! do
      let key := a.ground t
      match memo.get? key with
      | some b => row := row.push b
      | none =>
        let b := pack states fun s => a.eval s t
        memo := memo.insert key b
        row := row.push b
    out := out.push row
  return out

def truth (full : Nat) (tab : Array (Array Nat)) (c : Clause) : Nat :=
  let width := match c with | (i, _) :: _ => (tab.getD i #[]).size | [] => 0
  (List.range width).foldl (fun acc t =>
    if acc == 0 then 0 else
    acc &&& c.foldl (fun o (i, p) =>
      let b := (tab.getD i #[]).getD t 0
      o ||| (if p then b else full ^^^ b)) 0) full

abbrev Names := Std.HashMap (Nat × String) Nat

def Lang.names {σ : Type} (lang : Lang σ) : Names :=
  lang.atoms.zipIdx.foldl (fun m (a, i) =>
    m.insert (a.shape, a.ground (Array.range ((lang.shapes[a.shape]!).vars))) i) ∅

def Lang.renamed {σ : Type} (lang : Lang σ) (names : Names) (atoms : Array (Atom σ)) (to : Nat)
    (image : Array Nat) (c : Clause) : Option Clause :=
  let moved := c.filterMap fun (i, p) =>
    (names.get? (to, atoms[i]!.ground image)).map fun j => (j, p)
  if moved.length == c.length then some moved else none

def same (c d : Clause) : Bool := c.length == d.length && c.all d.contains

def Lang.mirrors {σ : Type} (lang : Lang σ) (cs : Array Clause) (chosen : List Nat) : List Nat :=
  let names := lang.names
  let atoms := lang.atoms.toArray
  chosen.foldl (fun out i =>
    match cs.getD i [] with
    | [] => out
    | (a, p) :: rest =>
      let at_ := atoms[a]!.shape
      let images := (lang.shapes[at_]!).blocks.foldl (fun acc (start, n, _) =>
        acc.flatMap fun t => (pick n n false).map fun u => t ++ u.map (start + ·)) [#[]]
      images.foldl (fun out image =>
        match lang.renamed names atoms at_ image ((a, p) :: rest) with
        | none => out
        | some c => match cs.findIdx? (same c) with
          | some j => if out.contains j then out else out ++ [j]
          | none => out) out) chosen

/-- The clauses of `cs` that say what clause `i` says when two of its variables are equal. -/
def Lang.merged {σ : Type} (lang : Lang σ) (names : Names) (atoms : Array (Atom σ))
    (cs : Array Clause) (i : Nat) : List Nat :=
  match cs.getD i [] with
  | [] => []
  | (a, p) :: rest =>
    let own := lang.shapes[atoms[a]!.shape]!
    lang.shapes.toList.zipIdx.flatMap fun (small, to) =>
      let pairs := own.counts.toList.zip small.counts.toList
      if own.vars != small.vars + 1 || pairs.any (fun (n, k) => n < k) then [] else
      let images := (own.blocks.zip small.blocks).foldl (fun acc ((_, n, _), (start, k, _)) =>
        let onto := (FormalLearn.tuples k n).filter fun t => (List.range k).all t.contains
        acc.flatMap fun t => onto.map fun u => t ++ u.map (start + ·)) [#[]]
      images.filterMap fun image => do
        let moved ← lang.renamed names atoms to image ((a, p) :: rest)
        guard (!moved.any fun (a, p) => moved.contains (a, !p))
        cs.findIdx? fun d => !d.isEmpty && d.all moved.contains

/-- How many pairs of a partial clause and a literal the learner tries for one length. -/
def pairs : Nat := 300000

def clauses [Bound] {σ : Type} (lang : Lang σ) (reached : Array σ) (longest : Nat)
    (most : Nat := pairs) : Array Clause := Id.run do
  let atoms := lang.atoms.toArray
  let tab := table lang reached
  let wide := reached.size
  let names := lang.names
  let mut found : Array Clause := #[]
  let mut known : Array (Array Clause) := lang.shapes.map fun _ => #[]
  for (h, at_) in lang.shapes.toList.zipIdx do
    let width := (h.tuples bound).size
    if width == 0 then continue
    let full := 2 ^ (wide * width) - 1
    let own := (Array.range atoms.size).filter fun i => atoms[i]!.shape == at_
    let lits : Array (Nat × Bool × Nat) := own.flatMap fun i =>
      let b := (tab.getD i #[]).foldr (fun part acc => (acc <<< wide) ||| part) 0
      #[(i, true, b), (i, false, full ^^^ b)]
    let mut level : Array (Clause × Nat × Nat) := #[([], 0, 0)]
    for _ in [0:longest] do
      let mut next : Array (Clause × Nat × Nat) := #[]
      for (c, from_, b) in level do
        for x in [from_:lits.size] do
          let (i, p, bx) := lits[x]!
          if c.any (·.1 == i) then continue
          let u := b ||| bx
          if u == b then continue
          let c' := c ++ [(i, p)]
          if u != full then
            if next.size * lits.size ≤ most then next := next.push (c', x + 1, u)
          else
            let used := (c'.flatMap fun (i, _) => atoms[i]!.args.toList).eraseDups
            if used.length == h.vars && !known[at_]!.any (fun d => d.all c'.contains) then
              found := found.push c'
              for (big, to) in lang.shapes.toList.zipIdx do
                if to < at_ then continue
                for image in h.images big do
                  if let some moved := lang.renamed names atoms to image c' then
                    known := known.modify to (·.push moved)
      level := next
      if level.size * lits.size > most then break
  return found

def blocking [Bound] {σ : Type} (lang : Lang σ) (states : Array σ) (cs : Array Clause) :
    Array Clause :=
  let full := 2 ^ states.size - 1
  let tab := table lang states
  cs.filter fun c => truth full tab c != full

/-- The actions of each constructor apart, once for each binary digit of their number. So a run
takes the only action of a constructor rarely, but far more often than among all the actions. -/
def alike {α : Type} (kind : α → Nat) (actions : List α) : Array (Array α) :=
  (actions.map kind).eraseDups.toArray.flatMap fun k =>
    let own := (actions.filter (kind · == k)).toArray
    Array.replicate (own.size.log2 + 1) own

def picked {α : Type} (actions : Array (Array α)) (i : Nat) : Option α := do
  let own ← actions[i % actions.size]?
  own[i / actions.size % own.size]?

def steps {σ α : Type} [BEq σ] [Draw σ] (step : σ → α → σ) (actions : List α) (s : σ) :
    Array (σ × σ) :=
  actions.foldl (fun out a =>
    let t := step s a
    if unmoved s t then out else out.push (s, Draw.keep t)) #[]

def spread {σ τ : Type} (all : Array σ) (f : Array σ → Array τ) : Array τ :=
  let share := all.size / 8 + 1
  let parts := (List.range 8).map fun i => Task.spawn fun _ =>
    f (all.extract (i * share) (i * share + share))
  parts.foldl (fun out part => out ++ part.get) #[]

def moves {σ α : Type} [BEq σ] [Draw σ] (states : Array σ) (step : σ → α → σ)
    (actions : List α) : Array (σ × σ) :=
  spread states (·.flatMap (steps step actions))

/-- The states that runs of the machine reach from `starts` while `holds` stays true. A small change
to a reached state grows on such a run into one from which a step breaks a property. -/
def drift {σ α : Type} [BEq σ] [Draw σ] (starts : Array σ) (step : σ → α → σ)
    (actions : Array (Array α)) (holds : σ → Bool) (length : Nat) : Array σ :=
  let run := fun (s : σ) (seed : Nat) => Id.run do
    let mut s := s
    let mut out := #[]
    for at_ in [0:length] do
      for try_ in [0:60] do
        let some a := picked actions (mixed (60 * (seed * length + at_) + try_)) | break
        let t := step s a
        if unmoved s t || !holds t then continue
        s := Draw.keep t
        out := out.push s
        break
    return out
  spread ((Array.range starts.size).zip starts) (·.flatMap fun (seed, s) =>
    if holds s then run s seed else #[])

/-- The states where each clause of `cs` holds. -/
def Lang.where_ [Bound] {σ τ : Type} (lang : Lang σ) (cs : List Clause) (keep : Bool)
    (state : τ → σ) (all : Array τ) : Array τ :=
  let used := (cs.flatMap fun c => c.map (·.1)).eraseDups
  let atoms := lang.atoms.toArray
  let few := { lang with atoms := used.map (atoms[·]!) }
  let full := 2 ^ all.size - 1
  let tab := table few (all.map state)
  let held := cs.foldl (fun b c =>
    b &&& truth full tab (c.map fun (i, p) => (used.idxOf i, p))) full
  ((Array.range all.size).zip all).filterMap fun (i, a) =>
    if held.testBit i == keep then some a else none

/-- The size of the larger instance that `lasting` and `outright` look at. -/
def wide : Nat := 12

/-- At most `most` of the states, from all over the list. -/
def scattered {σ : Type} (states : Array σ) (most : Nat) : Array σ :=
  let stride := states.size / most + 1
  (Array.range most).filterMap fun i => states[i * stride]?

/-- The clauses that a larger instance does not refute in a reached state. A state can hold a
number outside the small one, and there it breaks a clause that seems to hold. -/
def Lang.lasting {σ : Type} (lang : Lang σ) (reached : Array σ) (cs : Array Clause) :
    Array Clause :=
  let _ : Bound := ⟨wide⟩
  let states := scattered reached 100
  let full := 2 ^ states.size - 1
  let tab := table lang states
  cs.filter fun c => truth full tab c == full

/-- At most 20 of `states`, where each clause that is not `lost` holds. A careful look keeps only
those where each one also holds in a larger instance. -/
def Lang.outright {σ : Type} (lang : Lang σ) (careful : Bool) (cs : Array Clause)
    (lost : Array Bool) (states : Array σ) : Array σ :=
  let states := scattered states 20
  if !careful then states else
    let own := (List.range cs.size).filterMap fun i => if lost[i]! then none else cs[i]?
    let _ : Bound := ⟨wide⟩
    lang.where_ own true id states

/-- Goes over the parts of a pool, and chooses clauses until no step breaks the target or a chosen
clause. Each part comes with its states from which a step breaks the target. Says whether it got
there, because sometimes no clause excludes a state, or the time `end_` comes first. Gives nothing
when a step breaks the target from a state where each clause holds that a proof can keep. -/
def widen [Bound] {σ α : Type} [BEq σ] [Draw σ] (parts : Array (Array σ × Array σ))
    (step : σ → α → σ) (actions : List α) (lang : Lang σ) (cs : Array Clause) (visits : Nat)
    (end_ : Nat) (careful : Bool) : IO (Option (List Nat × Bool)) := do
  let mut chosen : List Nat := []
  let mut lost := Array.replicate cs.size false
  let mut quiet := 0
  let names := lang.names
  let atoms := lang.atoms.toArray
  for visit in [0:visits] do
    if quiet == parts.size then return some (chosen, true)
    if (← IO.monoMsNow) > end_ then break
    let (states, doomed) := parts[visit % parts.size]!
    let own := chosen.map (cs.getD · [])
    let doomed := lang.where_ own true id doomed
    let hopeless := !doomed.isEmpty
    let bad := if hopeless then doomed else spread states fun states =>
      let moved := (lang.where_ own true id states).flatMap (steps step actions)
      (lang.where_ own false (·.2) moved).map (·.1)
    quiet := if bad.isEmpty then quiet + 1 else 0
    if bad.isEmpty then continue
    let bad := sample bad 300
    let full := 2 ^ bad.size - 1
    let tab := table lang bad
    let held := cs.map (truth full tab)
    let mut left := full
    for _ in [0:cs.size] do
      if left == 0 then break
      let mut best := (0, 0)
      for i in [0:cs.size] do
        if lost[i]! then continue
        let hit := count (left &&& (full ^^^ held.getD i full)) bad.size
        if hit > best.2 then best := (i, hit)
      if best.2 == 0 then
        let stuck := ((Array.range bad.size).zip bad).filterMap fun (i, s) =>
          if left.testBit i then some s else none
        let stuck := lang.outright careful cs lost stuck
        if stuck.isEmpty then return some (chosen, false)
        if hopeless then return none
        let after := stuck.flatMap fun s => (steps step actions s).map (·.2)
        let all := 2 ^ after.size - 1
        let post := table lang after
        lost := lost.mapIdx fun i gone => gone || truth all post (cs.getD i []) != all
        chosen := chosen.filter (!lost[·]!)
        break
      for i in best.1 :: lang.merged names atoms cs best.1 do
        unless lost[i]! || chosen.contains i do
          chosen := chosen ++ [i]
          left := left &&& held.getD i full
  return some (chosen, quiet == parts.size)

/-- The fields of the state that the atom names, such as `m` and `c` in `s.m v0 < s.c v0`, and its
helper predicate when it is one. -/
def Atom.fields {σ : Type} (a : Atom σ) : List String :=
  (a.text.splitToList fun c => " ()".contains c).filterMap fun name =>
    if name.startsWith "s." then
      some (String.ofList (name.toList.drop 2))
    else if name.startsWith "_root_." then some name else none

/-- After how many milliseconds `fewest` starts no new attempt. The stage prints only at its end, so
an attempt too many would lose the clauses it has. -/
def mostTrying : Nat := 35000

/-- After how many milliseconds the last attempt of `fewest` stops with the clauses it has. -/
def mostWidening : Nat := 50000

/-- The clauses that `widen` chooses, from as few fields of the state as it can. A fact about a
field that the property does not need costs Lean time, and may need more such facts. -/
def fewest [Bound] {σ α : Type} [BEq σ] [Draw σ] (pool : Array σ) (step : σ → α → σ)
    (actions : List α) (target : σ → Bool) (lang : Lang σ) (cs : Array Clause)
    (most visits : Nat) : IO (Array Clause × List Nat) := do
  let started ← IO.monoMsNow
  let named := lang.atoms.toArray.map (·.fields)
  let parts ← IO.lazyPure fun _ =>
    (Array.range ((pool.size + most - 1) / most)).map fun i =>
      let states := pool.extract (i * most) (i * most + most)
      (states, spread states fun states => states.filter fun s =>
        !target s || (steps step actions s).any fun (_, t) => !target t)
  let attempt := fun cs careful =>
    widen parts step actions lang cs visits (started + mostWidening) careful
  let some first ← (← attempt cs false).elim (attempt cs true) (pure ∘ some) | return (cs, [])
  let mut best := (cs, first)
  for field in (lang.atoms.flatMap (·.fields)).eraseDups do
    if (← IO.monoMsNow) - started > mostTrying then break
    let names := fun (c : Clause) => c.any fun (i, _) => named[i]!.contains field
    let fewer := best.1.filter (!names ·)
    if fewer.size == best.1.size then continue
    if best.2.2 && !best.2.1.any (fun i => names (best.1.getD i [])) then continue
    if let some less ← attempt fewer false then
      if less.2 then best := (fewer, less)
  return (best.1, best.2.1)

/-- The clauses that keep a step from breaking `target`, from a state where `assumed` holds. When
`assumed` leaves out a condition of `target`, they also exclude each state where it fails. Gives
nothing when a step breaks `target` from a state where each clause holds that a proof can keep. -/
def chooseWith [Bound] {σ α : Type} [BEq σ] [Draw σ] (all : Array σ) (step : σ → α → σ)
    (actions : List α) (assumed target : σ → Bool) (lang : Lang σ) (cs : Array Clause)
    (most rounds : Nat) (careful : Bool) : Option (List Nat) := Id.run do
  let reached := all.filter assumed
  let mut chosen : List Nat := []
  let mut lost := Array.replicate cs.size false
  let mut pool := reached
  for pass in [0:3] do
    let taken := sample pool most
    let still := (taken.filter (!target ·)).map fun s => (s, s)
    let moved := still ++ moves taken step actions
    let n := moved.size
    let full := 2 ^ n - 1
    let after := moved.map (·.2)
    let before := Task.spawn fun _ => table lang (moved.map (·.1))
    let post := table lang after
    let pre := before.get
    let preC := cs.map (truth full pre)
    let postC := cs.map (truth full post)
    let kept := pack after target
    let mut dropping := true
    while dropping do
      dropping := false
      let own := (List.range cs.size).filter (!lost[·]!)
      let standing := own.foldl (fun b i => b &&& preC[i]!) full
      let broken := standing &&& (full ^^^ own.foldl (fun b i => b &&& postC[i]!) kept)
      if broken == 0 then break
      let stuck := ((Array.range n).zip moved).filterMap fun (i, s, _) =>
        if broken.testBit i then some s else none
      let stuck := lang.outright careful cs lost stuck
      for s in stuck do
        let next := (if target s then #[] else #[s]) ++ (steps step actions s).map (·.2)
        if next.any (!target ·) then return none
        let all := 2 ^ next.size - 1
        let tab := table lang next
        lost := lost.mapIdx fun i gone => gone || truth all tab (cs.getD i []) != all
        dropping := true
    chosen := chosen.filter (!lost[·]!)
    let mut okPre := chosen.foldl (fun b i => b &&& preC[i]!) full
    let mut okPost := chosen.foldl (fun b i => b &&& postC[i]!) kept
    for _ in [0:rounds] do
      let bad := okPre &&& (full ^^^ okPost)
      if bad == 0 then break
      let mut best := (0, 0)
      for i in [0:cs.size] do
        if lost[i]! then continue
        let hit := count (bad &&& (full ^^^ preC[i]!)) n
        if hit > best.2 then best := (i, hit)
      if best.2 == 0 then return some chosen
      chosen := chosen ++ [best.1]
      okPre := okPre &&& preC[best.1]!
      okPost := okPost &&& postC[best.1]!
    if pass == 2 || reached.size ≤ most then break
    pool := lang.where_ (chosen.map (cs.getD · [])) true id reached
  return some chosen

@[inherit_doc chooseWith]
def choose [Bound] {σ α : Type} [BEq σ] [Draw σ] (all : Array σ) (step : σ → α → σ)
    (actions : List α) (assumed target : σ → Bool) (lang : Lang σ) (cs : Array Clause)
    (most rounds : Nat) : List Nat :=
  let attempt := chooseWith all step actions assumed target lang cs most rounds
  (attempt false <|> attempt true).getD []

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
    let reached ← IO.lazyPure fun _ => reach limits.learn
    let cs ← IO.lazyPure fun _ => lang.lasting reached cs.toArray
    let all ← IO.lazyPure fun _ => near reached limits.near ++ draw σ limits.drawn
    let holds := fun s => kept.all (·.2 s)
    let (cs, chosen) ← if deep then do
        let pool ← IO.lazyPure fun _ =>
          let pool := all.filter holds
          sample (pool ++ drift (sample pool 6000) step (alike kind actions) holds 6)
            (max 12000 (mostSteps / (actions.length + 1)))
        fewest pool step actions target lang cs limits.most 400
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
