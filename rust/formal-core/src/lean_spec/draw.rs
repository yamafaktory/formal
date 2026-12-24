//! The inputs that formal draws for a compared function.

use super::{
    LeanSpec,
    compare::of_bits,
    syntax::names,
};

pub(super) const DRAW_IMPORT: &str = "Plausible";

pub(super) const DRAWS: u32 = 100;

/// How many numbers of the code, and of a `<name>.valid`, seed the drawn inputs.
pub const SEEDS: usize = 16;

pub(super) const POOL: u32 = 1_000;

pub(super) const DRAW_HELPERS: &str = "namespace FormalDraw
class Edges (α : Type) where
  edges : List α
  beside : List α := edges.take 3
  passes : Nat := beside.length
  recursive : List α := []
  later : Nat := recursive.length
instance (priority := low) {α : Type} : Edges α := { edges := [] }
def pick {α : Type} [Edges α] [Inhabited α] (k shift : Nat) : α :=
  let all := (Edges.beside (α := α)).toArray
  all[(k + shift * (k / all.size)) % all.size]?.getD default
def passesOf {α : Type} [Edges α] (_ : α) : Nat := Edges.passes (α := α)
def laterOf {α : Type} [Edges α] (_ : α) : Nat :=
  max (Edges.later (α := α)) (Edges.recursive (α := α)).length
def edged (α : Type) [Edges α] [Inhabited α] : List α :=
  if (Edges.edges (α := α)).isEmpty then [default] else Edges.edges
def joined {α β : Type} [Edges α] [Inhabited α] (shift : Nat) (fs : List (α → β)) : List β :=
  let fs := fs.toArray
  let size := (Edges.beside (α := α)).length
  let length := if shift == 0 then max 1 size else max 4 (max fs.size size)
  (List.range length).filterMap fun k => fs[k % fs.size]?.map (· (pick k shift))
instance : Edges Nat := { edges := [0, 1, 2] }
instance : Edges Int := { edges := [0, 1, -1, 2, -2] }
instance : Edges UInt64 := { edges := [0, 1, 2] }
instance : Edges USize := { edges := [0, 1, 2] }
instance : Edges Bool := { edges := [false, true] }
instance : Edges Char := { edges := ['a', ' ', '\\t', '\\n', 'é', '😀'] }
instance : Edges String := { edges := [\"\", \" \", \"a\\n\", \"é\", \"😀\"] }
def wrapped {α β : Type} [Edges α] (f : α → β) : List β :=
  let all := (Edges.beside (α := α)).map f
  all.drop 1 ++ all.take 1
instance {α : Type} [Edges α] : Edges (List α) :=
  { edges := [] :: (Edges.edges (α := α)).map ([·]), beside := [] :: wrapped (α := α) ([·])
    passes := max (Edges.passes (α := α)) ((Edges.beside (α := α)).length + 1)
    later := Edges.later (α := α) }
instance {α : Type} [Edges α] : Edges (Array α) :=
  { edges := (Edges.edges (α := List α)).map List.toArray
    beside := (Edges.beside (α := List α)).map List.toArray, passes := Edges.passes (α := List α)
    later := Edges.later (α := List α) }
instance {α : Type} [Edges α] : Edges (Option α) :=
  { edges := none :: (Edges.edges (α := α)).map some, beside := none :: wrapped (α := α) some
    passes := max (Edges.passes (α := α)) ((Edges.beside (α := α)).length + 1)
    later := Edges.later (α := α) }
instance {α β : Type} [Edges α] [Edges β] [Inhabited α] [Inhabited β] : Edges (α × β) :=
  { edges := (Edges.edges (α := α)).map ((·, default)) ++ (Edges.edges (α := β)).map ((default, ·))
    beside := joined 1 (joined (α := α) 0 [Prod.mk])
    passes := max (Edges.passes (α := α)) (Edges.passes (α := β))
    later := max (laterOf (default : α)) (laterOf (default : β)) }
structure Seeds where
  ints : List Int := []
  strings : List String := []
  floats : List Float := []
  single : Bool := false
  beside : Nat := 0
  shift : Nat := 0
  later : Bool := false
  sampled : Bool := false
def split {α : Type} [Edges α] [Inhabited α] (pass field : Nat) : α :=
  match Edges.recursive (α := α) with
  | [] => pick ((field / 2 ^ (pass / 2) + pass) % 2) 0
  | all => all[pass % all.length]?.getD default
def neighbour {α : Type} [Edges α] [Inhabited α] (s : Seeds) (field : Nat := 0) : α :=
  if s.later then split s.beside (s.shift + field) else pick s.beside (s.shift + field)
class Seeded (α : Type) where
  alone : Seeds → List α
  seeded : Seeds → List α := alone
instance (priority := low) {α : Type} : Seeded α := { alone := fun _ => [] }
instance : Seeded Int := { alone := Seeds.ints }
instance : Seeded Nat :=
  { alone := fun s => s.ints.filterMap fun i => if 0 ≤ i then some i.toNat else none }
instance : Seeded UInt64 := { alone := fun s => (Seeded.alone s).filterMap fun (n : Nat) =>
  if n < UInt64.size then some (.ofNat n) else none }
instance : Seeded USize := { alone := fun s => (Seeded.alone s).filterMap fun (n : Nat) =>
  if n < USize.size then some (.ofNat n) else none }
instance : Seeded String := { alone := Seeds.strings }
instance : Seeded Char :=
  { alone := fun s => s.strings.filterMap fun t => if t.length == 1 then t.toList.head? else none }
instance {α : Type} [Seeded α] : Seeded (List α) :=
  ⟨fun s => (Seeded.alone s).map ([·]), fun s => (Seeded.seeded s).map ([·])⟩
instance {α : Type} [Seeded α] : Seeded (Array α) :=
  ⟨fun s => (Seeded.alone (α := List α) s).map List.toArray,
    fun s => (Seeded.seeded (α := List α) s).map List.toArray⟩
instance : Seeded (List Char) := { alone := fun s => s.strings.map String.toList }
instance {α : Type} [Seeded α] : Seeded (Option α) :=
  ⟨fun s => (Seeded.alone s).map some, fun s => (Seeded.seeded s).map some⟩
def most : Nat := 2000
def spread {α : Type} (lists : List (List α)) : List α :=
  let arrays := lists.map List.toArray
  let longest := arrays.foldl (fun n a => max n a.size) 0
  (List.range longest).flatMap fun i => arrays.filterMap (·[i]?)
instance {α β : Type} [Seeded α] [Seeded β] [Edges α] [Edges β] [Inhabited α] [Inhabited β] :
    Seeded (α × β) :=
  ⟨fun s => (Seeded.alone (α := α) s).map ((·, neighbour s 1)) ++
      (Seeded.alone (α := β) { s with shift := s.shift + 1 }).map ((neighbour s, ·)), fun s =>
    let (as, bs) := (Seeded.seeded (α := α) s, Seeded.seeded (α := β) s)
    (spread [(edged β).flatMap fun b => as.map ((·, b)),
      (edged α).flatMap fun a => bs.map ((a, ·))]).take most⟩
class Draw (α : Type) where
  draw : Nat → Nat → List α
instance (priority := low) {α : Type} : Draw α := ⟨fun _ _ => []⟩
instance {α : Type} [Plausible.Arbitrary α] : Draw α := ⟨fun n size => (List.range n).filterMap fun i =>
  let drawn := StateT.run (Plausible.Arbitrary.arbitrary : Plausible.Gen α) (ULift.up (mkStdGen i))
  match ReaderT.run drawn ⟨i % size⟩ with
  | Except.ok (a, _) => some a
  | Except.error _ => none⟩
@[nospecialize] def inputs {α : Type} [Lean.ToJson α] [Edges α] [Seeded α] [Draw α] (listed : List α) (n : Nat)
    (size : Nat := 50) (seeds : Seeds := {}) : List α :=
  let passes := max 4 (min 32 (Edges.passes (α := α)))
  let later := min 32 (Edges.later (α := α))
  let runs := (List.range passes).map (fun beside => { seeds with beside }) ++
    (List.range later).map (fun beside => { seeds with beside, later := true }) ++
    if later == 0 then [] else
      ((List.range passes).drop 2).map fun beside => { seeds with beside, sampled := true }
  let add := fun (seen, kept) (a : α) =>
    let key := (Lean.toJson a).compress
    if seen.contains key then (seen, kept) else (seen.insert key, a :: kept)
  let start := (listed ++ Edges.edges).foldl (init := ((∅ : Std.HashSet String), ([] : List α))) add
  let passed := runs.foldl (init := start) fun made run =>
    if made.1.size - start.1.size > 30 * most then made
    else (Seeded.alone run : List α).foldl add made
  ((Seeded.seeded seeds ++ Draw.draw n size).foldl add passed).2.reverse
def answer (json : Lean.Json) : String :=
  json.compress.replace \"\\\"formal-float:9223372036854775808\\\"\" \"\\\"formal-float:0\\\"\"
def separated {α β : Type} [Lean.ToJson α] [Lean.ToJson β] (f : α → β)
    (mutants : List (Nat × (α → β))) (drawn : List α) (pool : Unit → List α) : Lean.Json :=
  let key (g : α → β) (x : α) := answer (Lean.toJson (g x))
  let answers := drawn.map (key f)
  let left := mutants.filter fun (_, m) => (drawn.zip answers).all fun (x, a) => key m x == a
  let pool := if left.isEmpty then [] else (pool ()).map fun x => (x, key f x)
  let (added, same) := left.foldl (init := ([], ([] : List Nat)))
    fun (added, same) (k, m) =>
      if added.any (fun (x, a) => key m x != a) then (added, same)
      else match pool.find? (fun (x, a) => key m x != a) with
        | some p => (added ++ [p], same)
        | none => (added, same ++ [k])
  Lean.Json.mkObj [(\"added\", Lean.toJson (added.map fun (x, _) => (x, f x))),
    (\"same\", Lean.toJson same)]
end FormalDraw";

const FLOAT_HELPERS: &str = "namespace FormalDraw
instance : Edges Float := { edges := [0, 1, -1, 0.5, 2] }
instance : Seeded Float := { alone := fun s => s.floats ++ s.ints.map fun i =>
  if s.single then (Float.ofInt i).toFloat32.toFloat else Float.ofInt i }
def between : Plausible.Gen Float := do
  let base ← Plausible.Gen.elements [2, 10, 100, 255, 1000] (by decide)
  let ⟨n, _⟩ ← Plausible.Gen.choose Nat 0 base (Nat.zero_le _)
  return (n.toFloat / base.toFloat).toFloat32.toFloat
def anywhere : Plausible.Gen Float := do
  let n ← (Plausible.Arbitrary.arbitrary : Plausible.Gen Int)
  let part ← between
  let scale ← Plausible.Gen.elements [1, 1, 1, 1e-20, 1e-9] (by decide)
  return ((Float.ofInt n + part) * scale).toFloat32.toFloat
instance (priority := low) : Plausible.Arbitrary Float := ⟨do
  if (← Plausible.Gen.getSize) % 2 == 0 then between else anywhere⟩
end FormalDraw";

const DERIVE_HELPERS: &str = "namespace FormalDraw
def applied {α β : Type} [Inhabited α] (fs : List (α → β)) (xs : List α) : List β :=
  let (fs, xs) := (fs.toArray, if xs.isEmpty then #[default] else xs.toArray)
  (List.range (max fs.size xs.size)).filterMap fun i =>
    (fs[i % fs.size]?).bind fun f => (xs[i % xs.size]?).map f
open Lean Meta in
partial def ownTypes (e : Expr) (seen : NameSet) (found : Array Name) : MetaM (NameSet × Array Name) := do
  let env ← getEnv
  let mut seen := seen
  let mut found := found
  for name in e.getUsedConstants do
    if seen.contains name || (env.getModuleIdxFor? name).isSome then continue
    seen := seen.insert name
    match env.find? name with
    | some (.inductInfo info) =>
      for constructor in info.ctors do
        (seen, found) ← ownTypes (← getConstInfo constructor).type seen found
      found := found.push name
    | some (.defnInfo info) => (seen, found) ← ownTypes info.value seen found
    | _ => pure ()
  return (seen, found)
open Lean Elab Command in
def tried (command : Syntax) : CommandElabM Bool := do
  let before ← get
  let failed ← try
    modify ({ · with messages := {} })
    let opts := Elab.async.set (maxRecDepth.set (← getOptions) 20000) false
    withScope (fun s => { s with opts }) (elabCommand command)
    pure (← get).messages.hasErrors
  catch _ => pure true
  if failed then set before else modify ({ · with messages := before.messages })
  return !failed
def share {α : Type} (groups : List Nat) (lists : List (List α)) : List α :=
  let least := most / max 1 lists.length
  (List.range lists.length).zip (groups.zip lists) |>.flatMap fun (i, group, list) =>
    let fields := groups.count group
    let part := (list.length + fields - 1) / fields
    (list.rotateLeft ((groups.take i).count group * part)).take (max part least)
def sampled {α : Type} (start step : Nat) (list : List α) : List α :=
  list.zipIdx.filterMap fun (x, i) => if (i + start) % step == 0 then some x else none
partial def domains : Lean.Expr → Nat → List Lean.Expr
  | .forallE _ field rest _, k => field :: domains (rest.instantiate1 (.const (.num .anonymous k) [])) (k + 1)
  | _, _ => []
def unwrapped : Lean.Expr → Lean.Expr
  | .app (.const ``List _) inner | .app (.const ``Option _) inner | .app (.const ``Array _) inner =>
    unwrapped inner
  | other => other
def fieldTypes (made : Lean.ConstructorVal) : List Lean.Expr :=
  (domains made.type 0).drop made.numParams
open Lean Meta Elab Command in
def constructors (info : InductiveVal) : CommandElabM (List ConstructorVal) := do
  let env ← getEnv
  return info.ctors.filterMap fun name => match env.find? name with
    | some (.ctorInfo made) => some made
    | _ => none
open Lean Elab Command in
def called (made : ConstructorVal) : CommandElabM Term := do
  if made.numParams == 0 then return ← `(@$(mkCIdent made.name))
  let holes ← (Array.range made.numParams).mapM fun _ => `(_)
  let fields := (List.range made.numParams).foldl (fun type _ => type.bindingBody!) made.type
  if !fields.isForall || fields.bindingInfo!.isExplicit then
    return ← `(@$(mkCIdent made.name) $holes*)
  let names := (Array.range made.numFields).map fun k => mkIdent (.mkSimple s!\"f{k}\")
  let given := holes ++ names.map fun name => (name : Term)
  `(fun $names* => @$(mkCIdent made.name) $given*)
def varied {α β : Type} (value : α) (source : List α) (row : (α → β) × List (List (α → β))) :
    β × List (List β) :=
  (row.1 value, row.2.map (·.map (· value)) ++ [source.map row.1])
open Lean Meta Elab Command in
def fieldwise (info : InductiveVal) (source : Term) (others : Array (Nat → CommandElabM Term)) :
    CommandElabM (Array Term × Array Term) := do
  let mut whole : Array Term := #[]
  let mut parts : Array Term := #[]
  for made in ← constructors info do
    let make ← called made
    let mut together ← `([$make])
    for _ in List.range made.numFields do together ← `(applied $together $source)
    whole := whole.push together
    if made.numFields == 1 then parts := parts.push (← `([($source).map $make]))
    if made.numFields < 2 then continue
    for other in others do
      let mut row ← `(($make, []))
      for k in List.range made.numFields do row ← `(varied $(← other k) $source $row)
      parts := parts.push (← `(($row).2))
  return (whole, parts)
def mentions (names : List Lean.Name) (made : Lean.ConstructorVal) : Bool :=
  (fieldTypes made).any fun field => field.getUsedConstants.any names.contains
open Lean Meta Elab Command in
def besideOf (info : InductiveVal) : CommandElabM (Term × Term) := do
  let all ← constructors info
  let plain := all.filter (!mentions info.all ·)
  let nested ← (if plain.isEmpty then [] else all.filter (mentions info.all ·)).toArray.mapM fun made => do
    let given ← (Array.range made.numFields).mapM fun _ => `(default)
    `($(← called made) $given*)
  let lists ← (if plain.isEmpty then all else plain).toArray.mapM fun made => do
    let mut together ← `([$(← called made)])
    for k in List.range made.numFields do together ← `(joined $(quote k) $together)
    pure together
  return (← `(spread [$lists,*]), ← `([$nested,*]))
open Lean Meta Elab Command in
def fieldPasses (info : InductiveVal) (named : Term) : CommandElabM (Term × Term) := do
  let mut passes : Array Term := #[]
  let mut later : Array Term := #[]
  for made in ← constructors info do
    if made.numFields == 0 then continue
    let names := (Array.range made.numFields).map fun k => mkIdent (.mkSimple s!\"a{k}\")
    let given ← names.mapM fun _ => `(default)
    let types ← liftTermElabM ((fieldTypes made).toArray.mapM (whnfR ·))
    let twice := types.any fun type => types.count type > 1 && unwrapped type != type
    let turns := if twice then 2 * (Nat.log2 (made.numFields - 1) + 1) else 0
    let others := (names.zip types).filterMap fun (name, type) =>
      if type.getUsedConstants.any info.all.contains then none else some name
    let make ← called made
    let each (counts : Array Term) : CommandElabM Term :=
      `((fun $names* => let _ : $named := $make $names*; [$counts,*]) $given*)
    passes := passes.push (← each (← names.mapM fun name => `(passesOf $name)))
    later := later.push (← each (#[quote turns] ++ (← others.mapM fun name => `(laterOf $name))))
  return (← `((List.flatten [$passes,*]).foldl max), ← `((List.flatten [$later,*]).foldl max 0))
open Lean Meta Elab Command in
def header (info : InductiveVal) (classes : List Name) :
    CommandElabM ((Name → Ident) × Term × Array (TSyntax ``Lean.Parser.Term.bracketedBinder)) := do
  let parameters := (Array.range info.numParams).map fun k => mkIdent (.mkSimple s!\"p{k}\")
  let named ← if parameters.isEmpty then `($(mkCIdent info.name))
    else `($(mkCIdent info.name) $parameters*)
  let mut binders := #[]
  let mut rest := info.type
  for p in parameters do
    let type := rest.bindingDomain!
    rest := rest.bindingBody!
    unless type.isSort || type.hasLooseBVars do
      let value ← liftTermElabM (PrettyPrinter.delab type)
      binders := binders.push (← `(bracketedBinder| {$p : $value}))
      continue
    binders := binders.push (← `(bracketedBinder| {$p : Type}))
    for wanted in classes do
      binders := binders.push (← `(bracketedBinder| [$(mkCIdent wanted) $p]))
  return (fun last => mkIdent (`_root_ ++ info.name ++ last), named, binders)
def drawnBy {α β : Type} [Plausible.Arbitrary α] (make : Plausible.Gen (α → β)) : Plausible.Gen β := do
  let f ← make
  return f (← Plausible.Arbitrary.arbitrary)
def once {α : Type} (drawn : Plausible.Gen α) : Plausible.Gen α :=
  Plausible.Gen.frequency drawn [(1, drawn)]
partial def nesting (known : Lean.NameMap Nat) : Lean.Expr → Nat
  | .app (.const ``List _) held | .app (.const ``Array _) held => 1 + nesting known held
  | .app f held => max (nesting known f) (nesting known held)
  | .const name _ => (known.find? name).getD 0
  | _ => 0
def nestings (env : Lean.Environment) (types : Array Lean.Name) : Lean.NameMap Nat :=
  types.foldl (init := {}) fun known name => match env.find? name with
    | some (.inductInfo info) =>
      let fields := info.ctors.flatMap fun made => match env.find? made with
        | some (.ctorInfo made) => fieldTypes made
        | _ => []
      known.insert name ((fields.map (nesting known)).foldl max 0)
    | _ => known
open Lean Meta Elab Command in
def derived (type wanted : Name) : CommandElabM Bool := do
  let some (.inductInfo info) := (← getEnv).find? type | return true
  if info.type.getForallBody.isProp || (wanted == ``Plausible.Arbitrary && info.numNested != 0) then
    return true
  let recursive := info.isRec && wanted == ``Plausible.Arbitrary
  let (own, named, binders) ← header info [wanted]
  let plain := info.numParams == 0 && info.numIndices == 0
  let has (wanted : Name) : CommandElabM Bool := do
    unless plain do return false
    return (← liftTermElabM do synthInstance? (← mkAppM wanted #[mkConst type])).isSome
  if recursive && info.all.length > 1 then
    if (← has wanted) && !(← has ``Plausible.ArbitraryFueled) then return true
    return ← tried (← `(instance $(own `formalArbitrary):ident $binders* :
      Plausible.Arbitrary $named := ⟨throw Plausible.Gen.genericFailure⟩))
  let before ← get
  let mut done ← has wanted
  if done && !recursive then return true
  let drawn ← match wanted == ``Plausible.Arbitrary && !recursive, ← constructors info with
    | true, [made] =>
      let mut drawn ← `(pure $(← called made))
      for _ in List.range made.numFields do drawn ← `(drawnBy $drawn)
      pure (if made.numFields == 0 then none else some drawn)
    | _, _ => pure none
  if let some drawn := drawn then
    done ← tried (← `(instance $(own `formalDrawn):ident $binders* :
      Plausible.Arbitrary $named := ⟨once $drawn⟩))
  unless done do
    let handler ← `(Lean.Parser.Command.derivingClass| $(mkCIdent wanted):ident)
    done ← tried (← `(deriving instance $handler for $(mkCIdent type)))
  if !done || wanted != ``Plausible.Arbitrary then return done
  let (_, within) ← liftTermElabM do ownTypes (mkConst type) {} #[]
  let deep := ((nestings (← getEnv) within).find? type).getD 0 ≥ 3
  let smaller ← `(fun size => min 16 (2 ^ ((Nat.log2 size + 1) / 2)))
  if deep && !recursive then
    return ← tried (← `(instance $(own `formalArbitrary):ident $binders* :
      Plausible.Arbitrary $named := ⟨Plausible.Gen.resize $smaller Plausible.Arbitrary.arbitrary⟩))
  if recursive then
    let size ← if deep then pure smaller else `(fun size => min 16 (size / 2 + 1))
    let bounded ← tried (← `(instance $(own `formalArbitrary):ident $binders* :
      Plausible.Arbitrary $named := ⟨do
        Plausible.Gen.resize $size do
          Plausible.ArbitraryFueled.arbitraryFueled (Nat.log2 (← Plausible.Gen.getSize))⟩))
    unless bounded do set before
  return done
open Lean Meta Elab Command in
def edgeType (info : InductiveVal) (round : Nat) : CommandElabM Bool := do
  if (← getEnv).contains (info.name ++ .mkSimple s!\"formalEdges{round}\") then return true
  let (own, named, binders) ← header info [``Edges, ``Seeded, ``Inhabited]
  let (whole, parts) ← fieldwise info (← `(Edges.edges)) #[fun _ => `(default)]
  let edgesOf := own (.mkSimple s!\"formalEdges{round}\")
  let (plain, nested) ← besideOf info
  let (passes, turns) ← fieldPasses info named
  let later ← if info.isRec then `(max $turns 1) else pure turns
  let values := own (.mkSimple s!\"formalValues{round}\")
  tried (← `(
    def $values:ident $binders* : Edges $named :=
      { edges := (spread ([$whole,*] ++ List.flatten [$parts,*])).take most, beside := $plain
        passes := $passes ($plain : List $named).length, recursive := $nested, later := $later }
    instance $edgesOf:ident $binders* : Edges $named := $values))
open Lean Meta Elab Command in
def seedType (info : InductiveVal) (round : Nat) : CommandElabM Bool := do
  if (← getEnv).contains (info.name ++ .mkSimple s!\"formalSeeded{round}\") then return true
  let (own, named, binders) ← header info [``Edges, ``Seeded, ``Inhabited]
  let (_, parts) ← fieldwise info (← `(Seeded.alone seeds)) #[fun k => `(neighbour seeds $(quote k))]
  let alone ← if round == 0 || !info.isRec then `((List.flatten [$parts,*]).flatten) else do
    let types := (← constructors info).flatMap fun made => (fieldTypes made).map unwrapped
    let groups : Array Term := (types.map fun type => quote (types.idxOf type)).toArray
    `(Seeded.alone (α := $named) seeds ++
      let nested := share [$groups,*] (List.flatten [$parts,*])
      let large := seeds.beside * nested.length > 2 * most
      if seeds.later || (seeds.beside > 1 && seeds.beside > Edges.passes (α := $named)) then []
      else if seeds.beside < 2 || !large then nested
      else if seeds.sampled then
        sampled seeds.beside (seeds.beside * nested.length / (2 * most) + 1) nested
      else [])
  let (whole, parts) ← fieldwise info (← `(Seeded.seeded seeds))
    #[fun _ => `(default), fun _ => `(pick 1 0), fun _ => `(pick 2 0)]
  let seededOf := own (.mkSimple s!\"formalSeeded{round}\")
  let aloneOf := own (.mkSimple s!\"formalAlone{round}\")
  let togetherOf := own (.mkSimple s!\"formalTogether{round}\")
  tried (← `(
    def $aloneOf:ident $binders* (seeds : Seeds) : List $named := $alone
    def $togetherOf:ident $binders* (seeds : Seeds) : List $named :=
      (spread ([$whole,*] ++ List.flatten [$parts,*])).take most
    instance $seededOf:ident $binders* : Seeded $named := ⟨$aloneOf, $togetherOf⟩))
open Lean Meta Elab Command in
elab \"#formal_derive \" id:ident : command => do
  let function ← liftTermElabM do getConstInfo (← realizeGlobalConstNoOverloadWithInfo id)
  let (_, types) ← liftTermElabM do ownTypes function.type {} #[]
  let mut missing := types.flatMap fun type =>
    #[``Lean.ToJson, ``Inhabited, ``Plausible.Arbitrary].map ((type, ·))
  for _ in types do
    missing ← missing.filterM fun (type, wanted) => return !(← derived type wanted)
  let without := missing.filterMap fun (type, wanted) =>
    if wanted == ``Lean.ToJson then some type.toString else none
  let shape ← liftTermElabM (whnf function.type)
  if let .forallE _ input output _ := shape then
    for side in [input, output] do
      if side.hasLooseBVars then continue
      if (← liftTermElabM do synthInstance? (← mkAppM ``Lean.ToJson #[side])).isNone then
        let shown ← liftTermElabM (ppExpr side)
        let named := if without.isEmpty then toString shown else \", \".intercalate without.toList
        throwError \"formal cannot compare {id.getId}: Lean derives no JSON for {named}, as for a type that holds a function or a proof, or for mutual types when one of them also holds itself. Compare a function on a simpler type, or remove the code line. Write another name for a type with `abbrev`.\"
  let env ← getEnv
  let infos := types.filterMap fun type => match env.find? type with
    | some (.inductInfo info) => if info.type.getForallBody.isProp then none else some info
    | _ => none
  let rounds := List.range (if infos.any (·.isRec) then 2 else 1)
  let mut unseeded : NameSet := {}
  for round in rounds do
    for info in infos do
      unless ← edgeType info round do unseeded := unseeded.insert info.name
  for round in rounds do
    for info in infos do
      unless ← seedType info round do unseeded := unseeded.insert info.name
  let .forallE _ input _ _ := shape | return
  let (_, given) ← liftTermElabM do ownTypes input {} #[]
  let named := given.filter unseeded.contains
  unless named.isEmpty do
    logInfo m!\"formal-unseeded {id.getId} {(Lean.toJson (named.map fun name => toString (privateToUserName name))).compress}\"
end FormalDraw";

pub(super) const NUMERAL_HELPERS: &str = "namespace FormalDraw
open Lean Meta in
unsafe def evaluatedUnsafe (e : Expr) : MetaM (Option (Array Int)) := do
  let type ← whnfR (← inferType e)
  if type.isConstOf ``Nat then return some #[Int.ofNat (← evalExpr Nat type e)]
  if type.isConstOf ``Int then return some #[← evalExpr Int type e]
  if type.isConstOf ``Char then return some #[]
  return none
open Lean Meta in
@[implemented_by evaluatedUnsafe] opaque evaluated (e : Expr) : MetaM (Option (Array Int))
open Lean Meta in
partial def numerals (e : Expr) (found : Array Int) : MetaM (Array Int) := do
  if !e.hasLooseBVars then
    if let some new ← try evaluated e catch _ => pure none then return found ++ new
  match e with
  | .app f a => numerals a (← numerals f found)
  | .lam _ t b _ | .forallE _ t b _ => numerals b (← numerals t found)
  | .letE _ t v b _ => numerals b (← numerals v (← numerals t found))
  | .mdata _ b | .proj _ _ b => numerals b found
  | _ => return found
open Lean Elab Term in
elab \"formal_numerals% \" id:ident : term => do
  let env ← getEnv
  let mut todo := [← realizeGlobalConstNoOverloadWithInfo id]
  let mut seen : NameSet := {}
  let mut found : Array Int := #[]
  while true do
    match todo with
    | [] => break
    | name :: rest =>
      todo := rest
      if seen.contains name || (env.getModuleIdxFor? name).isSome then continue
      seen := seen.insert name
      let some value := (env.find? name).bind (·.value?) | continue
      found ← numerals value found
      todo := todo ++ value.getUsedConstants.toList
  let numbers := found.toList.eraseDups
  if numbers.length > 16 then logInfo m!\"formal-left-out {id.getId} {numbers.length - 16}\"
  return toExpr (numbers.take 16)
def near (numbers : List Int) (wide : Bool) : List Int :=
  let all := numbers.flatMap fun n => [n - 1, n, n + 1, -n - 1, -n, -n + 1]
  if wide then all else all.filter fun n => -(2 ^ 63) ≤ n && n < 2 ^ 64
def sample {α : Type} [Lean.ToJson α] (most : Nat) (all : List α) : List Lean.Json :=
  let step := all.length / most + 1
  all.zipIdx.filterMap fun (x, i) => if i % step == 0 then some (Lean.toJson x) else none
end FormalDraw";

const OWN_TYPES: &[&str] = &["inductive", "structure"];

fn around(text: &str, code: &formal_code::Function) -> Vec<f64> {
    let single = code.single.then(|| text.parse::<f32>().ok()).flatten();
    let double = (code.double || !code.single)
        .then(|| text.parse::<f64>().ok())
        .flatten();
    let single = single
        .into_iter()
        .flat_map(|float| [float.next_down(), float, float.next_up()].map(f64::from));
    let double = double
        .into_iter()
        .flat_map(|float| [float.next_down(), float, float.next_up()]);
    single.chain(double).collect()
}

pub(super) fn type_helpers(source: &str) -> Vec<&'static str> {
    let float = names(source, &["Float"]).then_some(FLOAT_HELPERS);
    let own = names(source, OWN_TYPES).then_some(DERIVE_HELPERS);
    float.into_iter().chain(own).collect()
}

impl LeanSpec {
    pub(super) fn drawn_line(&self, function: &str) -> String {
        if !self.replay_lines(function).is_empty() {
            return format!("def _root_.{function}.formal_drawn := _root_.{function}.inputs");
        }
        let derive = if names(&self.key_source(), OWN_TYPES) {
            format!("open FormalCompare in #formal_derive {function}\n")
        } else {
            String::new()
        };
        format!(
            "{derive}open FormalCompare in def _root_.{function}.formal_drawn := \
             FormalDraw.inputs _root_.{function}.inputs {DRAWS}{}{}",
            self.seeds(function),
            self.valid_filter(function)
        )
    }

    pub(super) fn seeds(&self, function: &str) -> String {
        let code = self.code_of(function);
        let on_floats = names(&self.key_source(), &["Float"]);
        let mut ints: Vec<i128> = Vec::new();
        let mut strings: Vec<String> = Vec::new();
        let mut floats: Vec<String> = Vec::new();
        if let Some(code) = code {
            for number in code.numbers.iter().take(SEEDS) {
                let near = [number.checked_sub(1), Some(*number), number.checked_add(1)];
                let below = near.map(|near| near.and_then(i128::checked_neg));
                for near in near.into_iter().chain(below).flatten() {
                    if !ints.contains(&near) {
                        ints.push(near);
                    }
                }
            }
            strings.extend(
                code.strings
                    .iter()
                    .take(SEEDS)
                    .map(|string| format!("\"{}\"", string.replace('"', "\\\""))),
            );
            if on_floats {
                floats.extend(
                    code.floats
                        .iter()
                        .take(SEEDS)
                        .flat_map(|float| around(float, code))
                        .flat_map(|float| [float, -float])
                        .filter(|float| float.is_finite())
                        .map(of_bits),
                );
            }
        }
        let valid = self.draws_bounds(function);
        if valid && on_floats {
            let large = [2f64.powi(30), 2f64.powi(57)];
            floats.extend(
                large
                    .into_iter()
                    .flat_map(|float| [float, -float])
                    .map(of_bits),
            );
        }
        if ints.is_empty() && strings.is_empty() && floats.is_empty() && !valid {
            return String::new();
        }
        let ints: Vec<String> = ints.iter().map(ToString::to_string).collect();
        let numerals = if valid {
            let wide = code.is_some_and(|code| code.wide);
            format!(" ++ FormalDraw.near (formal_numerals% _root_.{function}.valid) {wide}")
        } else {
            String::new()
        };
        let floats = if floats.is_empty() {
            String::new()
        } else {
            format!(", floats := [{}]", floats.join(", "))
        };
        let single = if on_floats && code.is_some_and(|code| code.single && !code.double) {
            ", single := true"
        } else {
            ""
        };
        format!(
            " (seeds := {{ ints := [{}]{numerals}, strings := [{}]{floats}{single} }})",
            ints.join(", "),
            strings.join(", ")
        )
    }

    /// The compared functions whose `<name>.valid` gives the drawn inputs its numerals.
    #[must_use]
    pub fn bounded(&self) -> Vec<String> {
        self.compared
            .iter()
            .map(|compared| compared.function.clone())
            .filter(|function| self.draws_bounds(function))
            .collect()
    }

    /// The same spec, which draws no input at the numerals of the `<name>.valid` of `functions`.
    #[must_use]
    pub fn without_bounds(&self, functions: &[String]) -> Self {
        let mut spec = self.clone();
        spec.unbounded.extend(functions.iter().cloned());
        spec
    }

    pub(super) fn draws_bounds(&self, function: &str) -> bool {
        self.has_valid(function) && !self.unbounded.contains(function)
    }

    pub(super) fn valid_filter(&self, function: &str) -> String {
        if self.has_valid(function) {
            format!(" |>.filter fun input => decide (_root_.{function}.valid input)")
        } else {
            String::new()
        }
    }
}

#[cfg(test)]
mod tests {
    use tempfile::TempDir;

    use super::{
        super::testing::{
            COMPARED,
            SMALL,
            in_directory,
            with,
        },
        *,
    };
    use crate::lean_text::without_comments;

    #[test]
    fn the_constants_of_the_code_and_their_neighbours_seed_the_drawn_inputs() {
        let dir = TempDir::new().expect("a temporary directory");
        let spec = in_directory(
            &dir,
            SMALL,
            &[(
                "src/small.py",
                "def small(n):\n    return n < 60 and n != -2 and \"a\\\"b\" != 'x\"y'\n",
            )],
        );
        assert!(
            spec.evaluation(&["Small.small"]).contains(
                "FormalDraw.inputs _root_.Small.small.inputs 100 (seeds := { ints := [59, 60, 61, -59, -60, -61, 1, 2, 3, -1, -2, -3], strings := [\"x\\\"y\"] })\n"
            ),
            "{}",
            spec.evaluation(&["Small.small"])
        );
        assert_ne!(
            spec.answers_key("Small.small"),
            in_directory(&TempDir::new().expect("a temporary directory"), SMALL, &[])
                .answers_key("Small.small")
        );
    }

    #[test]
    fn code_without_constants_leaves_the_drawn_inputs_as_they_were() {
        let dir = TempDir::new().expect("a temporary directory");
        let read = in_directory(
            &dir,
            SMALL,
            &[("src/small.py", "def small(n):\n    return n\n")],
        );
        let unread = in_directory(&TempDir::new().expect("a temporary directory"), SMALL, &[]);
        assert_eq!(
            read.evaluation(&["Small.small"]),
            unread.evaluation(&["Small.small"])
        );
    }

    #[test]
    fn a_valid_predicate_keeps_the_inputs_it_holds_for() {
        let spec = with(&format!(
            "{COMPARED}\ndef twice.valid (n : Nat) : Bool := n < 10"
        ))
        .expect("it parses");
        let evaluation = spec.evaluation(&["Demo.twice"]);
        assert!(evaluation.contains(
            "FormalDraw.inputs _root_.Demo.twice.inputs 100 (seeds := { ints := [] ++ FormalDraw.near (formal_numerals% _root_.Demo.twice.valid) false, strings := [] }) |>.filter fun input => decide (_root_.Demo.twice.valid input)\n"
        ));
        assert!(evaluation.contains(
            "let (kept, refused) := drawn.partition fun input => decide (_root_.Demo.twice.valid input)\n"
        ));
        assert!(evaluation.contains("(kept.map fun input => (input, _root_.Demo.twice input))"));
        assert_ne!(
            spec.answers_key("Demo.twice"),
            with(COMPARED).expect("it parses").answers_key("Demo.twice")
        );
    }

    #[test]
    fn a_spec_gets_only_the_helpers_its_types_need() {
        for (spec, helpers) in [
            ("def f (x : Float) : Bool := x < 1", vec![FLOAT_HELPERS]),
            ("def f (x : Nat) : Nat := x -- not a Float", vec![]),
            ("def f (x : Nat) : Nat := Floats.g x", vec![]),
            (
                "structure P where\n  x : Float",
                vec![FLOAT_HELPERS, DERIVE_HELPERS],
            ),
            ("inductive S where\n  | dot", vec![DERIVE_HELPERS]),
        ] {
            assert_eq!(type_helpers(&without_comments(spec)), helpers, "{spec}");
        }
    }

    #[test]
    fn the_numerals_of_a_valid_predicate_and_their_neighbours_seed_the_drawn_inputs() {
        let spec = with(&format!(
            "{COMPARED}\ndef twice.valid (n : Nat) : Bool := n < 10"
        ))
        .expect("it parses");
        let evaluation = spec.evaluation(&["Demo.twice"]);
        assert!(
            evaluation.contains("elab \"formal_numerals% \""),
            "{evaluation}"
        );
        let plain = with(COMPARED).expect("it parses");
        assert!(
            !plain
                .evaluation(&["Demo.twice"])
                .contains("formal_numerals")
        );
        assert_eq!(
            plain.answers_key("Demo.twice"),
            "629e3ef5eda88243bf5cfb327b040ee7dea37cc475eddf537fe7f1a97b127a39"
        );
    }
}
