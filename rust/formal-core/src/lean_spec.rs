//! A spec written in Lean, and the file formal checks a proof of it in.

use std::{
    cmp::Reverse,
    collections::{
        BTreeMap,
        BTreeSet,
        HashMap,
    },
    fs,
    path::{
        Component,
        Path,
        PathBuf,
    },
    sync::OnceLock,
};

use regex::Regex;

use crate::{
    lean_text::{
        Import,
        blank_comments,
        ends_open,
        imports,
        key_text,
        names_code,
        screened,
        without_comments,
        without_strings,
    },
    proof_cache::{
        lean_spec_answers_key,
        lean_spec_attempt_key,
        lean_spec_key,
        lean_spec_match_key,
        lean_spec_search_key,
        sha256_hex,
    },
    property::PropertySpec,
    pystr,
    specs::{
        SpecError,
        expanduser,
        require_absolute,
    },
};

/// The command, defined before every proof, that requires `<id>.holds` to state `<id>`.
pub const HOLDS_COMMAND: &str = "#formal_holds";

/// What starts each line the evaluation prints, before the function and its answers.
pub const COMPARE_MARK: &str = "formal-compare";

const EVALUATION_IMPORT: &str = "Lean.Data.Json";

const TRACE_IMPORT: &str = "FormalTrace";
const AID_IMPORT: &str = "FormalSearch";
const COUNTED: &str = "#formal_counted";

const SEARCHABLE: &str = "open scoped FormalRefute in #formal_searchable";

const DRAW_IMPORT: &str = "Plausible";

const DRAWS: u32 = 100;

/// How many numbers of the code, and of a `<name>.valid`, seed the drawn inputs.
pub const SEEDS: usize = 16;

const POOL: u32 = 1_000;

const DRAW_HELPERS: &str = "namespace FormalDraw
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

const COMPARE_HELPERS: [&str; 2] = [ENCODING, DRAW_HELPERS];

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

const NUMERAL_HELPERS: &str = "namespace FormalDraw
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

const MUTATION_IMPORT: &str = "FormalMutate";

const MUTANT_MARK: &str = "formal-mutant ";

const SEPARATE_MARK: &str = "formal-separate";

const LINT_MARK: &str = "formal-lint ";

const LEFT_OUT_MARK: &str = "formal-left-out";

const UNSEEDED_MARK: &str = "formal-unseeded";

const REFUSED_MARK: &str = "formal-refused";

const REFUSED: usize = 1000;

const APART_MARK: &str = "formal-apart";

const SECOND_NAMESPACE: &str = "FormalSecond";

const APART_HELPERS: &str = "namespace FormalDraw
def apart {α β : Type} [Lean.ToJson α] [Lean.ToJson β] (f g : α → β) (drawn : List α)
    (pool : Unit → List α) : Lean.Json :=
  let differ (x : α) := answer (Lean.toJson (f x)) != answer (Lean.toJson (g x))
  let seen := drawn.map fun x => (Lean.toJson x).compress
  let pool := (pool ()).filter fun x => !seen.contains (Lean.toJson x).compress
  let found := (drawn ++ pool).filter differ
  Lean.Json.mkObj [(\"apart\", Lean.toJson ((found.take 10).map fun x => [Lean.toJson x, Lean.toJson (f x), Lean.toJson (g x)])),
    (\"tried\", Lean.toJson (drawn.length + pool.length))]
end FormalDraw";

const ENCODING: &str = "namespace FormalCompare
scoped instance (priority := high) : Lean.ToJson Char := ⟨fun c => Lean.Json.str (String.singleton c)⟩
scoped instance (priority := high) : Lean.ToJson (List Char) := ⟨fun s => Lean.Json.str (String.ofList s)⟩
scoped instance (priority := high) : Lean.ToJson Float := ⟨fun x => match Lean.JsonNumber.fromFloat? x with
  | .inl said => Lean.Json.str said
  | .inr _ => Lean.Json.str s!\"formal-float:{x.toBits}\"⟩
end FormalCompare";

const FLOAT_MARK: &str = "formal-float:";

fn reaches_a_bound(integers: &[&str], numbers: &[String]) -> bool {
    let bounds: Vec<String> = integers
        .iter()
        .filter_map(|integer| Some((integer.get(..1)?, integer.get(1..)?.parse().ok()?)))
        .flat_map(|(sign, bits): (&str, u32)| {
            if sign == "u" {
                vec![(u128::MAX >> (128 - bits)).to_string()]
            } else {
                vec![
                    (i128::MIN >> (128 - bits)).to_string(),
                    (i128::MAX >> (128 - bits)).to_string(),
                ]
            }
        })
        .collect();
    numbers.iter().any(|number| bounds.contains(number))
}

fn integers_in(value: &serde_json::Value) -> Vec<String> {
    match value {
        serde_json::Value::Number(number) if !number.is_f64() => vec![number.to_string()],
        serde_json::Value::Array(items) => items.iter().flat_map(integers_in).collect(),
        serde_json::Value::Object(fields) => fields.values().flat_map(integers_in).collect(),
        _ => Vec::new(),
    }
}

fn of_bits(float: f64) -> String {
    format!("Float.ofBits {}", float.to_bits())
}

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

fn names(source: &str, wanted: &[&str]) -> bool {
    source
        .split(|c: char| !c.is_alphanumeric() && c != '_')
        .any(|word| wanted.contains(&word))
}

fn type_helpers(source: &str) -> Vec<&'static str> {
    let float = names(source, &["Float"]).then_some(FLOAT_HELPERS);
    let own = names(source, OWN_TYPES).then_some(DERIVE_HELPERS);
    float.into_iter().chain(own).collect()
}

fn from_lean<T: serde::de::DeserializeOwned>(printed: &str) -> serde_json::Result<T> {
    let mut value = serde_json::from_str(printed.trim_end())?;
    read_floats(&mut value);
    serde_json::from_value(value)
}

fn read_floats(value: &mut serde_json::Value) {
    match value {
        serde_json::Value::String(text) => {
            let bits = text
                .strip_prefix(FLOAT_MARK)
                .and_then(|bits| bits.parse().ok());
            if let Some(bits) = bits {
                *value = f64::from_bits(bits).into();
            }
        }
        serde_json::Value::Array(values) => values.iter_mut().for_each(read_floats),
        serde_json::Value::Object(fields) => fields.values_mut().for_each(read_floats),
        _ => {}
    }
}

/// How many steps the trace check takes on one trace to explain the steps that name no action.
pub const TRACE_BUDGET: u32 = 100_000;

/// What starts each line the trace check prints, before the states of one trace.
pub const TRACE_MARK: &str = "formal-trace";

/// The module that prints the states of a trace: each structure with its fields named as such,
/// and each function at the recorded arguments.
pub const TRACE_SOURCE: &str = include_str!("../lean/FormalTrace.lean");

/// The module that lets a search test what a spec defines: random values of its types, and a
/// decision for each of its conditions.
pub const AID_SOURCE: &str = include_str!("../lean/FormalSearch.lean");

const SEARCH_IMPORT: &str = "Plausible";

const ALWAYS: &str = "always";

const EXPLORATION_IMPORT: &str = "FormalWalk";

/// The module that walks a machine: the bounded walk, the random runs past it, the search for a
/// loop and the search for a state. formal compiles it once, and each file that walks a machine
/// imports it.
pub const WALK_SOURCE: &str = include_str!("../lean/FormalWalk.lean");

/// The module that changes one operation or numeral of a compared function at a time, and
/// searches for an input that tells each change apart when the drawn inputs do not.
pub const MUTATE_SOURCE: &str = include_str!("../lean/FormalMutate.lean");

const EXPLORATION_MARK: &str = "formal-bounded";

/// How many states a walk in the interpreter visits.
pub const STATE_BUDGET: u32 = 100_000;

/// How many states a native walk visits when the spec defines no `states`.
pub const NATIVE_BUDGET: u32 = 2_000_000;

/// How many actions the random runs of a native walk take together, past its depth, when it
/// did not reach every state.
const RANDOM_STEPS: u32 = 1_000_000;

/// How many times the walk's depth each random run goes.
const RUN_LENGTH: u32 = 100;

const INDUCTION_MARK: &str = "formal-inductive";

const INDUCTION_TRIES: u32 = 1_000;

const SEED: u32 = 0;

const TYPED_GOALS: [&str; 2] = [
    "set_option pp.numericTypes true",
    "set_option pp.coercions.types true",
];

const INDUCTION_HELPERS: &str = "namespace FormalInductive

def search {σ α : Type} (draw : Plausible.Gen σ) (step : σ → α → σ) (actions : List α)
    (holds : σ → Bool) (tries seed : Nat) : IO (Option (σ × α × σ) × Nat) := do
  IO.setRandSeed seed
  let mut held := 0
  for i in [0:tries] do
    let s ← Plausible.Gen.run draw (i % 100)
    if holds s then
      held := held + 1
      for a in actions do
        let t := step s a
        if !holds t then return (some (s, a, t), held)
  return (none, held)

def report {σ α : Type} [Repr σ] [Repr α] (mark key : String) : Option (σ × α × σ) × Nat → String
  | (some (s, a, t), _) => s!\"{mark} {key} broken\\x1f{reprStr s}\\x1f{reprStr a}\\x1f{reprStr t}\"
  | (none, held) => s!\"{mark} {key} kept {held}\"

end FormalInductive";

const DEFAULT_DEPTH: &str = "10";

const RANKED_ROWS: &str = r#"instance (priority := high) {n : Nat} {β : Type} [Repr β] : Repr (Fin n → β) :=
  ⟨fun f _ => f!"(Temporal.row {repr ((List.finRange n).map f)} rfl)"⟩"#;

const TABLE: &str = include_str!("../lean/Table.lean");
const RANKED: &str = include_str!("../lean/Ranked.lean");
const CLOSED: &str = include_str!("../lean/Closed.lean");

const DECIDED_ROWS: &str = "instance {n : Nat} {β : Type} [DecidableEq β] : DecidableEq (Fin n → β) := Temporal.decideRows";

const LISTED_HELPERS: &str = r"namespace FormalListed

class Listed (κ : Type) where
  values : List κ
  complete : ∀ k, k ∈ values

instance {κ β : Type} [Listed κ] [DecidableEq β] : DecidableEq (κ → β) := fun f g =>
  decidable_of_iff (∀ k ∈ Listed.values, f k = g k)
    ⟨fun h => funext fun k => h k (Listed.complete k), fun h _ _ => h ▸ rfl⟩

instance {κ : Type} [Listed κ] {p : κ → Prop} [DecidablePred p] : Decidable (∀ k, p k) :=
  decidable_of_iff (∀ k ∈ Listed.values, p k) ⟨fun h k => h k (Listed.complete k), fun h k _ => h k⟩

instance {κ : Type} [Listed κ] {p : κ → Prop} [DecidablePred p] : Decidable (∃ k, p k) :=
  decidable_of_iff (∃ k ∈ Listed.values, p k)
    ⟨fun ⟨k, _, h⟩ => ⟨k, h⟩, fun ⟨k, h⟩ => ⟨k, Listed.complete k, h⟩⟩

end FormalListed";

const LISTED_WALK: &str = r#"namespace FormalListed

instance {κ β : Type} [Listed κ] [Hashable β] : Hashable (κ → β) :=
  ⟨fun f => hash (Listed.values.map f)⟩

instance {κ β : Type} [Listed κ] [Repr κ] [Repr β] : Repr (κ → β) :=
  ⟨fun f _ => "(fun " ++ " ".intercalate
    (Listed.values.map fun k => s!"| {reprStr k} => {(repr (f k)).pretty 1000000000}") ++ ")"⟩

instance {κ : Type} [Listed κ] : FormalAll.All κ :=
  ⟨(Listed.values : List κ).length, fun _ => Listed.values⟩

instance {κ β : Type} [Listed κ] [DecidableEq κ] [FormalAll.All β] : FormalAll.All (κ → β) :=
  ⟨FormalAll.All.size β ^ (Listed.values : List κ).length, fun _ =>
    (FormalAll.tables (FormalAll.All.all ()) (Listed.values : List κ).length).map fun v k =>
      v[Listed.values.idxOf k]'(List.idxOf_lt_length_of_mem (Listed.complete k))⟩

end FormalListed"#;

const RANK_MARK: &str = "formal-ranked";

/// The most states a ranked proof covers. The kernel checks each state against each action.
pub const RANKED_STATES: u32 = 10_000;

const IDLE: &str = "step";

const FINITE_MODULE: &str = "FormalFinite";

const LEARN_MODULE: &str = "FormalLearn";

const OPEN_FINITE: &str = "open scoped FormalFinite";

const WIDER: &str =
    "attribute [local instance] FormalFinite.lists FormalLearn.small FormalLearn.keyed";

const RUNTIME_SIZE: &str = "initialize FormalFinite.input : String ← do
  match ← IO.getEnv \"FORMAL_INPUT\" with
  | some path => IO.FS.readFile path
  | none => return \"\"
def FormalFinite.lines : List String := FormalFinite.input.splitOn \"\\n\"
def FormalFinite.words : List String := (FormalFinite.lines.headD \"\").splitOn \" \"
def FormalFinite.size : Nat := ((FormalFinite.words.getD 1 \"\").toNat?).getD 2";

const LEARN_MARK: &str = "formal-learned";

const LEARNED: &str = "formal_learned";

const RANGE_MARK: &str = "formal-range";

const RANGES_COMMAND: &str = "open Lean Elab Command in
#eval show CommandElabM Unit from do
  let map ← getFileMap
  let declared := (← getEnv).constants.map₂.toList
  for (name, info) in declared do
    let used := declared.any fun (other, info) => other != name &&
      (name.isPrefixOf other || info.type.getUsedConstants.contains name ||
        (info.value?.map (·.getUsedConstants.contains name)).getD false)
    if info.type.isProp && !used then
      if let some ranges ← findDeclarationRanges? name then
        let text := String.Pos.Raw.extract map.source (map.ofPosition ranges.range.pos)
          (map.ofPosition ranges.range.endPos)
        let json := Json.mkObj [(\"name\", toJson name.toString), (\"text\", toJson text)]
        IO.println s!\"formal-range {json.compress}\"";

const DECLARED_MARK: &str = "formal-declared";

const DECLARED_COMMAND: &str = "#formal_declared \"formal-declared\"\n";

const DRAFT_MODULE: &str = "FormalDraft";

#[derive(serde::Deserialize)]
struct Range {
    name: String,
    text: String,
}

const FINITE_MARK: &str = "formal-finite";

const FINITE_BUDGET: u32 = 30_000;

const FINITE_DEPTH: u32 = 12;

const LEARN_VARS: u32 = 2;

const LEARN_STATES: u32 = 3_000;

const CHECK_STATES: u32 = 500;

const CHOOSE_STATES: u32 = 1_500;

const NEAR_STATES: u32 = 20_000;

const DRAWN_STATES: u32 = 30_000;

const BLOCK_STATES: u32 = 1_500;

const LEARN_LITERALS: u32 = 5;

const LEARN_ROUNDS: u32 = 14;

const LAYERS: u32 = 10;

const LEVEL_STATES: u32 = 1_500;

const LAYER_DRAWN: u32 = 120_000;

const LAYER_STATES: u32 = 4_000;

const LAYER_LITERALS: u32 = 4;

const STEP: &str = "formal_step";

const START: &str = "formal_start";

const FOLLOWS: &str = "formal_follows";

const GROUND: &str = "FormalGround";

const INDUCTION_HEARTBEATS: u32 = 2_000_000;

const MEMORY: &str = "set_option formal.memory \"\"";

const START_FIRST: &str = "(simp; done) | (decide; done) | ";

const CHEAP: &str = "assumption | (grind; done) | (omega; done)";

const HEAVY: &str = "(intros; formal_ground; grind; done) | (intros; formal_negate; formal_ground; grind; done) | (formal_majority; intros; grind [FormalGround.majorities_meet, FormalGround.majorities_meet_in]; done) | (formal_exists; (repeat' formal_guard) <;> intros <;> formal_witness <;> (grind; done))";

const BOUNDS: &str = include_str!("../lean/Bounds.lean");

const SEARCH_HELPERS: &str = "namespace FormalRefute
open Plausible

scoped instance (priority := high) {n : String} {p : Prop} [h : Decidable p] :
    Decidable (NamedBinder n p) := h

scoped instance (priority := high) {α : Type u} {l : List α} {p : α → Prop} [DecidablePred p]
    {n : String} : Decidable (∀ x, NamedBinder n (x ∈ l → p x)) :=
  inferInstanceAs (Decidable (∀ x, x ∈ l → p x))

def boundedRun {α : Type u} [Repr α] {β : α → Prop} [∀ x, Testable (β x)] (var : String)
    (cfg : Configuration) (min : Bool) : (l : List α) → Gen (TestResult (∀ x, x ∈ l → β x))
  | [] => pure (.success (PSum.inr (fun _ h => nomatch h)))
  | x :: xs => do
    match ← Testable.runProp (β x) cfg min with
    | .failure h msgs n =>
      pure (.failure (fun all => h (all x List.mem_cons_self)) (s!\"{var} := {repr x}\" :: msgs) n)
    | _ =>
      match ← boundedRun var cfg min xs with
      | .failure h msgs n =>
        pure (.failure (fun all => h (fun y hy => all y (List.mem_cons_of_mem _ hy))) msgs n)
      | _ => pure (.success (PSum.inl ()))

scoped instance (priority := high) {α : Type u} [Repr α] {l : List α} {β : α → Prop}
    [∀ x, Testable (β x)] {n n' : String} :
    Testable (NamedBinder n (∀ x, NamedBinder n' (x ∈ l → β x))) where
  run cfg min := boundedRun n cfg min l

theorem suffix_iff {α : Type u} {s a : List α} {p : List α → Prop} :
    (∃ z, s = a ++ z ∧ p z) ↔ a ++ s.drop a.length = s ∧ p (s.drop a.length) := by
  constructor
  · rintro ⟨z, rfl, h⟩
    simpa using h
  · rintro ⟨h, hp⟩
    exact ⟨_, h.symm, hp⟩

scoped instance (priority := high) {α : Type u} [DecidableEq α] {s a : List α}
    {p : List α → Prop} [DecidablePred p] : Decidable (∃ z, s = a ++ z ∧ p z) :=
  decidable_of_iff _ suffix_iff.symm

theorem around_iff {α : Type u} {s a : List α} {p : List α → List α → Prop} :
    (∃ x z, s = x ++ a ++ z ∧ p x z) ↔
      ∃ n ∈ List.range (s.length + 1), s.take n ++ a ++ s.drop (n + a.length) = s ∧
        p (s.take n) (s.drop (n + a.length)) := by
  constructor
  · rintro ⟨x, z, rfl, h⟩
    refine ⟨x.length, by simp; omega, ?_⟩
    have cut : (x ++ a ++ z).drop (x.length + a.length) = z := by
      rw [← List.length_append, List.drop_left]
    rw [cut]
    simpa [List.append_assoc] using h
  · rintro ⟨n, _, h, hp⟩
    exact ⟨_, _, h.symm, hp⟩

scoped instance (priority := high) {α : Type u} [DecidableEq α] {s a : List α}
    {p : List α → List α → Prop} [∀ x z, Decidable (p x z)] :
    Decidable (∃ x z, s = x ++ a ++ z ∧ p x z) :=
  decidable_of_iff _ around_iff.symm

theorem start_iff {α : Type u} {b : List α} {a : α} : (∀ t, b ≠ a :: t) ↔ b.head? ≠ some a := by
  cases b with
  | nil => simp
  | cons x xs =>
    constructor
    · intro h e
      exact h xs (by simp_all)
    · intro h t e
      simp_all

scoped instance (priority := high) {α : Type u} [DecidableEq α] {b : List α} {a : α} :
    Decidable (∀ t, b ≠ a :: t) := decidable_of_iff _ start_iff.symm

section
open FormalBounds
variable {α : Type} {p : α → Prop} {a : α} {n : String}

scoped instance [LE α] [Below p a] : Below (fun i => NamedBinder n (p i)) a :=
  ⟨fun i h => Below.holds (p := p) i h⟩
scoped instance [LT α] [Above p a] : Above (fun i => NamedBinder n (p i)) a :=
  ⟨fun i h => Above.holds (p := p) i h⟩
end

class Keys (α : Type) where
  keys : List α
  other : Option α

scoped instance : Keys Nat := ⟨List.range 4, some 4⟩
scoped instance : Keys Bool := ⟨[false, true], none⟩
scoped instance {n : Nat} : Keys (Fin n) := ⟨(List.finRange n).take 4, (List.finRange n)[4]?⟩

scoped instance : Keys Int := ⟨[-1, 0, 1, 2], some 3⟩

scoped instance : Keys String := ⟨[\"\", \"a\", \"b\"], some \"c\"⟩

scoped instance (priority := low) {α β : Type} [Keys α] [DecidableEq α] [Arbitrary β] :
    Arbitrary (α → β) where
  arbitrary := do
    let rest ← (Arbitrary.arbitrary : Gen β)
    let rows ← (Keys.keys (α := α)).mapM fun key => return (key, ← (Arbitrary.arbitrary : Gen β))
    return fun a => ((rows.find? (·.1 = a)).map (·.2)).getD rest

scoped instance (priority := low) {α β : Type} [Keys α] [Repr α] [Repr β] : Repr (α → β) where
  reprPrec f _ :=
    let other := (Keys.other (α := α)).map fun a => (repr a, repr (f a))
    let shared := other.map (toString ·.2)
    let rows := (Keys.keys (α := α)).filterMap fun a =>
      let said := repr (f a)
      if shared == some (toString said) then none else some f!\"| {repr a} => {said} \"
    let rest := (other.map fun (a, said) => f!\"| {a} => {said} | …\").getD .nil
    f!\"(fun {Std.Format.join rows}{rest})\"

def withSamples {α : Type} [Arbitrary α] (samples : List α) : Gen α :=
  Gen.frequency Arbitrary.arbitrary
    [(1, Arbitrary.arbitrary), (1, Gen.oneOfWithDefault Arbitrary.arbitrary (samples.map pure))]

end FormalRefute";

const UNREFUTED_MARK: &str = "Unable to find a counter-example";

const COUNTEREXAMPLE_MARK: &str = "Found a counter-example!";

const GAVE_UP_MARK: &str =
    "Gave up after failing to generate values that fulfill the preconditions";

/// A Lean file that defines the code's model and states its properties.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LeanSpec {
    /// The spec's file, then each spec file it imports, in the order formal reads them. formal's
    /// own library is not among them.
    pub files: Vec<PathBuf>,
    /// What Lean reads, which is also what the cache keys digest: the specs it
    /// imports, then the spec, under one header of their imports. The spec as it
    /// was read when it imports no spec.
    pub source: String,
    /// The namespace that holds the definitions and the properties.
    pub namespace: String,
    /// The id of each `def <name> : Prop`, as `<namespace>.<name>`, in the spec's order.
    pub properties: Vec<String>,
    /// The functions whose doc comment names the code they describe, in the spec's order.
    pub compared: Vec<Compared>,
    /// The types the spec lists samples of, as `def <Type>.samples`, in name order.
    pub sampled: Vec<String>,
    /// The state machine the spec describes with `init` and `step`, when it has one.
    pub machine: Option<Machine>,
    /// Each `def` and `abbrev` in the spec's namespace and in the specs it imports, with the ones
    /// formal adds to a machine, under the name Lean gives it, in name order.
    pub definitions: Vec<String>,
    closing: Vec<String>,
    parts: Vec<(PathBuf, String)>,
    tail: String,
    ranges: BTreeMap<Vec<String>, Vec<Cut>>,
    unbounded: BTreeSet<String>,
    bare: bool,
}

/// A declaration the key of another property can leave out: where it starts and ends in the
/// source, and what stays in its place.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Cut {
    id: String,
    word: String,
    start: usize,
    end: usize,
    head: String,
}

/// A state machine: an `init : <State>`, a `step`, and at least one invariant, liveness
/// property or reachability property.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Machine {
    /// Each `def <name> : <State> → Prop` or `def <name> (<s> : <State>) : Prop`, in the
    /// spec's order.
    pub invariants: Vec<String>,
    /// Each invariant whose text names `step`: a condition on the next step, such as the one of a
    /// refinement. formal proves it from the other invariants, before and after that step.
    pub conditions: Vec<String>,
    /// The conditions that formal proves from the other invariants, and not by induction alone.
    pub following: Vec<String>,
    /// The other definitions of the spec that reach `step`.
    pub through: Vec<String>,
    /// Each property whose text holds a quantifier and a comparison, so that it may range over the
    /// numbers between two bounds.
    pub ranged: Vec<String>,
    /// Each `inductive` and `structure` the spec defines, in the spec's order.
    pub types: Vec<String>,
    /// Each `structure` of `types` whose header holds no parameter and no type, so that its name
    /// alone is a type with fields.
    pub structures: Vec<String>,
    /// Each class the spec derives for one of `types`, as the type and the class's last name.
    pub derived: Vec<(String, String)>,
    /// The actions the bounded check tries at each step. Nothing when there is neither
    /// a list of constructors nor samples.
    pub actions: Option<Actions>,
    /// How deep the bounded check explores: the spec's `depth`, or the default.
    pub depth: String,
    /// How many states a native walk visits: the spec's `states`, or [`NATIVE_BUDGET`].
    pub states: u32,
    /// Each property written as `Temporal.leadsTo` or `Temporal.eventually` over the
    /// spec's `init` and `step`, under fairness alone, in the spec's order.
    pub liveness: Vec<Liveness>,
    /// Each property written as `Temporal.reachable` over the spec's `init` and `step`, with
    /// its goal, in the spec's order.
    pub reachable: Vec<(String, Predicate)>,
    /// Each property written as `Temporal.stable` over the spec's `step`, in the spec's order.
    pub stable: Vec<Stable>,
    /// The type of the states, as the spec writes it after `init` or in `step`.
    pub state: String,
    /// Whether the spec defines `init`, where the walks of invariants, liveness and
    /// reachability start.
    pub init: bool,
    /// Whether `step` is computable, so that Lean can run the machine.
    pub computable: bool,
    /// The type of the actions, when the spec names it.
    pub action: Option<String>,
    /// Each enumeration the walks need, with the list of its values: a type of `types` whose
    /// constructors take no argument, when the spec takes a function of it, quantifies over it or
    /// states a stable property, and `Bool` when the spec takes a function of it.
    pub listed: Vec<(String, String)>,
}

/// A liveness property the lasso check can refute.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Liveness {
    /// The property's name in the spec.
    pub name: String,
    /// What the property assumes of a run, in the order of its conjunction.
    pub needs: Vec<Need>,
    /// Where the property starts: `p` of `leadsTo`, nothing for `eventually`.
    pub start: Option<Predicate>,
    /// What must follow: `q` of `leadsTo`, or of `eventually`.
    pub goal: Predicate,
}

/// A fairness condition a property assumes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Need {
    /// The action, as the spec writes it, comes again and again.
    Again(String),
    /// The group of actions acts when it can act from some point on.
    Weak(Predicate),
    /// The group of actions acts when it can act again and again.
    Strong(Predicate),
}

impl Need {
    /// The condition as a constructor of `FormalLasso.Fairness` and of `Temporal.Need`.
    fn term(&self, decided: &mut dyn FnMut(&Predicate) -> String) -> String {
        match self {
            Self::Again(action) => {
                format!(".again (fun formal_a => decide (formal_a = {action}))")
            }
            Self::Weak(group) => format!(".weak {}", decided(group)),
            Self::Strong(group) => format!(".strong {}", decided(group)),
        }
    }

    /// The rule that turns the condition into a `Temporal.Need` that decides its group.
    fn rule(&self) -> &'static str {
        match self {
            Self::Again(_) => "Temporal.holds_again",
            Self::Weak(_) => "Temporal.holds_weak",
            Self::Strong(_) => "Temporal.holds_strong",
        }
    }
}

/// The states a walk reached, in its order. For a liveness property, each entry holds the state,
/// its ranks with the place of the condition that helps in each, its own index, and the index of
/// the state each action leads to. For invariants, it holds the state and those last indices.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Ranking {
    /// One Lean term per state: `(<state>, [(<rank>, <condition>)], <index>, [<index>])`, or
    /// `(<state>, [<index>])`.
    pub entries: Vec<String>,
    /// Each invariant that fails in a reached state, with the actions that lead there.
    pub broken: Vec<(String, String)>,
}

impl Ranking {
    /// How many pairs of a state and an action the kernel checks.
    #[must_use]
    pub fn pairs(&self) -> u32 {
        let actions = self
            .entries
            .first()
            .and_then(|entry| entry.rsplit_once('['))
            .map_or(1, |(_, moves)| moves.matches(',').count() + 1);
        u32::try_from(self.entries.len() * actions).unwrap_or(u32::MAX)
    }
}

/// What a file that lists the states of a machine printed under `id`.
#[must_use]
pub fn read_ranking(id: &str, printed: &[&str]) -> Option<Ranking> {
    let ranked = format!("{RANK_MARK} {id} ranked\u{1f}");
    let broken = format!("{RANK_MARK} {id} broken\u{1f}");
    let parts = |line: &str| {
        line.trim_end()
            .split('\u{1f}')
            .map(str::to_string)
            .collect()
    };
    let lines = || printed.iter().flat_map(|text| text.lines());
    let ranking = Ranking {
        entries: lines()
            .find_map(|line| line.strip_prefix(&ranked))
            .map(parts)
            .unwrap_or_default(),
        broken: lines()
            .filter_map(|line| line.strip_prefix(&broken)?.trim_end().split_once('\u{1f}'))
            .map(|(name, trace)| (name.to_string(), trace.to_string()))
            .collect(),
    };
    (!ranking.entries.is_empty() || !ranking.broken.is_empty()).then_some(ranking)
}

/// How a proof takes each condition from the property's assumption `h`, and the assumption from
/// the conditions that `h` says a run meets.
fn assumption_terms(needs: &[Need]) -> (String, String) {
    let each = needs.iter().enumerate().rev().fold(
        "(fun _ h => nomatch h)".to_string(),
        |rest, (at, need)| {
            let last = if at + 1 == needs.len() { "" } else { ".1" };
            let place = ".2".repeat(at);
            format!(
                "(List.forall_mem_cons.mpr ⟨({}.mpr h{place}{last}), {rest}⟩)",
                need.rule()
            )
        },
    );
    let whole: Vec<String> = needs
        .iter()
        .enumerate()
        .map(|(at, need)| {
            let member = (0..at).fold("(.head _)".to_string(), |member, _| {
                format!("(.tail _ {member})")
            });
            format!("({}.mp (h _ {member}))", need.rule())
        })
        .collect();
    let whole = match whole.as_slice() {
        [] => "trivial".to_string(),
        [one] => one.clone(),
        _ => format!("⟨{}⟩", whole.join(", ")),
    };
    (each, whole)
}

fn braun(entries: &[String], at: &[usize]) -> String {
    let Some((first, rest)) = at.split_first() else {
        return ".leaf".to_string();
    };
    let odd: Vec<usize> = rest.iter().step_by(2).copied().collect();
    let even: Vec<usize> = rest.iter().skip(1).step_by(2).copied().collect();
    format!(
        "(.node {} {} {})",
        braun(entries, &odd),
        entries[*first],
        braun(entries, &even)
    )
}

/// A property that `goal` comes to hold for good, from each state where `initial` holds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Stable {
    /// The property's name in the spec.
    pub name: String,
    /// Which states a run starts from.
    pub initial: Predicate,
    /// What holds for good on each run, after some point.
    pub goal: Predicate,
}

/// A state predicate a liveness property names.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Predicate {
    /// A definition of the spec, by its name in the namespace.
    Named(String),
    /// A term in parentheses, as the spec writes it.
    Term(String),
}

impl Predicate {
    fn meant(&self, namespace: &str) -> String {
        match self {
            Self::Term(term) => term.clone(),
            Self::Named(name) => format!("{namespace}.{name}"),
        }
    }
}

/// Where the bounded check takes its actions from.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Actions {
    /// Every constructor of the action type, none taking an argument, as a Lean list.
    /// Lean proves the list complete before the check uses it.
    Constructors(String),
    /// The spec's `<Action>.samples`.
    Samples(String),
}

impl Actions {
    fn expression(&self) -> String {
        match self {
            Self::Constructors(_) => self.complete(),
            Self::Samples(samples) => samples.clone(),
        }
    }

    fn complete(&self) -> String {
        format!("(FormalBounded.complete {} {})", self.list(), self.proof())
    }

    /// Whether the list holds each action, as a term that Lean decides when it reads the file.
    fn every(&self) -> String {
        match self {
            Self::Constructors(_) => " true".to_string(),
            Self::Samples(samples) => format!(
                " (by first | (refine (fun (_ : ∀ a, a ∈ {samples}) => true) ?_; intro a; \
                 cases a <;> simp [{samples}] <;> first | decide +revert | \
                 (rename_i x; cases x <;> simp); done) | exact false)"
            ),
        }
    }

    fn list(&self) -> &str {
        match self {
            Self::Constructors(list) | Self::Samples(list) => list,
        }
    }

    fn proof(&self) -> String {
        match self {
            Self::Constructors(_) => "(by intro a; cases a <;> simp)".to_string(),
            Self::Samples(samples) => {
                format!(
                    "(by intro a; cases a <;> simp [{samples}] <;> \
                     first | decide +revert | (rename_i x; cases x <;> simp))"
                )
            }
        }
    }
}

/// What the induction test found for one invariant, or for several together.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub enum Inductive {
    /// A state where the invariants hold, an action, and the state after it, where they do not.
    Broken {
        /// The state, as Lean prints it.
        state: String,
        /// The action, as Lean prints it.
        action: String,
        /// The state after the action, as Lean prints it.
        next: String,
    },
    /// The invariants held in some drawn states, and no action from them broke them.
    Kept,
}

/// The file that tests induction, and the invariants each of its tests covers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Induction {
    /// The file, ready for Lean.
    pub lean_code: String,
    /// The properties each test covers, in order: each one alone, then all of them
    /// when there is more than one.
    pub groups: Vec<Vec<String>>,
}

/// What the bounded check found for one invariant.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub enum Explored {
    /// A list of actions after which the invariant does not hold: a shortest one from the walk,
    /// or one without a loop from a random run past it.
    Falsified(String),
    /// A run the liveness property fails on: these actions, then the loop forever.
    Lasso {
        /// The actions to the loop, as Lean prints them.
        prefix: String,
        /// The actions the loop repeats, as Lean prints them.
        cycle: String,
    },
    /// A run from `start` on which a stable property fails again and again: these actions,
    /// then the loop forever.
    Unstable {
        /// The state the run starts from, as Lean prints it.
        start: String,
        /// The actions to the loop, as Lean prints them.
        prefix: String,
        /// The actions the loop repeats, as Lean prints them.
        cycle: String,
    },
    /// A liveness property the check did not refute on a walk that missed part of the
    /// machine: cut at its depth or its state budget, or without a fair action.
    Unsettled,
    /// A shortest list of actions to a state the reachability property asks for.
    Reached(String),
    /// No state the walk reached satisfies the reachability property.
    Unreached {
        /// Whether the walk reached every state, with every action.
        settled: bool,
        /// How deep the check explored.
        depth: u32,
        /// How many distinct states it reached.
        states: u32,
    },
    /// The actions that change no state the walk reached.
    Idle {
        /// The actions, as Lean prints them.
        actions: Vec<String>,
        /// How deep the check explored.
        depth: u32,
        /// How many distinct states it reached.
        states: u32,
    },
    /// The invariant holds in every state reached within `depth` actions, or the
    /// liveness property holds on every reachable state.
    Bounded {
        /// How deep the check explored.
        depth: u32,
        /// How many distinct states it reached.
        states: u32,
        /// How many random runs from `init` went on past the walk without breaking the invariant.
        runs: u32,
        /// How many actions each of those runs took.
        steps: u32,
    },
}

impl Explored {
    /// Whether the interpreter's state budget may have stopped the walk that gave this answer,
    /// so that a native walk could answer more.
    #[must_use]
    pub fn cut(&self) -> bool {
        match self {
            Self::Unsettled => true,
            Self::Bounded { states, .. }
            | Self::Unreached { states, .. }
            | Self::Idle { states, .. } => *states > STATE_BUDGET,
            _ => false,
        }
    }
}

/// An invariant the bounded check found to hold in every state up to its depth.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Bound {
    /// The property, as `<namespace>.<name>.always`.
    pub id: String,
    /// How deep the check explored.
    pub depth: u32,
    /// How many distinct states it reached.
    pub states: u32,
    /// How many random runs from `init` went on past the walk, none when the walk reached
    /// every state.
    pub runs: u32,
    /// How many actions each of those runs took.
    pub steps: u32,
}

/// The file that explores a machine to a bound, and the id each of its lines answers.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Exploration {
    /// The file, ready for Lean.
    pub lean_code: String,
    /// The property each exploration answers, in order.
    pub ids: Vec<String>,
}

impl Machine {
    fn runs(&self) -> bool {
        !self.invariants.is_empty()
    }

    /// What formal adds after the spec: `run`, and one property per invariant.
    fn definitions(&self, namespace: &str) -> String {
        let noncomputable = if self.computable {
            ""
        } else {
            "noncomputable "
        };
        let mut lines = vec![format!(
            "{noncomputable}def _root_.{namespace}.run := List.foldl _root_.{namespace}.step _root_.{namespace}.init"
        )];
        lines.extend(self.invariants.iter().map(|invariant| {
            format!(
                "def _root_.{namespace}.{invariant}.{ALWAYS} : Prop := \
                 ∀ actions, _root_.{namespace}.{invariant} (_root_.{namespace}.run actions)"
            )
        }));
        lines.join("\n")
    }
}

/// A property the search found a counterexample to.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Refutation {
    /// The property, as `<namespace>.<name>`.
    pub id: String,
    /// The value of each variable, as Plausible prints it.
    pub counterexample: Vec<String>,
    /// What does not hold for those values.
    pub issue: String,
}

/// What Lean said on the line of one search.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
#[serde(tag = "answer")]
pub enum Answer {
    /// Lean said nothing, because the search never ran.
    Silent,
    /// The search ran and found no counterexample. An older formal saved an error of Lean as
    /// `Unrefuted`, so the name in the cache is another one.
    #[serde(rename = "Searched")]
    Unrefuted,
    /// The search found a counterexample.
    Refuted(Refutation),
    /// A hypothesis failed on each input the search drew.
    Vacuous,
    /// Lean could not run the search.
    Untested {
        /// What Lean said.
        said: String,
    },
}

/// A proof by induction, and the lines where its theorems start.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InductiveProof {
    /// The proof, without the spec.
    pub lean_code: String,
    /// The line where the theorems of each invariant start.
    pub starts: Vec<u32>,
    /// The line where the proofs of the properties start.
    pub results: u32,
}

/// The file that searches properties for a counterexample, and the line of each search.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Search {
    /// The file, ready for Lean.
    pub lean_code: String,
    /// Each property, and the line that searches it.
    pub lines: Vec<(String, u32)>,
}

/// A function of the spec that names the code it describes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Compared {
    /// The function, as `<namespace>.<name>`.
    pub function: String,
    /// What the `code:` line of its doc comment says.
    pub code: String,
    /// What formal read of the code, or why it could not.
    pub read: Result<Code, String>,
}

impl Compared {
    /// Whether the file of the code still reads as it did when the spec loaded.
    #[must_use]
    pub fn unchanged(&self) -> bool {
        self.read.as_ref().is_ok_and(|code| {
            fs::read_to_string(&code.path).is_ok_and(|source| sha256_hex(&source) == code.digest)
        })
    }
}

/// The code a `code:` line names, as formal read it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Code {
    /// The file, found from the directory of the spec upward.
    pub path: PathBuf,
    /// The function, as the `code:` line names it.
    pub name: String,
    /// The digest of the whole file.
    pub digest: String,
    /// What formal read of the function.
    pub function: formal_code::Function,
}

/// The inputs of a compared function, and the spec's answer to each.
#[derive(Clone, Debug, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Evaluated {
    /// The function, as `<namespace>.<name>`.
    pub function: String,
    /// What the `code:` line of its doc comment says.
    pub code: String,
    /// The inputs, as JSON.
    pub inputs: Vec<serde_json::Value>,
    /// The spec's answer to each input, in the same order.
    pub answers: Vec<serde_json::Value>,
    /// The changes of the function that no input formal found tells apart, by index, when the
    /// search answered.
    #[serde(default)]
    pub same: Option<Vec<u32>>,
    /// How many numbers of `<name>.valid` seed no input, past the first [`SEEDS`].
    #[serde(default)]
    pub left_out: u32,
    /// The types of the inputs that get no edge value and no constant of the code, because Lean
    /// rejected what formal derives for them.
    #[serde(default)]
    pub unseeded: Vec<String>,
    /// The inputs formal drew that `<name>.valid` refused, when it refused some.
    #[serde(default)]
    pub refused: Option<Refused>,
}

/// The drawn inputs that `<name>.valid` keeps from the comparison.
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Refused {
    /// How many `<name>.valid` refused.
    pub count: usize,
    /// How many formal drew.
    pub drawn: usize,
    /// One of the refused inputs, with a constant of the code when one holds it.
    pub example: serde_json::Value,
}

/// A spec of both models, with one property for each function of the first that a function of the
/// second describes too: the two give the same answer on every input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Second {
    /// Both specs, then the properties.
    pub spec: LeanSpec,
    /// The functions of the two models that name the same code.
    pub pairs: Vec<Pair>,
}

/// A function of the first model and the function of the second that names the same code.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pair {
    /// The function of the first model.
    pub first: String,
    /// The function of the second model.
    pub second: String,
    /// The property that states the two equal.
    pub id: String,
}

/// The inputs where the two functions of a pair answer differently, each with both answers.
#[derive(Clone, Debug, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Apart {
    /// Each input, then the first model's answer, then the second's.
    pub apart: Vec<(serde_json::Value, serde_json::Value, serde_json::Value)>,
    /// How many inputs the search tried.
    pub tried: u32,
}

/// What the file that compares the two models printed for the function `first`.
#[must_use]
pub fn read_apart(first: &str, printed: &[&str]) -> Option<Apart> {
    let mark = format!("{APART_MARK} {first} ");
    let mut lines = printed.iter().filter_map(|line| line.strip_prefix(&mark));
    let line = lines.next()?;
    if lines.next().is_some() {
        return None;
    }
    from_lean(line).ok()
}

/// What the search for inputs that tell changes apart found for one function.
#[derive(Debug, serde::Deserialize)]
pub struct Separated {
    /// Each input it added, with the spec's answer.
    pub added: Vec<(serde_json::Value, serde_json::Value)>,
    /// The changes no input tells apart, by index.
    pub same: Vec<u32>,
}

/// What the separation file printed for `function`, when it printed one line that reads.
#[must_use]
pub fn read_separation(function: &str, printed: &[&str]) -> Option<Separated> {
    let mark = format!("{SEPARATE_MARK} {function} ");
    let line = printed.iter().find_map(|line| line.strip_prefix(&mark))?;
    from_lean(line).ok()
}

/// A compared function with one operation or numeral changed, and its answers on the inputs.
#[derive(Clone, Debug, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Mutant {
    /// The function, as `<namespace>.<name>`.
    pub function: String,
    /// Which change, counted from 0 in the function.
    pub index: u32,
    /// The change, such as "`Int.fmod` for `%`".
    pub said: String,
    /// Whether the changed function gives the function's answer to each drawn input.
    pub same: bool,
}

/// Advice about one function or property of the spec, which fails nothing.
#[derive(Clone, Debug, PartialEq, Eq, serde::Deserialize, serde::Serialize)]
pub struct Advice {
    /// The function or the property.
    pub subject: String,
    /// What formal found.
    pub said: String,
}

/// What the mutation file printed.
#[derive(Clone, Debug, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Mutation {
    /// Each mutant that ran, in the order Lean printed them.
    pub mutants: Vec<Mutant>,
    /// Each operation of a compared function that Lean defines where the code may not.
    pub lints: Vec<Advice>,
}

/// The first input on which the code and the spec disagree.
#[derive(Clone, Debug, PartialEq)]
pub struct Difference {
    /// The function, as `<namespace>.<name>`.
    pub function: String,
    /// The input.
    pub input: serde_json::Value,
    /// What the spec answers.
    pub spec: serde_json::Value,
    /// What the code answers.
    pub code: serde_json::Value,
}

impl Evaluated {
    /// The first input whose answer from the code is not the spec's answer.
    #[must_use]
    pub fn first_difference(&self, code: &[serde_json::Value]) -> Option<Difference> {
        self.inputs
            .iter()
            .zip(&self.answers)
            .zip(code)
            .find(|((_, spec), code)| !same_json(spec, code))
            .map(|((input, spec), code)| Difference {
                function: self.function.clone(),
                input: input.clone(),
                spec: spec.clone(),
                code: code.clone(),
            })
    }
}

/// Whether `number` is a way to write `value`. An integer writes it with its exact digits, or with
/// its shortest digits and zeros after them, as JavaScript does.
fn writes(number: &serde_json::Number, value: f64) -> bool {
    if number.is_f64() {
        return number.as_f64() == Some(value);
    }
    let value = value + 0.0;
    let text = number.to_string();
    value.fract() == 0.0 && (text == format!("{value}") || text == format!("{value:.0}"))
}

/// Whether the code answers what the spec does: a float of the spec by its value, and an integer
/// by every digit. An integer of the spec never equals a float of the code.
#[must_use]
pub fn same_json(spec: &serde_json::Value, code: &serde_json::Value) -> bool {
    use serde_json::Value;
    match (spec, code) {
        (Value::Number(spec), Value::Number(code)) => {
            spec == code || spec.is_f64() && spec.as_f64().is_some_and(|value| writes(code, value))
        }
        (Value::Array(spec), Value::Array(code)) => {
            spec.len() == code.len() && spec.iter().zip(code).all(|(a, b)| same_json(a, b))
        }
        (Value::Object(spec), Value::Object(code)) => {
            spec.len() == code.len()
                && spec
                    .iter()
                    .all(|(key, a)| code.get(key).is_some_and(|b| same_json(a, b)))
        }
        _ => spec == code,
    }
}

const FUNCTION_MARK: &str = "formal-function";

const STRUCTURE_MARK: &str = "formal-structure";

type Fields = serde_json::Map<String, serde_json::Value>;

fn function_pairs(spec: &serde_json::Value) -> Option<&Vec<serde_json::Value>> {
    spec.get(FUNCTION_MARK)?.as_array()
}

fn structure_fields(spec: &serde_json::Value) -> Option<(&Fields, Vec<&str>)> {
    let optional = spec.get("optional")?.as_array()?;
    let optional = optional.iter().filter_map(serde_json::Value::as_str);
    Some((spec.get(STRUCTURE_MARK)?.as_object()?, optional.collect()))
}

/// What a comparison of one recorded state with the spec's state covered.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Coverage {
    /// Whether every recorded value is the spec's.
    pub same: bool,
    /// How many values were compared.
    pub compared: usize,
    /// The fields the recorded state leaves out.
    pub left_out: BTreeSet<String>,
    /// The functions, which are compared at the recorded arguments only.
    pub functions: BTreeSet<String>,
}

/// Compare a recorded state with the state the spec reaches, as the trace check prints it. The
/// recorded one may leave out the fields of a structure, and records a function as a list of
/// `[argument, value]` pairs. A field that Lean's JSON leaves out for `none` is `none` when the
/// recorded state leaves it out.
#[must_use]
pub fn cover(spec: &serde_json::Value, recorded: &serde_json::Value) -> Coverage {
    let mut coverage = Coverage {
        same: true,
        ..Coverage::default()
    };
    cover_at(spec, recorded, "", &mut coverage);
    coverage
}

fn cover_at(
    spec: &serde_json::Value,
    recorded: &serde_json::Value,
    path: &str,
    coverage: &mut Coverage,
) {
    if let Some(pairs) = function_pairs(spec) {
        let kind = if pairs.is_empty() {
            &mut coverage.left_out
        } else {
            &mut coverage.functions
        };
        kind.insert(path.to_string());
        for (pair, recorded) in pairs.iter().zip(recorded.as_array().into_iter().flatten()) {
            cover_at(&pair[1], &recorded[1], path, coverage);
        }
    } else if let Some((fields, optional)) = structure_fields(spec) {
        let Some(recorded) = recorded.as_object() else {
            coverage.same = false;
            return;
        };
        coverage.same &= recorded.keys().all(|name| fields.contains_key(name));
        for (name, value) in fields {
            let path = if path.is_empty() {
                name.clone()
            } else {
                format!("{path}.{name}")
            };
            if let Some(recorded) = recorded.get(name) {
                cover_at(value, recorded, &path, coverage);
            } else if optional.contains(&name.as_str()) {
                coverage.same &= value.is_null();
            } else {
                coverage.left_out.insert(path);
            }
        }
        let complete =
            |name: &String| recorded.contains_key(name) || optional.contains(&name.as_str());
        coverage.compared += usize::from(fields.keys().all(complete));
    } else if let (Some([first, second]), Some([one, two])) = (as_pair(spec), as_pair(recorded)) {
        cover_at(first, one, path, coverage);
        cover_at(second, two, path, coverage);
    } else {
        coverage.compared += 1;
        coverage.same &= same_json(spec, recorded);
    }
}

fn as_pair(value: &serde_json::Value) -> Option<&[serde_json::Value; 2]> {
    value.as_array()?.as_slice().try_into().ok()
}

/// The spec's state as a trace records it: without the marks of the trace check, and without
/// the functions the trace leaves out.
#[must_use]
pub fn unmarked(spec: &serde_json::Value) -> serde_json::Value {
    if let Some(pairs) = function_pairs(spec) {
        return pairs.iter().map(unmarked).collect();
    }
    if let Some((fields, optional)) = structure_fields(spec) {
        return fields
            .iter()
            .filter(|(name, value)| {
                !(value.is_null() && optional.contains(&name.as_str()))
                    && function_pairs(value).is_none_or(|pairs| !pairs.is_empty())
            })
            .map(|(name, value)| (name.clone(), unmarked(value)))
            .collect();
    }
    match spec.as_array() {
        Some(values) => values.iter().map(unmarked).collect(),
        None => spec.clone(),
    }
}

/// A proof put after the spec it proves, ready for Lean.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Composed {
    /// The file to check.
    pub lean_code: String,
    header: u32,
    offset: u32,
    proof_lines: u32,
}

/// A declaration of an unfinished proof, as Lean read it.
#[derive(Clone, Debug, PartialEq, Eq, serde::Deserialize)]
pub struct Declared {
    /// Its full name.
    pub name: String,
    /// The line and the column of the proof where it starts.
    pub first: (u32, u32),
    /// The line and the column where it ends.
    pub last: (u32, u32),
    /// Whether it is an axiom.
    pub axiom: bool,
}

impl Composed {
    fn require(&mut self, ids: &[&str]) {
        self.lean_code
            .extend(ids.iter().map(|id| format!("{HOLDS_COMMAND} \"{id}\"\n")));
    }

    /// What the proof declares, from what [`LeanSpec::draft`] printed, in the order of the file.
    /// Lean counts the lines from the end, because a run can put an import before the file.
    /// Nothing when Lean did not read the file to its end.
    #[must_use]
    pub fn declared(&self, printed: &str) -> Option<Vec<Declared>> {
        printed.lines().find(|line| *line == DECLARED_MARK)?;
        let lines = u32::try_from(self.lean_code.split('\n').count()).unwrap_or(u32::MAX);
        let place = |(from_end, column): (u32, u32)| {
            Some((self.proof_line(lines.checked_sub(from_end)?)?, column))
        };
        let mut declared: Vec<Declared> = printed
            .lines()
            .filter_map(|line| line.strip_prefix(DECLARED_MARK)?.strip_prefix(' '))
            .filter_map(|json| serde_json::from_str::<Declared>(json).ok())
            .filter_map(|found| {
                Some(Declared {
                    first: place(found.first)?,
                    last: place(found.last)?,
                    ..found
                })
            })
            .collect();
        declared.sort_by_key(|found| (found.first, Reverse(found.last)));
        Some(declared)
    }

    /// The line of the spec's source that a line of the composed file came from.
    #[must_use]
    pub fn spec_line(&self, line: u32) -> Option<u32> {
        line.checked_sub(self.header)
            .filter(|&spec_line| spec_line >= 1 && line <= self.offset)
    }

    /// The file up to the proof: the header, the spec and the check that the property exists.
    #[must_use]
    pub fn before_proof(&self) -> String {
        let lines: Vec<&str> = self.lean_code.split('\n').collect();
        lines[..lines.len().min(self.offset as usize)].join("\n")
    }

    /// The line of the proof that a line of the composed file came from.
    #[must_use]
    pub fn proof_line(&self, line: u32) -> Option<u32> {
        line.checked_sub(self.offset)
            .filter(|&proof_line| proof_line >= 1 && proof_line <= self.proof_lines)
    }
}

const IDENTIFIER: &str = r"[\p{L}_][\p{L}\p{N}_'!?]*";

fn pattern(cell: &'static OnceLock<Regex>, source: impl FnOnce() -> String) -> &'static Regex {
    cell.get_or_init(|| Regex::new(&source()).expect("the pattern is built from literals"))
}

fn namespace_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"^\s*namespace\s+({IDENTIFIER}(?:\.{IDENTIFIER})*)\s*$")
    })
}

fn section_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(
            r"^\s*(?:@\[[^\]]*\]\s*)?(?:public\s+)?(?:noncomputable\s+)?section(?:\s+({IDENTIFIER}(?:\.{IDENTIFIER})*))?\s*$"
        )
    })
}

struct Scopes {
    namespaces: Vec<String>,
    blocks: Vec<(String, usize, usize)>,
    closing: Vec<String>,
}

fn only_namespace(path: &Path, mut found: Vec<String>) -> Result<String, SpecError> {
    if found.len() > 1 {
        return Err(SpecError::Namespaces {
            path: path.to_path_buf(),
            found,
        });
    }
    found
        .pop()
        .ok_or_else(|| SpecError::NoNamespace(path.to_path_buf()))
}

fn scopes(masked: &str) -> Scopes {
    let mut namespaces: Vec<String> = Vec::new();
    let mut blocks: Vec<(String, usize, usize)> = Vec::new();
    let mut open: Option<(String, usize)> = None;
    let mut scopes: Vec<String> = Vec::new();
    let mut offset = 0;
    for line in masked.split_inclusive('\n') {
        let line_code = line.trim_end();
        if let Some(found) = namespace_pattern().captures(line_code) {
            let namespace = found[1].to_string();
            if !namespaces.contains(&namespace) {
                namespaces.push(namespace.clone());
            }
            open = Some((namespace, offset));
            scopes.clear();
        } else if let Some(found) = section_pattern().captures(line_code) {
            scopes.push(closer(found.get(1)));
        } else if mutual_pattern().is_match(line_code) {
            scopes.push(closer(None));
        } else if let Some(found) = scope_end_pattern().captures(line_code) {
            if scopes.last() == Some(&closer(found.get(1))) {
                scopes.pop();
            } else if let Some((namespace, start)) = open
                .take_if(|(open, _)| Some(open.as_str()) == found.get(1).map(|name| name.as_str()))
            {
                blocks.push((namespace, start, offset));
            }
        }
        offset += line.len();
    }
    let mut closing: Vec<String> = Vec::new();
    if let Some((namespace, start)) = open {
        blocks.push((namespace.clone(), start, masked.len()));
        closing.extend(scopes.into_iter().rev());
        closing.push(format!("end {namespace}"));
    }
    Scopes {
        namespaces,
        blocks,
        closing,
    }
}

fn mutual_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || r"^\s*mutual\s*$".to_string())
}

fn closer(name: Option<regex::Match<'_>>) -> String {
    name.map_or_else(
        || "end".to_string(),
        |name| format!("end {}", name.as_str()),
    )
}

fn scope_end_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"^\s*end(?:\s+({IDENTIFIER}(?:\.{IDENTIFIER})*))?\s*$")
    })
}

fn identifier_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || format!(r"^{IDENTIFIER}$"))
}

fn prop_definition_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        r"\b(def|abbrev)\s+([^\s:]+)\s*:\s*Prop\s*:=".to_string()
    })
}

macro_rules! command_prefix {
    () => {
        r"(?:(?:open|set_option)\s+[^\n]*?\s+in\s+)*"
    };
}

const COMMAND_PREFIX: &str = command_prefix!();

const COMMAND_START: &str = r"(?m)(?:^|\s)";

const DEFINITION: &str = concat!(
    command_prefix!(),
    r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|partial)\s+)*(?:def|abbrev)\s+"
);

fn command_prefix_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || format!(r"\A[ \t]*{COMMAND_PREFIX}\z"))
}

const THEOREM: &str = concat!(
    command_prefix!(),
    r"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec)\s+)*(?:theorem|lemma)\s+"
);

fn theorem_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"{COMMAND_START}{THEOREM}({IDENTIFIER}(?:\.{IDENTIFIER})*)")
    })
}

fn definition_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"{COMMAND_START}{DEFINITION}({IDENTIFIER}(?:\.{IDENTIFIER})*)")
    })
}

fn doc_comment_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || r"(?s)/--(.*?)-/".to_string())
}

fn documented_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"\A\s*{DEFINITION}({IDENTIFIER}(?:\.{IDENTIFIER})*)")
    })
}

fn code_line_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        r"(?m)^[ \t]*code:[ \t]*(\S[^\n]*?)[ \t]*$".to_string()
    })
}

fn definitions<'a>(code: &'a str, blocks: &[(String, usize, usize)]) -> HashMap<&'a str, bool> {
    definition_pattern()
        .captures_iter(code)
        .filter_map(|found| {
            Some((
                found.get(1)?.as_str(),
                in_block(blocks, found.get(0)?.start()),
            ))
        })
        .collect()
}

fn deriving(
    types: &[String],
    derived: &[(String, String)],
    classes: &[&str],
    scope: &str,
    namespace: &str,
) -> Vec<String> {
    let known = |declared: &str, class: &str| {
        let name = class.rsplit('.').next().unwrap_or(class);
        derived
            .iter()
            .any(|(by, derived)| by == declared && derived == name)
    };
    types
        .iter()
        .flat_map(|declared| {
            classes
                .iter()
                .filter(|class| !known(declared, class))
                .map(move |class| {
                    format!("{scope}deriving instance {class} for {namespace}.{declared}")
                })
        })
        .collect()
}

fn in_block(blocks: &[(String, usize, usize)], at: usize) -> bool {
    blocks
        .iter()
        .any(|(_, start, end)| *start <= at && at < *end)
}

fn init_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"{COMMAND_START}{DEFINITION}init\s*:\s*({IDENTIFIER})\s*(?::=|where)")
    })
}

fn declared_type_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"(?m)^[ \t]*(?:inductive|structure)\s+({IDENTIFIER})")
    })
}

fn plain_structure_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"(?m)^[ \t]*structure\s+({IDENTIFIER})\s[^(\[{{⦃:]*?\bwhere\b")
    })
}

fn derived(code: &str, types: &[String], namespace: &str) -> Vec<(String, String)> {
    static NEXT: OnceLock<Regex> = OnceLock::new();
    static CLAUSE: OnceLock<Regex> = OnceLock::new();
    static STANDALONE: OnceLock<Regex> = OnceLock::new();
    let next = pattern(&NEXT, || {
        r"(?m)^[ \t]*(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(?:inductive|structure|class|def|abbrev|theorem|instance|namespace|end|section|open|deriving[ \t]+instance|@\[|#)\b"
            .to_string()
    });
    let clause = pattern(&CLAUSE, || r"(?m)\bderiving[ \t]+([^\n]+)$".to_string());
    let standalone = pattern(&STANDALONE, || {
        r"(?m)^[ \t]*deriving[ \t]+instance[ \t]+([^\n]+?)[ \t]+for[ \t]+([^\n]+)$".to_string()
    });
    let last = |name: &str| {
        name.trim()
            .rsplit('.')
            .next()
            .unwrap_or_default()
            .to_string()
    };
    let split = |list: &str| -> Vec<String> { list.split(',').map(last).collect() };
    let mut found = Vec::new();
    for declared in types {
        let header = Regex::new(&format!(
            r"(?m)^[ \t]*(?:inductive|structure)\s+{}\b",
            regex::escape(declared)
        ))
        .expect("the pattern is built from an identifier");
        let Some(start) = header.find(code) else {
            continue;
        };
        let rest = &code[start.end()..];
        let body = &rest[..next.find(rest).map_or(rest.len(), |end| end.start())];
        for classes in clause.captures_iter(body) {
            found.extend(
                split(&classes[1])
                    .into_iter()
                    .map(|class| (declared.clone(), class)),
            );
        }
    }
    for line in standalone.captures_iter(code) {
        for named in line[2].split(',').map(str::trim) {
            let own = named
                .strip_prefix(&format!("{namespace}."))
                .unwrap_or(named);
            if let Some(declared) = types.iter().find(|declared| *declared == own) {
                found.extend(
                    split(&line[1])
                        .into_iter()
                        .map(|class| (declared.clone(), class)),
                );
            }
        }
    }
    found
}

fn found_in_block(pattern: &Regex, code: &str, blocks: &[(String, usize, usize)]) -> bool {
    pattern
        .find_iter(code)
        .any(|whole| in_block(blocks, whole.start()))
}

fn captured_in_block(
    pattern: &Regex,
    code: &str,
    blocks: &[(String, usize, usize)],
) -> Vec<String> {
    pattern
        .captures_iter(code)
        .filter(|found| {
            found
                .get(0)
                .is_some_and(|whole| in_block(blocks, whole.start()))
        })
        .map(|found| found[1].to_string())
        .collect()
}

fn constructors(code: &str, action: &str) -> Option<Vec<String>> {
    let header = Regex::new(&format!(
        r"(?m)^[ \t]*inductive\s+{}(?:\s*:\s*Type)?(?:\s+where)?[ \t]*(.*)$",
        regex::escape(action)
    ))
    .expect("the pattern is built from literals");
    let found = header.captures(code)?;
    let mut cases = found[1].to_string();
    for line in code[found.get(0)?.end()..].lines().skip(1) {
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        if line.starts_with(['(', '{', '[', '⦃', ':']) {
            return None;
        }
        if !line.starts_with('|') {
            break;
        }
        cases.push(' ');
        cases.push_str(line);
    }
    let cases = cases.split(" deriving ").next().unwrap_or_default();
    let names: Vec<String> = cases
        .split('|')
        .map(str::trim)
        .filter(|case| !case.is_empty())
        .map(ToString::to_string)
        .collect();
    let all_plain = names.iter().all(|name| identifier_pattern().is_match(name));
    (all_plain && !names.is_empty()).then_some(names)
}

fn action_type(
    code: &str,
    blocks: &[(String, usize, usize)],
    state: &str,
    namespace: &str,
) -> Option<String> {
    let qualified = format!(r"((?:{IDENTIFIER}\.)*{IDENTIFIER})");
    let arrow = Regex::new(&format!(
        r"{COMMAND_START}{DEFINITION}step\s*(?:\(\s*{IDENTIFIER}\s*:\s*{state}\s*\)\s*)?:\s*(?:{state}\s*→\s*)?{qualified}\s*→\s*{state}"
    ))
    .expect("the pattern is built from literals");
    let binders = Regex::new(&format!(
        r"{COMMAND_START}{DEFINITION}step\s*\(\s*{IDENTIFIER}\s*:\s*{state}\s*\)\s*\(\s*{IDENTIFIER}\s*:\s*{qualified}\s*\)\s*:\s*{state}"
    ))
    .expect("the pattern is built from literals");
    let action = captured_in_block(&arrow, code, blocks)
        .into_iter()
        .chain(captured_in_block(&binders, code, blocks))
        .next()?;
    let prefix = format!("{namespace}.");
    Some(
        action
            .strip_prefix(&prefix)
            .map_or(action.clone(), ToString::to_string),
    )
}

fn computable(code: &str, blocks: &[(String, usize, usize)]) -> bool {
    let marked = definition_pattern().captures_iter(code).any(|found| {
        let whole = found.get(0).map_or(0..0, |whole| whole.range());
        ["init", "step"].contains(&&found[1])
            && in_block(blocks, whole.start)
            && found[0].contains("noncomputable")
    });
    !marked && !noncomputable_section_pattern().is_match(code)
}

fn noncomputable_section_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"{COMMAND_START}noncomputable\s+section\b")
    })
}

fn states_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"{COMMAND_START}{DEFINITION}states\s*:\s*Nat\s*:=\s*([^\n]*)")
    })
}

fn declared_states(
    path: &Path,
    masked: &str,
    blocks: &[(String, usize, usize)],
) -> Result<u32, SpecError> {
    let Some(value) = captured_in_block(states_pattern(), masked, blocks)
        .into_iter()
        .next()
    else {
        return Ok(NATIVE_BUDGET);
    };
    let value = value.trim().to_string();
    let digits = !value.is_empty() && value.chars().all(|c| c.is_ascii_digit() || c == '_');
    digits
        .then(|| value.replace('_', "").parse().ok())
        .flatten()
        .ok_or_else(|| SpecError::States {
            path: path.to_path_buf(),
            value,
        })
}

fn depth_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(r"{COMMAND_START}{DEFINITION}depth\s*:\s*Nat\s*:=")
    })
}

fn plain_values(masked: &str, declared: &str, namespace: &str) -> Option<String> {
    let names: Vec<String> = constructors(masked, declared)?
        .iter()
        .map(|name| format!("{namespace}.{declared}.{name}"))
        .collect();
    Some(format!("[{}]", names.join(", ")))
}

fn takes_a_function(masked: &str, declared: &str, namespace: &str) -> bool {
    let name = format!(
        r"(?:{}\.)?{}",
        regex::escape(namespace),
        regex::escape(declared)
    );
    Regex::new(&format!(
        r"(?:^|[^\w.]){name}\s*(?:→|->)|[∀∃][^,∀∃]*:\s*{name}\s*[,)]"
    ))
    .expect("the pattern is built from literals")
    .is_match(masked)
}

fn listed(masked: &str, types: &[String], every: bool, namespace: &str) -> Vec<(String, String)> {
    static STEP: OnceLock<Regex> = OnceLock::new();
    static BOOL: OnceLock<Regex> = OnceLock::new();
    let step = pattern(&STEP, || {
        format!(r"{COMMAND_START}{DEFINITION}step\b[^|=]*")
    });
    let bool = pattern(&BOOL, || r"(?:^|[^\w.])Bool\s*(?:→|->)".to_string());
    let read = step.replace_all(masked, "");
    let flags = bool
        .is_match(&read)
        .then(|| ("Bool".to_string(), "[false, true]".to_string()));
    types
        .iter()
        .filter(|declared| every || takes_a_function(&read, declared, namespace))
        .filter_map(|declared| {
            Some((
                format!("{namespace}.{declared}"),
                plain_values(masked, declared, namespace)?,
            ))
        })
        .chain(flags)
        .collect()
}

fn machine(
    masked: &str,
    code: &str,
    blocks: &[(String, usize, usize)],
    defined: &HashMap<&str, bool>,
    namespace: &str,
    stated: &[(&str, usize)],
) -> Option<Machine> {
    if defined.get("step") != Some(&true) {
        return None;
    }
    let init = captured_in_block(init_pattern(), masked, blocks)
        .into_iter()
        .next();
    let written = match &init {
        Some(state) => state.clone(),
        None => step_state(masked, blocks)?,
    };
    let state = regex::escape(&written);
    let action = action_type(masked, blocks, &state, namespace);
    let actions = action.as_ref().and_then(|action| {
        plain_values(masked, action, namespace)
            .map(Actions::Constructors)
            .or_else(|| {
                (defined.get(format!("{action}.samples").as_str()) == Some(&true))
                    .then(|| Actions::Samples(format!("{namespace}.{action}.samples")))
            })
    });
    let depth = if found_in_block(depth_pattern(), masked, blocks) {
        format!("{namespace}.depth")
    } else {
        DEFAULT_DEPTH.to_string()
    };
    let invariant = Regex::new(&format!(
        r"{COMMAND_START}{DEFINITION}({IDENTIFIER})\s*(?::\s*{state}\s*→|\(\s*{IDENTIFIER}\s*:\s*{state}\s*\)\s*:)\s*Prop\s*:="
    ))
    .expect("the pattern is built from literals");
    let invariants = if init.is_some() {
        captured_in_block(&invariant, masked, blocks)
    } else {
        Vec::new()
    };
    let liveness: Vec<Liveness> = stated
        .iter()
        .filter_map(|(name, end)| liveness(name, declaration(code, *end), namespace))
        .collect();
    let reachable: Vec<(String, Predicate)> = stated
        .iter()
        .filter_map(|(name, end)| {
            let goal = reachable(declaration(code, *end), namespace)?;
            Some(((*name).to_string(), goal))
        })
        .collect();
    let stable: Vec<Stable> = stated
        .iter()
        .filter_map(|(name, end)| stable(name, declaration(code, *end), namespace))
        .collect();
    if invariants.is_empty() && liveness.is_empty() && reachable.is_empty() && stable.is_empty() {
        return None;
    }
    let types = captured_in_block(declared_type_pattern(), masked, blocks);
    let declared = definitions_of(masked, namespace);
    let property = |name: &String| {
        invariants.contains(name) || stated.iter().any(|(stated, _)| stated == name)
    };
    let own: Vec<String> = declared
        .iter()
        .filter(|(name, text)| property(name) && bounds_a_quantifier(text))
        .map(|(name, _)| name.clone())
        .collect();
    let mut ranged = own.clone();
    ranged.extend(
        naming(&declared, namespace, own)
            .into_iter()
            .filter(property),
    );
    let (conditions, through): (Vec<String>, _) =
        naming(&declared, namespace, vec!["step".to_string()])
            .into_iter()
            .partition(|name| invariants.contains(name));
    Some(Machine {
        following: conditions.clone(),
        conditions,
        through,
        ranged,
        invariants,
        listed: listed(masked, &types, !stable.is_empty(), namespace),
        derived: derived(masked, &types, namespace),
        types,
        structures: captured_in_block(plain_structure_pattern(), masked, blocks),
        actions,
        depth,
        states: NATIVE_BUDGET,
        liveness,
        reachable,
        stable,
        state: written,
        init: init.is_some(),
        computable: computable(masked, blocks),
        action,
    })
}

fn bounds_a_quantifier(text: &str) -> bool {
    static ARROW: OnceLock<Regex> = OnceLock::new();
    static QUANTIFIER: OnceLock<Regex> = OnceLock::new();
    let arrow = pattern(&ARROW, || r"=>|<?->|<-|\|>|<\||<;>".to_string());
    let quantifier = pattern(&QUANTIFIER, || r"[∀∃]|\b(?:forall|exists)\b".to_string());
    quantifier.is_match(text) && arrow.replace_all(text, " ").contains(['<', '≤', '>', '≥'])
}

fn definitions_of<'a>(masked: &'a str, namespace: &str) -> Vec<(String, &'a str)> {
    static DEFINES: OnceLock<Regex> = OnceLock::new();
    let defines = pattern(&DEFINES, || format!(r"^\s*{DEFINITION}"));
    qualified_at(masked, named_declaration_pattern())
        .into_iter()
        .filter_map(|(name, at)| {
            let name = name.strip_prefix(namespace)?.strip_prefix('.')?.to_string();
            let text = declaration(masked, at);
            defines.is_match(text).then_some((name, text))
        })
        .collect()
}

fn naming(declared: &[(String, &str)], namespace: &str, roots: Vec<String>) -> Vec<String> {
    let own = roots.len();
    let mut reaching = roots;
    let mut read = 0;
    while let Some(name) = reaching.get(read) {
        let named = Regex::new(&format!(
            r"(?:^|[^\w.'])(?:(?:_root_\.)?{}\.)?{}(?:[^\w.':\s]|\s+[^:\s]|\s*$)",
            regex::escape(namespace),
            regex::escape(name)
        ))
        .expect("the pattern is built from identifiers");
        let found: Vec<String> = declared
            .iter()
            .filter(|(other, text)| !reaching.contains(other) && named.is_match(text))
            .map(|(other, _)| other.clone())
            .collect();
        reaching.extend(found);
        read += 1;
    }
    reaching.split_off(own)
}

fn declaration(code: &str, from: usize) -> &str {
    let rest = &code[from..];
    let first = rest.find('\n').map_or(rest.len(), |index| index + 1);
    let body: usize = rest[first..]
        .split_inclusive('\n')
        .take_while(|line| !ends_declaration(line))
        .map(str::len)
        .sum();
    &rest[..first + body]
}

fn ends_declaration(line: &str) -> bool {
    let line = pystr::strip(line);
    line.starts_with('#') || declaration_start_pattern().is_match(line)
}

fn declaration_start_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        r"^(?:@\[|(?:private|protected|noncomputable|partial|def|abbrev|theorem|lemma|instance|example|structure|inductive|class|namespace|section|end|open|variable|deriving|set_option|attribute|axiom|opaque|universe|mutual|notation|macro|syntax|local|scoped)\b)".to_string()
    })
}

fn arguments(text: &str) -> Option<Vec<&str>> {
    let mut found = Vec::new();
    let mut depth = 0usize;
    let mut start = None;
    for (at, c) in text.char_indices() {
        match c {
            '(' | '[' | '⟨' | '{' => {
                depth += 1;
                start.get_or_insert(at);
            }
            ')' | ']' | '⟩' | '}' => depth = depth.checked_sub(1)?,
            c if pystr::is_space(c) && depth == 0 => {
                if let Some(begin) = start.take() {
                    found.push(&text[begin..at]);
                }
            }
            _ => {
                start.get_or_insert(at);
            }
        }
    }
    if depth != 0 {
        return None;
    }
    if let Some(begin) = start {
        found.push(&text[begin..]);
    }
    Some(found)
}

fn parenthesized(argument: &str) -> Option<&str> {
    let inner = argument.strip_prefix('(')?.strip_suffix(')')?;
    (arguments(inner).is_some()).then_some(pystr::strip(inner))
}

fn fairness(assumed: &str, namespace: &str) -> Option<Vec<Need>> {
    let inner = parenthesized(assumed)?;
    let words = arguments(inner)?;
    let mut needs = Vec::new();
    let mut assume = |condition: &[&str]| {
        needs.push(match condition {
            ["Temporal.fair", action] => Need::Again((*action).to_string()),
            [
                kind @ ("Temporal.weak" | "Temporal.strong"),
                init,
                step,
                actions,
            ] if own(init, "init", namespace) && own(step, "step", namespace) => {
                let group = predicate(actions, namespace)?;
                if *kind == "Temporal.strong" {
                    Need::Strong(group)
                } else {
                    Need::Weak(group)
                }
            }
            _ => return None,
        });
        Some(())
    };
    if words.first() != Some(&"fun") {
        assume(&words)?;
        return Some(needs);
    }
    let (binder, body) = inner.strip_prefix("fun ")?.split_once("=>")?;
    let binder = pystr::strip(binder);
    let words = arguments(body)?;
    if words != ["True"] {
        for part in words.split(|word| *word == "∧") {
            let (run, condition) = part.split_last()?;
            (*run == binder).then_some(())?;
            assume(condition)?;
        }
    }
    Some(needs)
}

fn predicate(argument: &str, namespace: &str) -> Option<Predicate> {
    if parenthesized(argument).is_some() {
        return Some(Predicate::Term(argument.to_string()));
    }
    let named = argument
        .strip_prefix(&format!("{namespace}."))
        .unwrap_or(argument);
    identifier_pattern()
        .is_match(named)
        .then(|| Predicate::Named(named.to_string()))
}

fn own(word: &str, name: &str, namespace: &str) -> bool {
    word == name || word == format!("{namespace}.{name}")
}

fn reachable(body: &str, namespace: &str) -> Option<Predicate> {
    let words = arguments(body)?;
    let ["Temporal.reachable", init, step, goal] = words.as_slice() else {
        return None;
    };
    (own(init, "init", namespace) && own(step, "step", namespace))
        .then(|| predicate(goal, namespace))?
}

fn stable(name: &str, body: &str, namespace: &str) -> Option<Stable> {
    let words = arguments(body)?;
    let ["Temporal.stable", initial, step, goal] = words.as_slice() else {
        return None;
    };
    own(step, "step", namespace).then_some(())?;
    Some(Stable {
        name: name.to_string(),
        initial: predicate(initial, namespace)?,
        goal: predicate(goal, namespace)?,
    })
}

fn step_state(code: &str, blocks: &[(String, usize, usize)]) -> Option<String> {
    captured_in_block(step_state_pattern(), code, blocks)
        .into_iter()
        .next()
}

fn step_state_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(
            r"{COMMAND_START}{DEFINITION}step\s*(?:\(\s*{IDENTIFIER}\s*:|:)\s*({IDENTIFIER})\s*[)→]"
        )
    })
}

fn liveness(name: &str, body: &str, namespace: &str) -> Option<Liveness> {
    let words = arguments(body)?;
    let (init, step, assumed, start, goal) = match words.as_slice() {
        ["Temporal.leadsTo", init, step, assumed, start, goal] => {
            (init, step, assumed, Some(start), goal)
        }
        ["Temporal.eventually", init, step, assumed, goal] => (init, step, assumed, None, goal),
        _ => return None,
    };
    if !own(init, "init", namespace) || !own(step, "step", namespace) {
        return None;
    }
    Some(Liveness {
        name: name.to_string(),
        needs: fairness(assumed, namespace)?,
        start: start.map_or(Some(None), |start| predicate(start, namespace).map(Some))?,
        goal: predicate(goal, namespace)?,
    })
}

fn stated_properties<'a>(
    path: &Path,
    masked: &'a str,
    code: &str,
    blocks: &[(String, usize, usize)],
) -> Result<Vec<(&'a str, usize)>, SpecError> {
    let mut stated = Vec::new();
    for found in prop_definition_pattern().captures_iter(masked) {
        let whole = found.get(0).map_or(0..0, |whole| whole.range());
        let line_start = masked[..whole.start]
            .rfind('\n')
            .map_or(0, |index| index + 1);
        let block = blocks
            .iter()
            .find(|(_, start, end)| *start <= whole.start && whole.start < *end);
        let (_, [kind, name]) = found.extract();
        let registrable = kind == "def"
            && command_prefix_pattern().is_match(&masked[line_start..whole.start])
            && identifier_pattern().is_match(name);
        match block {
            Some(_) if registrable => stated.push((name, whole.end)),
            _ => {
                let line_end = code[whole.end..]
                    .find('\n')
                    .map_or(code.len(), |index| whole.end + index);
                return Err(SpecError::UnregisteredProperty {
                    path: path.to_path_buf(),
                    line: code[line_start..line_end]
                        .split_whitespace()
                        .collect::<Vec<_>>()
                        .join(" "),
                });
            }
        }
    }
    Ok(stated)
}

fn sampled_types(defined: &HashMap<&str, bool>) -> Vec<String> {
    let mut types: Vec<String> = defined
        .iter()
        .filter(|(_, inside)| **inside)
        .filter_map(|(name, _)| name.strip_suffix(".samples"))
        .filter(|name| identifier_pattern().is_match(name))
        .map(ToString::to_string)
        .collect();
    types.sort();
    types
}

fn compared_functions(
    path: &Path,
    text: &str,
    namespace: &str,
    defined: &HashMap<&str, bool>,
    machine: Option<&Machine>,
) -> Result<Vec<Compared>, SpecError> {
    let mut compared = Vec::new();
    for found in doc_comment_pattern().captures_iter(text) {
        let Some(code_line) = code_line_pattern().captures(&found[1]) else {
            continue;
        };
        let after = found.get(0).map_or("", |whole| &text[whole.end()..]);
        let name = documented_pattern()
            .captures(after)
            .and_then(|documented| documented.get(1))
            .map(|name| name.as_str());
        let name = match name.map(|name| (name, defined.get(name))) {
            Some((_, None)) => continue,
            Some((name, Some(true))) => name,
            _ => {
                return Err(SpecError::UncomparableCode {
                    path: path.to_path_buf(),
                    line: format!("code: {}", &code_line[1]),
                });
            }
        };
        if let Some(machine) = machine.filter(|_| name == "step") {
            if machine.actions.is_none() {
                return Err(SpecError::NoReplayActions(path.to_path_buf()));
            }
            compared.push(Compared {
                function: format!("{namespace}.run"),
                code: code_line[1].to_string(),
                read: read_code(path, &code_line[1]),
            });
            continue;
        }
        let function = format!("{namespace}.{name}");
        if defined.get(format!("{name}.inputs").as_str()) != Some(&true) {
            return Err(SpecError::NoInputs {
                path: path.to_path_buf(),
                function,
            });
        }
        compared.push(Compared {
            function,
            code: code_line[1].to_string(),
            read: read_code(path, &code_line[1]),
        });
    }
    Ok(compared)
}

fn read_code(spec: &Path, line: &str) -> Result<Code, String> {
    let Some((file, name)) = line.split_once([' ', '\t']) else {
        return Err(format!("`{line}` names no function"));
    };
    let name = name.trim();
    let leaves = Path::new(file)
        .components()
        .any(|part| !matches!(part, Component::Normal(_) | Component::CurDir));
    if leaves {
        return Err(format!(
            "{file} is not a path below a directory of the spec"
        ));
    }
    let path = spec
        .ancestors()
        .skip(1)
        .map(|directory| directory.join(file))
        .find(|path| path.is_file())
        .ok_or_else(|| format!("no file {file} next to the spec or above it"))?;
    let source = fs::read_to_string(&path).map_err(|_| format!("{file} is not text"))?;
    let function = formal_code::read(file, &source, name).map_err(|unread| match unread {
        formal_code::Unread::Language => format!("formal has no grammar for {file}"),
        formal_code::Unread::Name => format!("{file} defines no function {name}"),
    })?;
    Ok(Code {
        digest: sha256_hex(&source),
        path,
        name: name.to_string(),
        function,
    })
}

const SPEC_IMPORT: &str = "Spec.";

const LIBRARY_IMPORT: &str = "Formal.";

const LIBRARY_PATH: &str = "<formal>";

fn resolved_by_formal(module: &str) -> bool {
    module.starts_with(SPEC_IMPORT) || module.starts_with(LIBRARY_IMPORT)
}

const LIBRARIES: [(&str, &str); 1] = [("Temporal", include_str!("../lean/Temporal.lean"))];

fn imported_specs(path: &Path, text: &str) -> Result<Vec<(PathBuf, String)>, SpecError> {
    let root = path.parent().unwrap_or(path);
    let mut read = Vec::new();
    visit(root, path, text, &mut vec![path.to_path_buf()], &mut read)?;
    Ok(read)
}

fn qualified_definitions(blank: &str) -> Vec<String> {
    qualified(blank, definition_pattern())
}

/// Each theorem and lemma `lean_code` declares, under the name Lean gives it: the namespaces it
/// sits in, or its own name after `_root_.`.
#[must_use]
pub fn declared_theorems(lean_code: &str) -> Vec<String> {
    qualified(&blank_comments(lean_code), theorem_pattern())
}

fn qualified(blank: &str, declaration: &Regex) -> Vec<String> {
    qualified_at(blank, declaration)
        .into_iter()
        .map(|(name, _)| name)
        .collect()
}

/// Each declaration `pattern` finds in `blank`, under the name Lean gives it, with the offset of
/// the line it starts on.
fn qualified_at(blank: &str, declaration: &Regex) -> Vec<(String, usize)> {
    let mut open: Vec<String> = Vec::new();
    let mut found = Vec::new();
    let body = blank.trim_start_matches('\u{feff}');
    let mut at = blank.len() - body.len();
    for line in without_strings(&without_comments(body)).split_inclusive('\n') {
        let start = at;
        at += line.len();
        let line = line.strip_suffix('\n').unwrap_or(line);
        let line = line.strip_suffix('\r').unwrap_or(line);
        if let Some(opened) = namespace_pattern().captures(line.trim_end()) {
            open.push(opened[1].to_string());
        } else if let Some(closed) = scope_end_pattern().captures(line.trim_end()) {
            if open.last().map(String::as_str) == closed.get(1).map(|name| name.as_str()) {
                open.pop();
            }
        } else {
            for declared in declaration.captures_iter(line) {
                let name = &declared[1];
                let name = name.strip_prefix("_root_.").map_or_else(
                    || {
                        open.iter()
                            .map(String::as_str)
                            .chain([name])
                            .collect::<Vec<_>>()
                            .join(".")
                    },
                    str::to_string,
                );
                found.push((name, start));
            }
        }
    }
    found
}

fn named_declaration_pattern() -> &'static Regex {
    static PATTERN: OnceLock<Regex> = OnceLock::new();
    pattern(&PATTERN, || {
        format!(
            r"{COMMAND_START}(?:(?:private|protected|noncomputable|partial|unsafe)\s+)*(?:def|abbrev|theorem|lemma|structure|inductive|class|instance|axiom|opaque)\s+({IDENTIFIER}(?:\.{IDENTIFIER})*)"
        )
    })
}

/// Each named declaration in `text`, under the name Lean gives it, with the text it spans.
#[must_use]
pub fn named_declarations(text: &str) -> Vec<(String, &str)> {
    let blank = blank_comments(text);
    qualified_at(&blank, named_declaration_pattern())
        .into_iter()
        .map(|(name, at)| {
            let span = declaration(&blank, at).trim_end().len();
            (name, text.get(at..at + span).unwrap_or_default())
        })
        .collect()
}

fn visit(
    root: &Path,
    path: &Path,
    text: &str,
    importing: &mut Vec<PathBuf>,
    read: &mut Vec<(PathBuf, String)>,
) -> Result<(), SpecError> {
    for import in imports(text.trim_start_matches('\u{feff}')) {
        let library = import.module.strip_prefix(LIBRARY_IMPORT);
        let imported = match (library, import.module.strip_prefix(SPEC_IMPORT)) {
            (Some(name), _) => Path::new(LIBRARY_PATH).join(format!("{name}.lean")),
            (None, Some(name)) => root.join(format!("{}.lean", name.replace('.', "/"))),
            (None, None) => continue,
        };
        if read.iter().any(|(done, _)| *done == imported) {
            continue;
        }
        if let Some(name) = library {
            let Some((_, library_text)) = LIBRARIES.iter().find(|(known, _)| *known == name) else {
                let known: Vec<String> = LIBRARIES
                    .iter()
                    .map(|(known, _)| format!("`{LIBRARY_IMPORT}{known}`"))
                    .collect();
                return Err(SpecError::NoSuchLibrary {
                    spec: path.to_path_buf(),
                    import: import.module.clone(),
                    known: known.join(", "),
                });
            };
            read.push((imported, (*library_text).to_string()));
            continue;
        }
        if let Some(start) = importing.iter().position(|seen| *seen == imported) {
            let chain: Vec<String> = importing[start..]
                .iter()
                .chain(std::iter::once(&imported))
                .map(|step| step.display().to_string())
                .collect();
            return Err(SpecError::ImportCycle {
                chain: chain.join(" → "),
            });
        }
        let imported_text = fs::read_to_string(&imported).map_err(|_| SpecError::NoSuchImport {
            spec: path.to_path_buf(),
            import: import.module.clone(),
            path: imported.clone(),
        })?;
        if let Some(found) = screened(&imported_text) {
            return Err(SpecError::RunsCode {
                path: imported,
                found,
            });
        }
        importing.push(imported.clone());
        visit(root, &imported, &imported_text, importing, read)?;
        if ends_open(&imported_text) {
            return Err(SpecError::EndsOpen(imported));
        }
        importing.pop();
        read.push((imported, blank_comments(&imported_text)));
    }
    Ok(())
}

fn source(text: String, imported: &[(PathBuf, String)]) -> String {
    if imported.is_empty() {
        return text;
    }
    let files: Vec<&str> = imported
        .iter()
        .map(|(_, text)| text.as_str())
        .chain(std::iter::once(text.as_str()))
        .map(|file| file.trim_start_matches('\u{feff}'))
        .collect();
    let modules: Vec<String> = files
        .iter()
        .flat_map(|file| imports(file))
        .map(|import| import.module)
        .filter(|module| !resolved_by_formal(module))
        .collect();
    let mut lines = import_lines(modules.iter().map(String::as_str));
    lines.extend(files.iter().map(|file| blanked(file, &imports(file))));
    format!("{}\n", lines.join("\n"))
}

fn import_lines<'a>(modules: impl Iterator<Item = &'a str>) -> Vec<String> {
    let mut lines: Vec<String> = Vec::new();
    for module in modules {
        let line = format!("import {module}");
        if !lines.contains(&line) {
            lines.push(line);
        }
    }
    lines
}

fn search_of(id: &str, unfolded: &str) -> String {
    format!(
        "open FormalRefute in example : _root_.{id} := by unfold {unfolded}; \
         plausible (config := {{ randomSeed := some {SEED} }})"
    )
}

fn evaluation_of(function: &str) -> String {
    format!(
        "open FormalCompare in\n#eval IO.println (\"{COMPARE_MARK} {function} \" ++ \
         (Lean.toJson ((_root_.{function}.formal_drawn).map fun input => (input, _root_.{function} input))).compress)"
    )
}

fn target(compared: &Compared) -> String {
    match &compared.read {
        Ok(code) => format!("{} {}", code.path.display(), code.name),
        Err(_) => compared
            .code
            .split_whitespace()
            .collect::<Vec<_>>()
            .join(" "),
    }
}

fn blanked(code: &str, imports: &[Import]) -> String {
    let mut kept = String::with_capacity(code.len());
    let mut from = 0;
    for import in imports {
        kept.push_str(&code[from..import.start]);
        kept.extend(
            code[import.start..import.end]
                .chars()
                .map(|c| if c == '\n' { '\n' } else { ' ' }),
        );
        from = import.end;
    }
    kept.push_str(&code[from..]);
    kept
}

impl LeanSpec {
    /// Read the spec at an absolute path.
    ///
    /// # Errors
    ///
    /// [`SpecError`] when the path is relative or names nothing, or when the
    /// spec can run code, opens no namespace or more than one, states no
    /// property, or states one that formal cannot register.
    pub fn load(path: &str) -> Result<Self, SpecError> {
        let path = expanduser(path);
        require_absolute(&path, "spec")?;
        let text = fs::read_to_string(&path).map_err(|_| SpecError::NoSuchFile(path.clone()))?;
        Self::parse(&path, &text)
    }

    fn parse(path: &Path, text: &str) -> Result<Self, SpecError> {
        if let Some(found) = screened(text) {
            return Err(SpecError::RunsCode {
                path: path.to_path_buf(),
                found,
            });
        }
        let blank = blank_comments(text);
        if ends_open(text) {
            return Err(SpecError::EndsOpen(path.to_path_buf()));
        }
        let code = without_comments(blank.trim_start_matches('\u{feff}'));
        let masked = without_strings(&code);
        let Scopes {
            namespaces,
            blocks,
            closing,
        } = scopes(&masked);

        let stated = stated_properties(path, &masked, &code, &blocks)?;
        let namespace = only_namespace(path, namespaces)?;
        let mut properties: Vec<String> = stated
            .iter()
            .map(|(name, _)| format!("{namespace}.{name}"))
            .collect();
        let defined = definitions(&masked, &blocks);
        let mut machine = machine(&masked, &code, &blocks, &defined, &namespace, &stated);
        if let Some(machine) = machine.as_mut() {
            machine.states = declared_states(path, &masked, &blocks)?;
        }
        let running = machine.as_ref().filter(|machine| machine.runs());
        let always: Vec<String> = running
            .iter()
            .flat_map(|machine| &machine.invariants)
            .map(|invariant| format!("{namespace}.{invariant}.{ALWAYS}"))
            .collect();
        if running.is_some() && defined.contains_key("run") {
            return Err(SpecError::MachineRun(path.to_path_buf()));
        }
        properties.extend(always.iter().cloned());
        if properties.is_empty() {
            return Err(SpecError::NoLeanProperties(path.to_path_buf()));
        }
        let compared = compared_functions(path, text, &namespace, &defined, running)?;
        let sampled = sampled_types(&defined);
        let imported = imported_specs(path, &blank)?;
        let parts: Vec<(PathBuf, String)> = imported
            .iter()
            .cloned()
            .chain(std::iter::once((path.to_path_buf(), blank.clone())))
            .collect();
        let tail = running
            .map(|machine| format!("\n{}\n", machine.definitions(&namespace)))
            .unwrap_or_default();
        let source = source(blank, &imported) + &tail;
        let mut definitions: Vec<String> = defined
            .iter()
            .filter(|(_, inside)| **inside)
            .map(|(name, _)| format!("{namespace}.{name}"))
            .collect();
        if running.is_some() {
            definitions.push(format!("{namespace}.run"));
        }
        definitions.extend(always);
        definitions.extend(
            imported
                .iter()
                .filter(|(imported, _)| !imported.starts_with(LIBRARY_PATH))
                .flat_map(|(_, text)| qualified_definitions(text)),
        );
        definitions.sort();
        let files = std::iter::once(path.to_path_buf())
            .chain(
                imported
                    .iter()
                    .map(|(imported, _)| imported.clone())
                    .filter(|imported| !imported.starts_with(LIBRARY_PATH)),
            )
            .collect();
        Ok(Self {
            files,
            source,
            namespace,
            properties,
            compared,
            sampled,
            machine,
            definitions,
            closing,
            parts,
            tail,
            ranges: BTreeMap::new(),
            unbounded: BTreeSet::new(),
            bare: false,
        })
    }

    /// The properties as a session holds them.
    #[must_use]
    pub fn property_specs(&self) -> Vec<PropertySpec> {
        self.properties
            .iter()
            .map(|id| PropertySpec {
                id: id.clone(),
                kind: "spec".to_string(),
                ..PropertySpec::default()
            })
            .collect()
    }

    /// What a tactic chain runs first on a property: it unfolds the property and the
    /// spec's definitions, then introduces the variables.
    #[must_use]
    pub fn opening(&self) -> String {
        format!(
            "(try set_option linter.unusedSimpArgs false in simp only [{}]) <;> intros <;> ",
            self.definitions.join(", ")
        )
    }

    /// What a cache key digests of the spec: its source without plain comments, trailing
    /// spaces or blank lines, so that an edit Lean cannot see moves no key.
    #[must_use]
    pub fn key_source(&self) -> String {
        key_text(&self.source)
    }

    /// The cache key of `text`, something formal learned about `what` from the whole spec.
    #[must_use]
    pub fn whole_key(&self, what: &str, text: &str) -> String {
        lean_spec_attempt_key(&self.key_source(), what, &key_text(text))
    }

    /// The cache key of `attempt`, a proof formal's own tactics wrote for a property.
    #[must_use]
    pub fn attempt_key(&self, id: &str, attempt: &str) -> String {
        lean_spec_attempt_key(&self.key_source_of(id, attempt), id, &key_text(attempt))
    }

    /// The key under which the cache keeps that the proof files `texts` gave a proof of `id`.
    #[must_use]
    pub fn files_key(&self, id: &str, texts: &[&str]) -> String {
        let keys: Vec<String> = texts
            .iter()
            .map(|text| self.attempt_key(id, text))
            .collect();
        sha256_hex(&format!("proof-files\n{}", keys.join("\n")))
    }

    /// What the key of `id` digests when `proof` proves it: [`LeanSpec::key_source`] without
    /// the declaration of each other property that neither the spec nor `proof` names. Lean
    /// says where each declaration ends under the imports of the spec and of `proof`
    /// ([`LeanSpec::add_ranges`]), and without that answer the key covers the whole spec. A name
    /// reaches a declaration only through its text, because the screen refuses a macro or an
    /// elaborator in a spec and a proof.
    fn key_source_of(&self, id: &str, proof: &str) -> String {
        let widening = self.widening(proof);
        let Some(ranges) = self.ranges.get(&widening) else {
            return self.key_source();
        };
        let mut source = String::with_capacity(self.source.len());
        let mut from = 0;
        for cut in ranges
            .iter()
            .filter(|cut| cut.id != id && !proof.contains(&cut.word))
        {
            source.push_str(&self.source[from..cut.start]);
            source.push_str(&cut.head);
            from = cut.end;
        }
        source.push_str(&self.source[from..]);
        key_text(&source)
    }

    /// The modules `proof` imports that the spec does not, in name order.
    fn widening(&self, proof: &str) -> Vec<String> {
        let spec_imports = imports(&self.source);
        let mut modules: Vec<String> = imports(proof)
            .into_iter()
            .map(|import| import.module)
            .filter(|module| !resolved_by_formal(module))
            .filter(|module| spec_imports.iter().all(|known| known.module != *module))
            .collect();
        modules.sort();
        modules.dedup();
        modules
    }

    /// The file that prints, for each declaration of the spec whose type is `Prop`, its text
    /// as Lean read it, under the imports of the spec and of `proof`.
    #[must_use]
    pub fn ranges(&self, proof: &str) -> String {
        let spec = self.source.trim_start_matches('\u{feff}');
        let spec_imports = imports(spec);
        let widening = self.widening(proof);
        let mut lines = import_lines(
            spec_imports
                .iter()
                .map(|import| import.module.as_str())
                .filter(|module| !resolved_by_formal(module))
                .chain(widening.iter().map(String::as_str)),
        );
        lines.extend(blanked(spec, &spec_imports).split('\n').map(str::to_string));
        lines.extend(self.closing.iter().cloned());
        lines.push(RANGES_COMMAND.to_string());
        format!("{}\n", lines.join("\n"))
    }

    /// The cache key of what [`LeanSpec::ranges`] prints, which covers the whole spec.
    #[must_use]
    pub fn ranges_key(&self, proof: &str) -> String {
        lean_spec_attempt_key(
            &self.key_source(),
            RANGE_MARK,
            &key_text(&self.ranges(proof)),
        )
    }

    /// Whether a key under the imports of `proof` needs the ranges Lean gives there: the spec
    /// holds none yet, and it has another property a key could leave out.
    #[must_use]
    pub fn needs_ranges(&self, proof: &str) -> bool {
        self.properties.len() > 1 && !self.ranges.contains_key(&self.widening(proof))
    }

    /// Keep what Lean printed for [`LeanSpec::ranges`] of `proof`, so that the key of each
    /// property under the imports of `proof` leaves out the others it does not name.
    pub fn add_ranges(&mut self, proof: &str, printed: &[&str]) {
        let prefix = format!("{}.", self.namespace);
        let mut cuts: Vec<Cut> = Vec::new();
        for range in printed
            .iter()
            .filter_map(|line| line.strip_prefix(RANGE_MARK)?.strip_prefix(' '))
            .filter_map(|json| serde_json::from_str::<Range>(json).ok())
        {
            let Some(name) = range.name.strip_prefix(&prefix) else {
                continue;
            };
            let word = name.rsplit('.').next().unwrap_or(name);
            let text = range.text.as_str();
            let runs = text
                .split(|c: char| !(c.is_alphanumeric() || c == '_'))
                .any(|token| ["by", "do", "decreasing_by"].contains(&token));
            let head = format!("def {name}");
            let found: Vec<usize> = self.source.match_indices(text).map(|(at, _)| at).collect();
            let alone = self.properties.contains(&range.name)
                && text.starts_with(&head)
                && !runs
                && found.len() == 1
                && !self.source.replacen(text, "", 1).contains(word);
            if alone {
                cuts.push(Cut {
                    word: word.to_string(),
                    start: found[0],
                    end: found[0] + text.len(),
                    head,
                    id: range.name,
                });
            }
        }
        cuts.sort_by_key(|cut| cut.start);
        let mut end = 0;
        cuts.retain(|cut| {
            let apart = cut.start >= end;
            end = end.max(cut.end);
            apart
        });
        self.ranges.insert(self.widening(proof), cuts);
    }

    /// Where the proof of a property lives under `root`: `<root>/<Namespace>/<name>.lean`.
    #[must_use]
    pub fn proof_path(&self, root: &Path, id: &str) -> PathBuf {
        let name = id
            .strip_prefix(&format!("{}.", self.namespace))
            .unwrap_or(id);
        root.join(&self.namespace).join(format!("{name}.lean"))
    }

    /// The cache key of a property. It covers the whole spec but the bodies of the other
    /// properties nothing in the spec names.
    #[must_use]
    pub fn key(&self, id: &str) -> String {
        self.proved_key(id, "")
    }

    /// The key under which `proof` holds `id`: [`LeanSpec::key`], with the body of each
    /// property `proof` names. It is the key when `proof` names none.
    #[must_use]
    pub fn proved_key(&self, id: &str, proof: &str) -> String {
        lean_spec_key(&self.key_source_of(id, proof), id)
    }

    /// The cache key of the spec's answers for a compared function.
    #[must_use]
    pub fn answers_key(&self, function: &str) -> String {
        let replay = self.replay_lines(function);
        let walk = (!replay.is_empty()).then_some(WALK_SOURCE.to_string());
        let command = std::iter::once(self.evaluation_line(function))
            .chain(walk)
            .chain(replay)
            .chain(std::iter::once(self.drawn_line(function)))
            .chain(std::iter::once(self.separate_line(function)))
            .collect::<Vec<_>>()
            .join("\n");
        let mut helpers = format!("{}\n{MUTATE_SOURCE}", COMPARE_HELPERS.join("\n"));
        if self.has_valid(function) {
            helpers = format!("{helpers}\n{NUMERAL_HELPERS}");
        }
        let source = self.key_source();
        for helper in type_helpers(&source) {
            helpers = format!("{helpers}\n{helper}");
        }
        lean_spec_answers_key(&source, &helpers, &command)
    }

    /// The cache key of a match of `function` with its code on `inputs`, when formal read the
    /// code.
    #[must_use]
    pub fn match_key(&self, function: &str, inputs: &[serde_json::Value]) -> Option<String> {
        let compared = self
            .compared
            .iter()
            .find(|compared| compared.function == function)?;
        let code = compared.read.as_ref().ok()?;
        Some(lean_spec_match_key(
            &self.answers_key(function),
            &code.digest,
            &serde_json::Value::from(inputs).to_string(),
        ))
    }

    fn drawn_line(&self, function: &str) -> String {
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

    fn evaluation_line(&self, function: &str) -> String {
        if !self.has_valid(function) || !self.replay_lines(function).is_empty() {
            return evaluation_of(function);
        }
        format!(
            "open FormalCompare in\n#eval do\n  \
             let drawn := FormalDraw.inputs _root_.{function}.inputs {DRAWS}{}\n  \
             let (kept, refused) := drawn.partition fun input => decide (_root_.{function}.valid input)\n  \
             IO.println (\"{REFUSED_MARK} {function} \" ++ \
             (Lean.toJson (refused.length, drawn.length, FormalDraw.sample {REFUSED} refused)).compress)\n  \
             IO.println (\"{COMPARE_MARK} {function} \" ++ \
             (Lean.toJson (kept.map fun input => (input, _root_.{function} input))).compress)",
            self.seeds(function)
        )
    }

    fn code_of(&self, function: &str) -> Option<&formal_code::Function> {
        self.compared
            .iter()
            .find(|compared| compared.function == function)
            .and_then(|compared| compared.read.as_ref().ok())
            .map(|code| &code.function)
    }

    fn seeds(&self, function: &str) -> String {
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

    fn draws_bounds(&self, function: &str) -> bool {
        self.has_valid(function) && !self.unbounded.contains(function)
    }

    fn has_valid(&self, function: &str) -> bool {
        self.definitions.contains(&format!("{function}.valid"))
    }

    /// Advice on the code of each compared function: why formal could not read it, each
    /// function of the same file it names that no spec function is compared with, and the
    /// fixed-width integer types it names when the spec defines no `<name>.valid` for it. A
    /// function whose `<name>.valid` seeded no input gets advice that says so, and so does one
    /// whose inputs in `evaluated` reach no bound of those types.
    #[must_use]
    pub fn code_advice(&self, evaluated: &[Evaluated]) -> Vec<Advice> {
        let mutable = self.mutable();
        let mut advice = Vec::new();
        for compared in &self.compared {
            if self.unbounded.contains(&compared.function) {
                advice.push(Advice {
                    subject: compared.function.clone(),
                    said: format!(
                        "no input drawn at the bounds of {}.valid: Lean could not evaluate it \
                         there",
                        formal_code::bare(&compared.function)
                    ),
                });
            }
            match &compared.read {
                Err(why) => advice.push(Advice {
                    subject: compared.function.clone(),
                    said: format!("code not read: {why}"),
                }),
                Ok(code) => {
                    for used in &code.function.uses {
                        let modelled = self.compared.iter().any(|other| {
                            other.read.as_ref().is_ok_and(|other| {
                                other.path == code.path && formal_code::bare(&other.name) == used
                            })
                        });
                        if !modelled {
                            advice.push(Advice {
                                subject: compared.function.clone(),
                                said: format!(
                                    "code uses {used} from the same file, which no spec \
                                     function is compared with"
                                ),
                            });
                        }
                    }
                    if !code.function.integers.is_empty()
                        && !self.has_valid(&compared.function)
                        && mutable.contains(&compared.function.as_str())
                    {
                        advice.push(Advice {
                            subject: compared.function.clone(),
                            said: format!(
                                "code names {}: define {}.valid with the inputs the model holds \
                                 for, and formal draws integer inputs at its bounds",
                                code.function.integers.join(", "),
                                formal_code::bare(&compared.function)
                            ),
                        });
                    }
                    let short = self.draws_bounds(&compared.function)
                        && evaluated.iter().any(|evaluated| {
                            let numbers: Vec<String> =
                                evaluated.inputs.iter().flat_map(integers_in).collect();
                            evaluated.function == compared.function
                                && !numbers.is_empty()
                                && !reaches_a_bound(&code.function.integers, &numbers)
                        });
                    if short && !code.function.integers.is_empty() {
                        advice.push(Advice {
                            subject: compared.function.clone(),
                            said: format!(
                                "code names {}, and no input reaches a bound of it",
                                code.function.integers.join(", ")
                            ),
                        });
                    }
                }
            }
        }
        advice
    }

    fn valid_filter(&self, function: &str) -> String {
        if self.has_valid(function) {
            format!(" |>.filter fun input => decide (_root_.{function}.valid input)")
        } else {
            String::new()
        }
    }

    fn separate_line(&self, function: &str) -> String {
        format!(
            "#formal_separate {function} (fun _ => FormalDraw.inputs [] {POOL} {POOL}{})",
            self.valid_filter(function)
        )
    }

    /// The file that searches, for each of `functions`, an input that tells apart each change
    /// the drawn inputs give the function's answers. Each function prints one line:
    /// [`SEPARATE_MARK`], the function, and what [`read_separation`] reads.
    #[must_use]
    pub fn separation(&self, functions: &[&str]) -> String {
        let mut lines = self.compare_prelude(Some(MUTATION_IMPORT));
        for function in functions {
            lines.push(self.drawn_line(function));
            lines.push(self.separate_line(function));
        }
        format!("{}\n", lines.join("\n"))
    }

    fn replay_lines(&self, function: &str) -> Vec<String> {
        let namespace = &self.namespace;
        let Some((machine, actions)) = self
            .explored()
            .filter(|(machine, _)| machine.runs() && function == format!("{namespace}.run"))
        else {
            return Vec::new();
        };
        let mut lines = self.deriving(
            Some(machine),
            &["BEq", "Hashable", "Lean.ToJson"],
            "open FormalCompare in ",
        );
        lines.push(format!(
            "def _root_.{namespace}.run.inputs := FormalBounded.traces {namespace}.init {namespace}.step {} {} {STATE_BUDGET}",
            actions.expression(),
            machine.depth
        ));
        lines
    }

    /// The file that prints the inputs of each function in `functions`, and the spec's answers.
    ///
    /// Each function prints one line: [`COMPARE_MARK`], the function, and a JSON
    /// list of `[input, answer]` pairs.
    #[must_use]
    pub fn evaluation(&self, functions: &[&str]) -> String {
        let replay: Vec<String> = functions
            .iter()
            .flat_map(|function| self.replay_lines(function))
            .collect();
        let extra = (!replay.is_empty()).then_some(EXPLORATION_IMPORT);
        let mut lines = self.compare_prelude(extra);
        lines.extend(replay);
        lines.extend(functions.iter().map(|function| self.drawn_line(function)));
        lines.extend(
            functions
                .iter()
                .map(|function| self.evaluation_line(function)),
        );
        format!("{}\n", lines.join("\n"))
    }

    fn compare_prelude(&self, extra: Option<&str>) -> Vec<String> {
        let spec = self.source.trim_start_matches('\u{feff}');
        let spec_imports = imports(spec);
        let mut lines = import_lines(
            [EVALUATION_IMPORT, DRAW_IMPORT]
                .into_iter()
                .chain(extra)
                .chain(spec_imports.iter().map(|import| import.module.as_str())),
        );
        lines.push(blanked(spec, &spec_imports));
        lines.extend(COMPARE_HELPERS.map(str::to_string));
        lines.extend(
            type_helpers(&self.key_source())
                .into_iter()
                .map(str::to_string),
        );
        if self
            .definitions
            .iter()
            .any(|name| formal_code::bare(name) == "valid")
        {
            lines.push(NUMERAL_HELPERS.to_string());
        }
        lines
    }

    /// The spec of this model and `other`, with a property for each function of this model that
    /// a function of `other` compares with the same code: the two answer the same on every input.
    ///
    /// # Errors
    ///
    /// [`SpecError`] when `other` opens this spec's namespace, reads one of its files, or compares
    /// no function with the code of one of this spec.
    pub fn second(&self, other: &LeanSpec) -> Result<Second, SpecError> {
        if other.namespace == self.namespace {
            return Err(SpecError::SameNamespace {
                first: self.files[0].clone(),
                second: other.files[0].clone(),
                namespace: self.namespace.clone(),
            });
        }
        let mutable = self.mutable();
        let mut properties = Vec::new();
        let pairs: Vec<Pair> = self
            .compared
            .iter()
            .filter(|first| mutable.contains(&first.function.as_str()))
            .filter_map(|first| {
                let second = other
                    .compared
                    .iter()
                    .find(|second| target(second) == target(first))?;
                let name = first
                    .function
                    .strip_prefix(&format!("{}.", self.namespace))
                    .unwrap_or(&first.function);
                let valid = if self.has_valid(&first.function) {
                    format!("_root_.{}.valid x → ", first.function)
                } else {
                    String::new()
                };
                properties.push(format!(
                    "example : type_of% _root_.{} = type_of% _root_.{} := rfl\n\
                     def {SECOND_NAMESPACE}.{name} : Prop := ∀ x, {valid}_root_.{} x = _root_.{} x",
                    first.function, second.function, first.function, second.function
                ));
                Some(Pair {
                    first: first.function.clone(),
                    second: second.function.clone(),
                    id: format!("{SECOND_NAMESPACE}.{name}"),
                })
            })
            .collect();
        if pairs.is_empty() {
            return Err(SpecError::NoPairs {
                first: self.files[0].clone(),
                second: other.files[0].clone(),
            });
        }
        let source = self.joint_source(other, properties);
        let mut definitions: Vec<String> = self
            .definitions
            .iter()
            .chain(&other.definitions)
            .cloned()
            .chain(pairs.iter().map(|pair| pair.id.clone()))
            .collect();
        definitions.sort();
        definitions.dedup();
        let mut sampled: Vec<String> = self.sampled.iter().chain(&other.sampled).cloned().collect();
        sampled.sort();
        sampled.dedup();
        Ok(Second {
            spec: LeanSpec {
                files: self.files.iter().chain(&other.files).cloned().collect(),
                source,
                namespace: SECOND_NAMESPACE.to_string(),
                properties: pairs.iter().map(|pair| pair.id.clone()).collect(),
                compared: Vec::new(),
                sampled,
                machine: None,
                definitions,
                closing: Vec::new(),
                parts: Vec::new(),
                tail: String::new(),
                ranges: BTreeMap::new(),
                unbounded: BTreeSet::new(),
                bare: false,
            },
            pairs,
        })
    }

    fn joint_source(&self, other: &LeanSpec, properties: Vec<String>) -> String {
        let mut read: Vec<&PathBuf> = Vec::new();
        let mut texts: Vec<String> = Vec::new();
        for spec in [self, other] {
            for (path, text) in &spec.parts {
                if read.contains(&path) {
                    continue;
                }
                read.push(path);
                let text = text.trim_start_matches('\u{feff}');
                texts.push(blanked(text, &imports(text)));
                if *path == spec.files[0] {
                    texts.extend(spec.closing.iter().cloned());
                }
            }
        }
        let modules: Vec<String> = [self, other]
            .iter()
            .flat_map(|spec| &spec.parts)
            .flat_map(|(_, text)| imports(text.trim_start_matches('\u{feff}')))
            .map(|import| import.module)
            .filter(|module| !resolved_by_formal(module))
            .collect();
        let mut lines = import_lines(modules.iter().map(String::as_str));
        lines.extend(texts);
        lines.push(self.tail.clone());
        lines.push(other.tail.clone());
        lines.extend(properties);
        format!("{}\n", lines.join("\n"))
    }

    /// The file that runs both functions of each of `pairs` on the inputs this model draws for
    /// the first and on [`POOL`] more, and prints what [`read_apart`] reads. Each pair prints one
    /// line.
    #[must_use]
    pub fn apart(&self, second: &Second, pairs: &[&Pair]) -> String {
        let mut lines = second.spec.compare_prelude(None);
        lines.push(APART_HELPERS.to_string());
        for pair in pairs {
            lines.push(self.drawn_line(&pair.first));
            lines.push(format!(
                "open FormalCompare in\n#eval IO.println (\"{APART_MARK} {} \" ++ \
                 (FormalDraw.apart _root_.{} _root_.{} _root_.{}.formal_drawn \
                 (fun _ => FormalDraw.inputs [] {POOL} {POOL}{})).compress)",
                pair.first,
                pair.first,
                pair.second,
                pair.first,
                self.valid_filter(&pair.first)
            ));
        }
        format!("{}\n", lines.join("\n"))
    }

    /// The compared functions formal can change: each one but the machine's `run`.
    #[must_use]
    pub fn mutable(&self) -> Vec<&str> {
        let run = format!("{}.run", self.namespace);
        self.compared
            .iter()
            .map(|compared| compared.function.as_str())
            .filter(|function| *function != run)
            .collect()
    }

    /// The file that changes one operation or numeral of each of `functions` at a time and
    /// says whether each change keeps the function's answers on its inputs, then prints the lints of each.
    #[must_use]
    pub fn mutation(&self, functions: &[&str]) -> String {
        let mut lines = self.compare_prelude(Some(MUTATION_IMPORT));
        lines.extend(functions.iter().map(|function| self.drawn_line(function)));
        lines.extend(
            functions
                .iter()
                .map(|function| format!("#formal_mutate {function}")),
        );
        format!("{}\n", lines.join("\n"))
    }

    /// The property `id` with the mutant at `position` of a weak search in place of its function.
    #[must_use]
    pub fn weak_id(id: &str, position: usize) -> String {
        format!("{id}.formal_weak_{position}")
    }

    /// The file that searches each property of `ids` that is not an invariant again, with each
    /// function of `mutants` replaced by the mutant of that index.
    ///
    /// Each search is for [`LeanSpec::weak_id`]. A property that does not name the function
    /// gets no definition, so Lean answers its line with an error.
    #[must_use]
    pub fn weak_search(&self, mutants: &[(&str, u32)], ids: &[&str]) -> Search {
        let ids: Vec<&str> = ids
            .iter()
            .copied()
            .filter(|id| self.invariant_of(id).is_none())
            .collect();
        let mut lines = self.search_prelude(&[MUTATION_IMPORT]);
        let mut searched = Vec::new();
        for (position, (function, index)) in mutants.iter().enumerate() {
            lines.push(format!(
                "#formal_weak {function} {index} {position} {}",
                ids.join(" ")
            ));
            for id in &ids {
                let weak = Self::weak_id(id, position);
                let line = search_of(&weak, &format!("_root_.{weak}"));
                lines.extend([
                    COUNTED.to_string(),
                    format!("#formal_direct {function} {id} {line}"),
                ]);
                searched.push((weak, u32::try_from(lines.len()).unwrap_or(u32::MAX)));
            }
        }
        Search {
            lean_code: format!("{}\n", lines.join("\n")),
            lines: searched,
        }
    }

    /// Whether a trace can be checked against the spec: it defines `init`, a computable `step`
    /// and a named action type.
    #[must_use]
    pub fn traceable(&self) -> bool {
        self.machine
            .as_ref()
            .is_some_and(|machine| machine.init && machine.computable && machine.action.is_some())
    }

    fn trace_lines(&self) -> Vec<String> {
        self.deriving(
            self.machine.as_ref(),
            &["Lean.ToJson", "Lean.FromJson", "DecidableEq", "Hashable"],
            "open FormalCompare FormalTrace in\n#formal_try ",
        )
    }

    /// The actions formal tries for a step of a trace that names none, as a Lean list: every
    /// constructor of the action type when none takes an argument, or the spec's samples.
    #[must_use]
    pub fn known_actions(&self) -> Option<&str> {
        Some(self.machine.as_ref()?.actions.as_ref()?.list())
    }

    fn trace_of(&self, trace: &Recorded) -> String {
        let namespace = &self.namespace;
        format!(
            "open FormalCompare FormalTrace in\n#eval FormalTrace.report (α := {}) (formal_view% {namespace}.init) (formal_keep% {namespace}.init) (formal_equal% {namespace}.init) {} {TRACE_BUDGET} {namespace}.init {namespace}.step {} {}",
            self.action().unwrap_or_default(),
            self.known_actions().filter(|_| trace.hides).unwrap_or("[]"),
            serde_json::Value::String(trace.actions.clone()),
            serde_json::Value::String(trace.states.clone())
        )
    }

    /// The cache key of the states the spec reaches along the actions of `trace`.
    #[must_use]
    pub fn trace_key(&self, trace: &Recorded) -> String {
        let helpers = [ENCODING, TRACE_SOURCE]
            .into_iter()
            .map(String::from)
            .chain(self.trace_lines())
            .collect::<Vec<_>>()
            .join("\n");
        lean_spec_answers_key(&self.key_source(), &helpers, &self.trace_of(trace))
    }

    /// The file that runs `step` from `init` along the actions of each trace, and prints the
    /// states it reaches.
    #[must_use]
    pub fn trace_check(&self, traces: &[&Recorded]) -> String {
        let spec = self.source.trim_start_matches('\u{feff}');
        let spec_imports = imports(spec);
        let mut lines = import_lines(
            [EVALUATION_IMPORT, TRACE_IMPORT]
                .into_iter()
                .chain(spec_imports.iter().map(|import| import.module.as_str())),
        );
        lines.push(blanked(spec, &spec_imports));
        lines.push(ENCODING.to_string());
        lines.extend(self.trace_lines());
        lines.extend(traces.iter().map(|trace| self.trace_of(trace)));
        format!("{}\n", lines.join("\n"))
    }

    /// The cache key of the search for a counterexample to the property `id`.
    #[must_use]
    pub fn search_key(&self, id: &str) -> String {
        self.line_key(&self.search_line(id))
    }

    /// The cache key of the search for a counterexample to a goal a failed proof leaves.
    #[must_use]
    pub fn goal_key(&self, goal: &str) -> String {
        self.line_key(&self.goal_line(goal))
    }

    fn line_key(&self, line: &str) -> String {
        let helpers = [BOUNDS, SEARCH_HELPERS]
            .into_iter()
            .map(ToString::to_string)
            .chain(self.derived(""))
            .chain([AID_SOURCE.to_string(), SEARCHABLE.to_string()])
            .chain(self.folded().map(|fold| format!("{TRACE_SOURCE}\n{fold}")))
            .collect::<Vec<_>>()
            .join("\n");
        lean_spec_search_key(&self.key_source(), &helpers, line)
    }

    /// The file that checks `proof` against the property `id` and prints each coercion and
    /// numeral with its type, so that a goal the proof leaves reads back as the same goal.
    #[must_use]
    pub fn typed_goals(&self, id: &str, proof: &str) -> String {
        let composed = self.compose(id, proof);
        let mut lines: Vec<&str> = composed.lean_code.split('\n').collect();
        let at = usize::try_from(composed.offset)
            .unwrap_or(usize::MAX)
            .min(lines.len());
        lines.splice(at..at, TYPED_GOALS);
        lines.join("\n")
    }

    fn goal_line(&self, goal: &str) -> String {
        format!(
            "set_option autoImplicit false in open FormalRefute in open {} in example : {goal} := by \
             plausible (config := {{ randomSeed := some {SEED} }})",
            self.namespace
        )
    }

    fn search_line(&self, id: &str) -> String {
        match self.invariant_of(id) {
            Some(invariant) => search_of(
                id,
                &format!("_root_.{id} _root_.{}.{invariant}", self.namespace),
            ),
            None => search_of(id, &format!("_root_.{id}")),
        }
    }

    fn deriving(&self, machine: Option<&Machine>, classes: &[&str], scope: &str) -> Vec<String> {
        machine.map_or_else(Vec::new, |machine| {
            deriving(
                &machine.types,
                &machine.derived,
                classes,
                scope,
                &self.namespace,
            )
        })
    }

    /// Equality of the machine's types that the kernel can compute. The one Lean derives for a
    /// structure rewrites along the equality of each field, and the kernel stops there when the
    /// field is a function. So a structure compares its fields instead, when Lean can compare each
    /// one on its own.
    fn kernel_equality(&self, machine: &Machine) -> Vec<String> {
        let mut lines = vec![DECIDED_ROWS.to_string()];
        lines.extend(self.listed_values());
        lines.extend(self.deriving(Some(machine), &["DecidableEq"], ""));
        lines.extend(machine.structures.iter().map(|declared| {
            let path = format!("{}.{declared}", self.namespace);
            format!(
                "instance : DecidableEq {path} := by\n  \
                 first\n  \
                 | exact fun a b => match a, b with\n    \
                 | .mk .., .mk .. => @decidable_of_iff _ _ (Iff.of_eq ({path}.mk.injEq ..)).symm inferInstance\n  \
                 | exact inferInstance"
            )
        }));
        lines
    }

    fn derived(&self, scope: &str) -> Vec<String> {
        self.deriving(
            self.machine.as_ref().filter(|machine| machine.runs()),
            &["Repr", "Plausible.Shrinkable", "Plausible.Arbitrary"],
            scope,
        )
    }

    fn exploration_of(
        &self,
        machine: &Machine,
        actions: &Actions,
        invariant: &str,
        budget: &str,
        native: bool,
    ) -> String {
        let namespace = &self.namespace;
        let depth = &machine.depth;
        let (instance, decided) = self.decision(invariant);
        let id = format!("{namespace}.{invariant}.{ALWAYS}");
        let (progress, runs, steps) = if native {
            (
                format!("(some \"{EXPLORATION_MARK} {id}\")"),
                format!("({RANDOM_STEPS} / ({RUN_LENGTH} * {depth}))"),
                format!("({RUN_LENGTH} * {depth})"),
            )
        } else {
            ("none".to_string(), "0".to_string(), "0".to_string())
        };
        format!(
            "{instance}\n\
             #eval IO.println (FormalBounded.report \"{EXPLORATION_MARK}\" \"{id}\" \
             (FormalBounded.explore {namespace}.init {namespace}.step {} {decided} {depth} {budget} {progress} \
             {runs} {steps}))",
            actions.expression()
        )
    }

    fn decided(&self, predicate: &Predicate) -> (Option<String>, String) {
        match predicate {
            Predicate::Term(term) => (None, format!("(fun formal_s => decide ({term} formal_s))")),
            Predicate::Named(name) => {
                let (instance, decided) = self.decision(name);
                (Some(instance), decided)
            }
        }
    }

    fn reach_of(
        &self,
        machine: &Machine,
        actions: &Actions,
        id: &str,
        goal: &Predicate,
        budget: &str,
    ) -> String {
        let namespace = &self.namespace;
        let (instance, decided) = self.decided(goal);
        let meant = goal.meant(namespace);
        let every = matches!(actions, Actions::Constructors(_));
        format!(
            "{}\nnamespace {namespace}\n#eval IO.println (FormalReach.report \"{EXPLORATION_MARK}\" \"{id}\" \
             (FormalReach.search (rfl : _root_.{id} = Temporal.reachable _root_.{namespace}.init _root_.{namespace}.step {meant}) \
             {namespace}.init {namespace}.step {} {every} {decided} {} {budget}))\nend {namespace}",
            instance.unwrap_or_default(),
            actions.expression(),
            machine.depth
        )
    }

    fn idle_of(&self, machine: &Machine, actions: &Actions, budget: &str) -> String {
        let namespace = &self.namespace;
        format!(
            "#eval IO.println (FormalReach.reportIdle \"{EXPLORATION_MARK}\" \"{namespace}.{IDLE}\" \
             (FormalReach.idle {namespace}.init {namespace}.step {} {} {budget}))",
            actions.expression(),
            machine.depth
        )
    }

    fn named<'a>(&self, id: &'a str) -> Option<&'a str> {
        id.strip_prefix(&format!("{}.", self.namespace))
    }

    fn reachable_of(&self, id: &str) -> Option<&Predicate> {
        let name = self.named(id)?;
        self.machine
            .as_ref()?
            .reachable
            .iter()
            .find(|(reachable, _)| reachable == name)
            .map(|(_, goal)| goal)
    }

    /// The proof of the reachability property `id` from `trace`.
    #[must_use]
    pub fn witness(&self, id: &str, trace: &str) -> Option<String> {
        self.reachable_of(id)?;
        if names_code(trace) {
            return None;
        }
        Some(format!(
            "theorem _root_.{id}.holds : _root_.{id} := by\n  unfold _root_.{id} Temporal.reachable\n  refine ⟨{trace}, ?_⟩\n  \
             first | rfl | decide | (({}first | rfl | decide | simp); done) | (simp [{}]; done)\n",
            self.opening(),
            self.definitions.join(", ")
        ))
    }

    /// The file that walks the machine of the liveness property `id` and prints the ranks of
    /// its states, when the walk reaches each state within [`RANKED_STATES`].
    #[must_use]
    pub fn ranking(&self, id: &str) -> Option<String> {
        let (_, actions) = self.explored()?;
        let liveness = self.liveness_of(id)?;
        let namespace = &self.namespace;
        let (mut lines, _) = self.exploration_parts(&[], "", false, Some(RANKED_ROWS));
        let mut decision = |predicate: &Predicate| {
            let (instance, decided) = self.decided(predicate);
            lines.extend(instance);
            decided
        };
        let start = liveness.start.as_ref().map_or_else(
            || "none".to_string(),
            |start| format!("(some {})", decision(start)),
        );
        let goal = decision(&liveness.goal);
        let needs: Vec<String> = liveness
            .needs
            .iter()
            .map(|need| need.term(&mut decision))
            .collect();
        lines.push(format!(
            "namespace {namespace}\n#eval IO.println (FormalRank.report \"{RANK_MARK}\" \"{id}\" \
             (FormalLasso.build [{namespace}.init] {namespace}.step {} {} {RANKED_STATES}) [{}] {start} {goal})\nend {namespace}",
            actions.complete(),
            RANKED_STATES,
            needs.join(", "),
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    /// A file that lists every state the machine reaches, and where each action leads from it.
    /// It lists none when the walk stops past [`RANKED_STATES`] states. It also names each of
    /// `invariants` that fails in a state it reached.
    #[must_use]
    pub fn closing(&self, invariants: &[&str]) -> Option<String> {
        let (_, actions) = self.explored()?;
        let namespace = &self.namespace;
        let (mut lines, _) = self.exploration_parts(&[], "", false, Some(RANKED_ROWS));
        let mut broken = Vec::new();
        for name in invariants {
            let (instance, holds) = self.decision(name);
            lines.push(instance);
            broken.push(format!(
                "if let some i := g.states.findIdx? (fun s => !{holds} s) then\n    \
                 IO.println s!\"{RANK_MARK} {namespace} broken\\x1f{name}\\x1f{{(repr (FormalLasso.back (g.parent.map some) i).2).pretty 1000000000}}\"\n  "
            ));
        }
        lines.push(format!(
            "namespace {namespace}\n#eval\n  \
             let g := FormalLasso.build [{namespace}.init] {namespace}.step {} {} {RANKED_STATES}\n  \
             let rows := g.states.toList.zipIdx.map fun (s, i) =>\n    \
             s!\"({{(repr s).pretty 1000000000}}, {{g.edges[i]!.toList.map (·.2)}})\"\n  \
             do\n  {}IO.println (if g.complete then \"{RANK_MARK} {namespace} ranked\\x1f\" ++ \"\\x1f\".intercalate rows\n    \
             else \"{RANK_MARK} {namespace} unranked\")\nend {namespace}",
            actions.complete(),
            RANKED_STATES,
            broken.concat(),
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    /// The proof that each of `invariants` holds in every state of `reached`, which no action leaves.
    #[must_use]
    pub fn closed_proof(&self, invariants: &[&str], reached: &Ranking) -> Option<InductiveProof> {
        let (machine, actions) = self.explored()?;
        let holds = self.conjunction(invariants, "s");
        let table = self.table(
            "formal_closed",
            &format!("{} × List Nat", machine.state),
            reached,
        )?;
        let namespace = &self.namespace;
        let mut lines = vec![format!("{TABLE}\n{}", CLOSED.trim_end())];
        lines.extend(self.bounds());
        lines.extend(self.kernel_equality(machine));
        lines.extend(invariants.iter().map(|name| self.decidable(name)));
        lines.push(format!(
            "namespace {namespace}\n{table}\n\
             theorem formal_closed.formal_checked : Temporal.closed init step (fun s => {holds})\n    \
             {} formal_closed.formal_table = true := by\n  \
             decide +kernel\n\
             theorem formal_closed (actions : List _) : (fun s => {holds}) (actions.foldl step init) :=\n  \
             Temporal.always_of_closed formal_closed.formal_complete formal_closed.formal_checked actions\n\
             end {namespace}",
            actions.list(),
        ));
        lines.extend(invariants.iter().enumerate().map(|(at, name)| {
            let id = self.always(name);
            format!(
                "theorem _root_.{id}.holds : _root_.{id} := fun actions =>\n  \
                 (_root_.{namespace}.formal_closed actions){}",
                part(at, invariants.len()),
            )
        }));
        Some(InductiveProof {
            lean_code: format!("{}\n", lines.join("\n")),
            starts: Vec::new(),
            results: 0,
        })
    }

    /// The table of `listed`, whose entries have type `entry`, and the proof that the actions of the
    /// machine are complete. No entry may name code that Lean runs.
    fn table(&self, name: &str, entry: &str, listed: &Ranking) -> Option<String> {
        let (_, actions) = self.explored()?;
        if listed.entries.is_empty() || listed.entries.iter().any(|entry| names_code(entry)) {
            return None;
        }
        let entries: Vec<String> = listed
            .entries
            .iter()
            .map(|entry| format!("\n{entry}"))
            .collect();
        let order: Vec<usize> = (0..entries.len()).collect();
        Some(format!(
            "theorem {name}.formal_complete : ∀ b, b ∈ {} := {}\n\
             set_option maxRecDepth 100000 in\n\
             set_option maxHeartbeats 0 in\n\
             noncomputable def {name}.formal_table : Temporal.Table ({entry}) :=\n  {}\n\
             set_option maxHeartbeats 0 in",
            actions.list(),
            actions.proof(),
            braun(&entries, &order),
        ))
    }

    /// A proof of the liveness property `id` from the ranks of its states: each step keeps the
    /// rank, lowers it or reaches the goal, and the condition that helps the state does not let a
    /// run keep it.
    #[must_use]
    pub fn ranked_proof(&self, id: &str, ranking: &Ranking) -> Option<String> {
        let (machine, actions) = self.explored()?;
        let liveness = self.liveness_of(id)?;
        let namespace = &self.namespace;
        let name = &liveness.name;
        let list = actions.list();
        let state = &machine.state;
        let table = self.table(name, &format!("Temporal.Ranked ({state})"), ranking)?;
        let prop = |predicate: &Predicate| predicate.meant(namespace);
        let start = liveness
            .start
            .as_ref()
            .map_or_else(|| format!("(fun s => s = {namespace}.init)"), prop);
        let goal = prop(&liveness.goal);
        let mut lines = vec![format!("{TABLE}\n{}", RANKED.trim_end())];
        lines.extend(self.kernel_equality(machine));
        lines.extend(
            liveness
                .start
                .iter()
                .chain([&liveness.goal])
                .filter_map(|predicate| self.decided(predicate).0),
        );
        let needs: Vec<String> = liveness
            .needs
            .iter()
            .map(|need| {
                need.term(&mut |predicate| {
                    let (instance, decided) = self.decided(predicate);
                    lines.extend(instance);
                    decided
                })
            })
            .collect();
        let needs = needs.join(", ");
        let (each, whole) = assumption_terms(&liveness.needs);
        let eventually = if liveness.start.is_none() {
            format!("Temporal.eventually_of_leadsTo (p := {start}) rfl\n    ")
        } else {
            String::new()
        };
        lines.push(format!("namespace {namespace}"));
        if let Some(bounds) = self.bounds() {
            lines.insert(1, bounds);
            lines.extend(
                liveness.start.iter().chain([&liveness.goal]).filter_map(
                    |predicate| match predicate {
                        Predicate::Term(term) => Some(format!(
                            "instance : DecidablePred ({term} : {state} → Prop) := inferInstance"
                        )),
                        Predicate::Named(_) => None,
                    },
                ),
            );
        }
        lines.push(format!(
            "{table}\n\
             theorem {name}.formal_checked : Temporal.checked init step {start}\n    \
             {goal} [{needs}] {list} {name}.formal_table = true := by\n  \
             decide +kernel\n\
             theorem _root_.{id}.holds : _root_.{id} := by\n  \
             unfold _root_.{id}\n  \
             exact {eventually}(Temporal.leadsTo_of_checked [{needs}]\n    \
             (fun _ h => {each})\n    \
             ((Temporal.needs_possible init step [{needs}] {list} (by decide +kernel)).imp fun _ h => {whole})\n    \
             {list} {id}.formal_complete {id}.formal_table {id}.formal_checked)\n\
             end {namespace}"
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    fn decision(&self, name: &str) -> (String, String) {
        (
            self.decidable(name),
            format!("(fun s => decide ({}.{name} s))", self.namespace),
        )
    }

    fn decidable(&self, invariant: &str) -> String {
        let namespace = &self.namespace;
        format!(
            "instance : DecidablePred {namespace}.{invariant} := fun s => by unfold {namespace}.{invariant}; first | (split <;> infer_instance) | infer_instance"
        )
    }

    fn explored(&self) -> Option<(&Machine, &Actions)> {
        let machine = self.machine.as_ref()?;
        Some((machine, machine.actions.as_ref()?))
    }

    fn exploration_instances(&self) -> Vec<String> {
        let mut lines = self.listed_values();
        if !lines.is_empty() {
            lines.push(LISTED_WALK.to_string());
        }
        lines.extend(self.bounds());
        lines.extend(self.deriving(
            self.machine.as_ref(),
            &["Repr", "BEq", "Hashable", "DecidableEq"],
            "",
        ));
        lines
    }

    fn bounds(&self) -> Option<String> {
        let machine = self.machine.as_ref()?;
        (!machine.ranged.is_empty()).then(|| BOUNDS.to_string())
    }

    fn is_ranged(&self, id: &str) -> bool {
        self.machine.as_ref().is_some_and(|machine| {
            self.invariant_of(id)
                .or_else(|| self.named(id))
                .is_some_and(|name| machine.ranged.iter().any(|ranged| ranged == name))
        })
    }

    fn listed_values(&self) -> Vec<String> {
        let listed = self.machine.iter().flat_map(|machine| &machine.listed);
        let instances: Vec<String> = listed
            .map(|(declared, values)| {
                format!(
                    "instance : FormalListed.Listed {declared} := ⟨{values}, by intro k; cases k <;> first | decide | simp⟩"
                )
            })
            .collect();
        if instances.is_empty() {
            return instances;
        }
        [LISTED_HELPERS.to_string()]
            .into_iter()
            .chain(instances)
            .collect()
    }

    fn lasso_of(
        &self,
        machine: &Machine,
        actions: &Actions,
        liveness: &Liveness,
        budget: &str,
    ) -> String {
        let namespace = &self.namespace;
        let mut lines = Vec::new();
        let mut decision = |predicate: &Predicate| {
            let (instance, decided) = self.decided(predicate);
            lines.extend(instance);
            decided
        };
        let start = liveness.start.as_ref().map_or_else(
            || "none".to_string(),
            |start| format!("(some {})", decision(start)),
        );
        let goal = decision(&liveness.goal);
        let only_again: Option<Vec<&str>> = liveness
            .needs
            .iter()
            .map(|need| match need {
                Need::Again(action) => Some(action.as_str()),
                Need::Weak(_) | Need::Strong(_) => None,
            })
            .collect();
        let (search, every, fair) = if let Some(fair) = only_again {
            ("search", String::new(), fair.join(", "))
        } else {
            let needs: Vec<String> = liveness
                .needs
                .iter()
                .map(|need| need.term(&mut decision))
                .collect();
            ("searchFair", actions.every(), needs.join(", "))
        };
        lines.push(format!(
            "namespace {namespace}\n#eval IO.println (FormalLasso.report \"{EXPLORATION_MARK}\" \"{namespace}.{}\" \
             (FormalLasso.{search} {namespace}.init {namespace}.step {}{every} [{fair}] {start} {goal} {} {budget}))\nend {namespace}",
            liveness.name,
            actions.expression(),
            machine.depth
        ));
        lines.join("\n")
    }

    fn stable_line(
        &self,
        machine: &Machine,
        actions: &Actions,
        stable: &Stable,
        budget: &str,
    ) -> String {
        let namespace = &self.namespace;
        let (initial_instance, initial) = self.decided(&stable.initial);
        let (goal_instance, goal) = self.decided(&stable.goal);
        let mut lines: Vec<String> = initial_instance.into_iter().chain(goal_instance).collect();
        lines.push(format!(
            "namespace {namespace}\n#eval IO.println (FormalLasso.reportStable \"{EXPLORATION_MARK}\" \"{namespace}.{}\" \
             (FormalLasso.stable (FormalAll.starts {} {initial} {budget}) {namespace}.step {} {goal} {} {budget}))\nend {namespace}",
            stable.name,
            machine.state,
            actions.complete(),
            machine.depth
        ));
        lines.join("\n")
    }

    fn stable_of(&self, id: &str) -> Option<&Stable> {
        let name = self.named(id)?;
        self.machine
            .as_ref()?
            .stable
            .iter()
            .find(|stable| stable.name == name)
    }

    fn liveness_of(&self, id: &str) -> Option<&Liveness> {
        let name = self.named(id)?;
        self.machine
            .as_ref()?
            .liveness
            .iter()
            .find(|liveness| liveness.name == name)
    }

    fn exploration_line(&self, id: &str, budget: &str, native: bool) -> Option<String> {
        let (machine, actions) = self.explored()?;
        if let Some(invariant) = self.invariant_of(id) {
            return Some(self.exploration_of(machine, actions, invariant, budget, native));
        }
        if let Some(goal) = self.reachable_of(id) {
            return Some(self.reach_of(machine, actions, id, goal, budget));
        }
        if self.named(id) == Some(IDLE) {
            return Some(self.idle_of(machine, actions, budget));
        }
        if let Some(stable) = self.stable_of(id) {
            return Some(self.stable_line(machine, actions, stable, budget));
        }
        Some(self.lasso_of(machine, actions, self.liveness_of(id)?, budget))
    }

    /// How many states a native walk of this spec's machine visits before it stops.
    #[must_use]
    pub fn native_budget(&self) -> u32 {
        self.machine
            .as_ref()
            .map_or(NATIVE_BUDGET, |machine| machine.states)
    }

    /// The cache key of the bounded check of the property `id`, in a native walk or in the
    /// interpreter.
    #[must_use]
    pub fn exploration_key(&self, id: &str, native: bool) -> String {
        let budget = if native {
            self.native_budget()
        } else {
            STATE_BUDGET
        };
        let line = self
            .exploration_line(id, &budget.to_string(), native)
            .unwrap_or_default();
        let instances = self.exploration_instances().join("\n");
        lean_spec_search_key(
            &self.key_source(),
            &format!("{WALK_SOURCE}\n{instances}"),
            &format!("bounded:{line}"),
        )
    }

    fn invariant_of<'a>(&self, id: &'a str) -> Option<&'a str> {
        id.strip_prefix(&format!("{}.", self.namespace))
            .and_then(|name| name.strip_suffix(&format!(".{ALWAYS}")))
            .filter(|name| {
                self.machine.as_ref().is_some_and(|machine| {
                    machine.invariants.iter().any(|invariant| invariant == name)
                })
            })
    }

    /// The properties the bounded check can explore, those of a machine whose actions
    /// are known: each invariant, each liveness property, then each
    /// reachability property.
    #[must_use]
    pub fn explorable(&self) -> Vec<String> {
        self.explored()
            .map(|(machine, _)| {
                let namespace = &self.namespace;
                machine
                    .invariants
                    .iter()
                    .map(|invariant| format!("{namespace}.{invariant}.{ALWAYS}"))
                    .chain(
                        machine
                            .liveness
                            .iter()
                            .map(|liveness| format!("{namespace}.{}", liveness.name)),
                    )
                    .chain(
                        machine
                            .reachable
                            .iter()
                            .map(|(name, _)| format!("{namespace}.{name}")),
                    )
                    .chain(
                        machine
                            .stable
                            .iter()
                            .map(|stable| format!("{namespace}.{}", stable.name)),
                    )
                    .collect()
            })
            .unwrap_or_default()
    }

    /// What the idle actions answer for: `<namespace>.step`, on a machine with an `init`
    /// whose actions are known.
    #[must_use]
    pub fn stepped(&self) -> Option<String> {
        self.explored()
            .filter(|(machine, _)| machine.init)
            .map(|_| format!("{}.{IDLE}", self.namespace))
    }

    fn exploration_parts(
        &self,
        ids: &[&str],
        budget: &str,
        native: bool,
        printing: Option<&str>,
    ) -> (Vec<String>, Vec<(String, String)>) {
        let spec = self.source.trim_start_matches('\u{feff}');
        let spec_imports = imports(spec);
        let mut prelude = import_lines(
            std::iter::once(EXPLORATION_IMPORT)
                .chain(spec_imports.iter().map(|import| import.module.as_str())),
        );
        prelude.push(blanked(spec, &spec_imports));
        prelude.extend(printing.map(ToString::to_string));
        prelude.extend(self.exploration_instances());
        let (ranged, plain): (Vec<&str>, Vec<&str>) = ids.iter().partition(|id| self.is_ranged(id));
        let lines = plain
            .iter()
            .chain(&ranged)
            .filter_map(|id| {
                Some((
                    (*id).to_string(),
                    self.exploration_line(id, budget, native)?,
                ))
            })
            .collect();
        (prelude, lines)
    }

    /// The file that explores the machine to its depth, once for each property in `ids`.
    #[must_use]
    pub fn exploration(&self, ids: &[&str]) -> Exploration {
        let (mut lines, explored) =
            self.exploration_parts(ids, &STATE_BUDGET.to_string(), false, None);
        let (ids, walks): (Vec<String>, Vec<String>) = explored.into_iter().unzip();
        lines.extend(walks);
        Exploration {
            lean_code: format!("{}\n", lines.join("\n")),
            ids,
        }
    }

    /// Whether formal can walk this machine as a native program: the spec exports no symbol,
    /// and it imports nothing beyond Lean's own libraries.
    #[must_use]
    pub fn compiles(&self) -> bool {
        let own = |module: &str| {
            let root = module.split('.').next().unwrap_or(module);
            ["Init", "Std", "Lean"].contains(&root)
        };
        !self.source.contains("export")
            && imports(self.source.trim_start_matches('\u{feff}'))
                .iter()
                .all(|import| own(&import.module))
    }

    /// The program that explores the machine natively, once for each property in `ids`, or
    /// nothing when the spec exports a symbol.
    #[must_use]
    pub fn exploration_program(&self, ids: &[&str]) -> Option<Exploration> {
        if !self.compiles() {
            return None;
        }
        let (mut lines, explored) = self.exploration_parts(ids, "budget", true, None);
        let mut printed = Vec::new();
        let mut found = Vec::new();
        for (at, (id, line)) in explored.into_iter().enumerate() {
            lines.push(line.replacen(
                "#eval IO.println ",
                &format!("def _root_.formalExplore{at} (budget : Nat) : String := "),
                1,
            ));
            printed.push(format!(
                "  out.putStr (formalExplore{at} budget ++ \"\\x1e\")\n  out.flush"
            ));
            found.push(id);
        }
        lines.push(format!(
            "def main : IO Unit := do\n  \
             let told ← match ← IO.getEnv \"FORMAL_INPUT\" with\n    \
             | some path => IO.FS.readFile path\n    \
             | none => pure \"\"\n  \
             let budget := told.toNat?.getD {NATIVE_BUDGET}\n  \
             let out ← IO.getStdout\n{}",
            printed.join("\n")
        ));
        Some(Exploration {
            lean_code: format!("{}\n", lines.join("\n")),
            ids: found,
        })
    }

    fn plausible_prelude(&self, extra: &[&str], aid: Option<&str>, scope: &str) -> Vec<String> {
        let spec = self.source.trim_start_matches('\u{feff}');
        let spec_imports = imports(spec);
        let mut lines = import_lines(
            std::iter::once(SEARCH_IMPORT)
                .chain(extra.iter().copied())
                .chain(spec_imports.iter().map(|import| import.module.as_str())),
        );
        lines.extend(blanked(spec, &spec_imports).split('\n').map(str::to_string));
        lines.extend(
            [BOUNDS, SEARCH_HELPERS]
                .iter()
                .flat_map(|text| text.lines())
                .map(str::to_string),
        );
        let namespace = &self.namespace;
        lines.extend(aid.map(str::to_string));
        lines.extend(self.derived(scope));
        lines.extend(self.sampled.iter().map(|sampled| {
            let unsampled = if scope.is_empty() {
                String::new()
            } else {
                format!("#formal_unsampled {namespace}.{sampled} ")
            };
            format!(
                "{unsampled}open {namespace} in instance (priority := high) : Plausible.Arbitrary {sampled} := \
                 ⟨FormalRefute.withSamples {namespace}.{sampled}.samples⟩"
            )
        }));
        lines
    }

    /// The same spec, whose search gets no generator and no decision beyond those of a machine.
    /// A search that runs out of time runs again on it, so that a slow one costs no other its answer.
    #[must_use]
    pub fn bare(&self) -> Self {
        Self {
            bare: true,
            ..self.clone()
        }
    }

    /// Whether this is what [`LeanSpec::bare`] gives.
    #[must_use]
    pub fn is_bare(&self) -> bool {
        self.bare
    }

    fn search_prelude(&self, extra: &[&str]) -> Vec<String> {
        let folded = self.folded();
        let tables = folded.as_ref().map(|_| TRACE_IMPORT);
        let imports: Vec<&str> = std::iter::once(AID_IMPORT)
            .chain(tables)
            .chain(extra.iter().copied())
            .collect();
        let mut lines = self.plausible_prelude(
            &imports,
            (!self.bare).then_some(SEARCHABLE),
            "#formal_missing ",
        );
        if let Some(folded) = folded {
            lines.extend(self.deriving(
                self.machine.as_ref(),
                &["DecidableEq", "Hashable"],
                "#formal_try ",
            ));
            lines.push(folded);
        }
        lines
    }

    fn folded(&self) -> Option<String> {
        let namespace = &self.namespace;
        self.machine
            .as_ref()
            .filter(|machine| machine.runs() && machine.computable && names_a_function_type(&self.source))
            .map(|_| {
                format!(
                    "#formal_fold _root_.{namespace}.run _root_.{namespace}.init _root_.{namespace}.step"
                )
            })
    }

    fn induction_of(&self, actions: &Actions, invariants: &[&str], key: &str) -> String {
        let namespace = &self.namespace;
        let holds: Vec<String> = invariants
            .iter()
            .map(|invariant| format!("decide ({namespace}.{invariant} s)"))
            .collect();
        format!(
            "#eval do IO.println (FormalInductive.report \"{INDUCTION_MARK}\" \"{key}\" \
             (← FormalInductive.search Plausible.Arbitrary.arbitrary {namespace}.step {} \
             (fun s => {}) {INDUCTION_TRIES} {SEED}))",
            actions.expression(),
            holds.join(" && ")
        )
    }

    /// The cache key of the induction test of `ids`, alone or together.
    #[must_use]
    pub fn induction_key(&self, ids: &[&str]) -> String {
        let invariants: Vec<&str> = ids.iter().filter_map(|id| self.invariant_of(id)).collect();
        let line = self
            .explored()
            .map(|(_, actions)| self.induction_of(actions, &invariants, &ids.join(",")))
            .unwrap_or_default();
        lean_spec_search_key(
            &self.key_source(),
            &format!(
                "{BOUNDS}\n{SEARCH_HELPERS}\n{WALK_SOURCE}\n{INDUCTION_HELPERS}\n{}",
                self.derived("").join("\n")
            ),
            &format!("inductive:{line}"),
        )
    }

    /// The file that tests whether each invariant in `ids` is kept by every step, then
    /// whether all of them are kept together.
    #[must_use]
    pub fn induction(&self, ids: &[&str]) -> Induction {
        let mut lines = self.plausible_prelude(&[EXPLORATION_IMPORT], None, "");
        lines.push(INDUCTION_HELPERS.to_string());
        let mut groups = Vec::new();
        if let Some((_, actions)) = self.explored() {
            let tested: Vec<(&str, &str)> = ids
                .iter()
                .filter_map(|id| Some((*id, self.invariant_of(id)?)))
                .collect();
            lines.extend(
                tested
                    .iter()
                    .map(|(_, invariant)| self.decidable(invariant)),
            );
            for (id, invariant) in &tested {
                lines.push(self.induction_of(actions, &[invariant], id));
                groups.push(vec![(*id).to_string()]);
            }
            if tested.len() > 1 {
                let all: Vec<String> = tested.iter().map(|(id, _)| (*id).to_string()).collect();
                let invariants: Vec<&str> =
                    tested.iter().map(|(_, invariant)| *invariant).collect();
                lines.push(self.induction_of(actions, &invariants, &all.join(",")));
                groups.push(all);
            }
        }
        Induction {
            lean_code: format!("{}\n", lines.join("\n")),
            groups,
        }
    }

    /// The file that searches each property in `ids` for a counterexample.
    ///
    /// The values of a type the spec lists samples of are drawn half from
    /// those samples. Each search is one line, and Lean answers it on that line.
    #[must_use]
    pub fn search(&self, ids: &[&str]) -> Search {
        self.searching(
            ids.iter()
                .map(|id| ((*id).to_string(), self.search_line(id))),
        )
    }

    /// The file that searches each goal for a counterexample, one goal per line. Each goal is
    /// a proposition, which also names its line.
    #[must_use]
    pub fn goal_search(&self, goals: &[&str]) -> Search {
        self.searching(
            goals
                .iter()
                .map(|goal| ((*goal).to_string(), self.goal_line(goal))),
        )
    }

    fn searching(&self, commands: impl Iterator<Item = (String, String)>) -> Search {
        let mut lines = self.search_prelude(&[]);
        let mut searched = Vec::new();
        for (id, line) in commands {
            lines.extend([COUNTED.to_string(), line]);
            searched.push((id, u32::try_from(lines.len()).unwrap_or(u32::MAX)));
        }
        Search {
            lean_code: format!("{}\n", lines.join("\n")),
            lines: searched,
        }
    }

    /// The file that checks `proof` against the property `id`.
    ///
    /// The imports of the spec and the proof come first, then the spec and a
    /// line that requires the spec to define `id`. The proof follows with its
    /// imports blanked, so that its lines keep their numbers. The last line
    /// calls a command defined before the proof, which requires `<id>.holds`
    /// to state the spec's own property.
    #[must_use]
    pub fn compose(&self, id: &str, proof: &str) -> Composed {
        self.compose_all(&[id], proof)
    }

    /// The file that checks `proof` against each property in `ids`, as `compose` does for one.
    #[must_use]
    pub fn compose_all(&self, ids: &[&str], proof: &str) -> Composed {
        let stated = format!("#check _root_.{}", ids.first().copied().unwrap_or_default());
        let mut composed = self.with_proof(None, Some(stated), proof);
        composed.require(ids);
        composed
    }

    /// The file that checks an unfinished `proof`. It requires the property of each theorem that
    /// is named after one, and its last command prints what the proof declares, which
    /// [`Composed::declared`] reads.
    #[must_use]
    pub fn draft(&self, proof: &str) -> Composed {
        let theorems = declared_theorems(proof);
        let ids: Vec<&str> = self
            .properties
            .iter()
            .filter(|id| theorems.contains(&format!("{id}.holds")))
            .map(String::as_str)
            .collect();
        let mut composed = self.with_proof(Some(DRAFT_MODULE), None, proof);
        composed.require(&ids);
        composed.lean_code.push_str(DECLARED_COMMAND);
        composed
    }

    fn with_proof(&self, module: Option<&str>, last: Option<String>, proof: &str) -> Composed {
        let spec = self.source.trim_start_matches('\u{feff}');
        let proof = proof.trim_start_matches('\u{feff}');
        let spec_imports = imports(spec);
        let proof_imports = imports(proof);

        let mut lines = import_lines(
            spec_imports
                .iter()
                .chain(&proof_imports)
                .map(|import| import.module.as_str())
                .filter(|module| !resolved_by_formal(module))
                .chain(module),
        );
        let header = u32::try_from(lines.len()).unwrap_or(u32::MAX);
        lines.extend(blanked(spec, &spec_imports).split('\n').map(str::to_string));
        lines.extend(self.closing.iter().cloned());
        lines.extend(last);
        let offset = u32::try_from(lines.len()).unwrap_or(u32::MAX);
        let body = blanked(proof, &proof_imports);
        lines.extend(body.split('\n').map(str::to_string));
        Composed {
            lean_code: format!("{}\n", lines.join("\n")),
            header,
            offset,
            proof_lines: u32::try_from(body.split('\n').count()).unwrap_or(u32::MAX),
        }
    }
}

impl LeanSpec {
    fn opened(names: impl IntoIterator<Item = String>) -> String {
        let names: Vec<String> = names
            .into_iter()
            .map(|name| format!("_root_.{name}"))
            .collect();
        format!(
            "set_option linter.unusedSimpArgs false in simp only [{}] at *",
            names.join(", ")
        )
    }

    fn closed(&self, own: &[&str], first: &str) -> String {
        let own = ["init", "step", "run"]
            .iter()
            .chain(own)
            .map(|name| format!("{}.{name}", self.namespace));
        let own = Self::opened(own);
        let every = Self::opened(self.definitions.iter().cloned());
        format!(
            "(try {own}) <;> (repeat' split) <;> (try dsimp only at *) <;> formal_first [{first}{CHEAP} | ({every} <;> (repeat' split) <;> formal_first [{first}{CHEAP} | {HEAVY}]) | {HEAVY}]"
        )
    }

    fn by_cases(&self, cases: &str, first: &str) -> String {
        let rest = self.closed(&self.invariants(), first);
        if cases.is_empty() {
            format!("({rest})")
        } else {
            format!("first | ({cases} <;> {rest}) | ({rest})")
        }
    }

    fn after_spec(&self, modules: &[&str]) -> Vec<String> {
        let spec = self.source.trim_start_matches('\u{feff}');
        let spec_imports = imports(spec);
        let mut lines = import_lines(
            modules
                .iter()
                .copied()
                .chain(spec_imports.iter().map(|import| import.module.as_str())),
        );
        lines.extend(blanked(spec, &spec_imports).split('\n').map(str::to_string));
        if modules.contains(&GROUND) {
            lines.push(MEMORY.to_string());
        }
        lines
    }

    fn kept_by_steps<'a>(&self, invariants: &[&'a str]) -> Vec<&'a str> {
        invariants
            .iter()
            .copied()
            .filter(|name| !self.is_condition(name))
            .collect()
    }

    /// The conditions on the next step that follow from the other invariants. At first these are all
    /// the invariants whose text reaches `step`.
    #[must_use]
    pub fn conditions(&self) -> Vec<&str> {
        self.machine
            .iter()
            .flat_map(|machine| &machine.following)
            .map(String::as_str)
            .collect()
    }

    /// This spec, where a step keeps each invariant but the conditions in `left`.
    #[must_use]
    pub fn with_conditions(&self, left: &[&str]) -> Self {
        let mut spec = self.clone();
        if let Some(machine) = &mut spec.machine {
            machine
                .following
                .retain(|name| left.contains(&name.as_str()));
        }
        spec
    }

    fn is_condition(&self, name: &str) -> bool {
        self.machine
            .iter()
            .flat_map(|machine| &machine.following)
            .any(|condition| condition == name)
    }

    fn following_theorem(&self, kept: &[&str], name: &str) -> String {
        let namespace = &self.namespace;
        let unfolded = std::iter::once(name)
            .chain(
                self.machine
                    .iter()
                    .flat_map(|machine| machine.through.iter().map(String::as_str)),
            )
            .map(|name| format!("_root_.{namespace}.{name}"))
            .collect::<Vec<_>>()
            .join(", ");
        let (action, typed) = self.action().map_or_else(Default::default, |action| {
            (format!(" _root_.{action}"), format!(" : _root_.{action}"))
        });
        let every = self
            .definitions
            .iter()
            .map(|name| format!("_root_.{name}"))
            .collect::<Vec<_>>()
            .join(", ");
        format!(
            "theorem _root_.{namespace}.{name}.{FOLLOWS} (s : _) (h : {}) (next : ∀ a{typed}, {}) : _root_.{namespace}.{name} s := by\n  \
             simp only [{unfolded}]\n  \
             formal_condition next{action}\n  \
             all_goals (try simp only [_root_.{namespace}.step] at *) <;> (try split) <;> \
             (set_option linter.unusedSimpArgs false in try simp only [funext_iff, {every}] at *) <;> \
             formal_first [{CHEAP} | {HEAVY}]",
            self.conjunction(kept, "s"),
            self.conjunction(kept, &format!("(_root_.{namespace}.step s a)")),
        )
    }

    fn conjunction(&self, invariants: &[&str], state: &str) -> String {
        if invariants.is_empty() {
            return "True".to_string();
        }
        invariants
            .iter()
            .map(|name| format!("_root_.{}.{name} {state}", self.namespace))
            .collect::<Vec<_>>()
            .join(" ∧ ")
    }

    fn start_theorem(&self, name: &str) -> String {
        let namespace = &self.namespace;
        format!(
            "theorem _root_.{namespace}.{name}.{START} : _root_.{namespace}.{name} _root_.{namespace}.init := by\n  \
             {}",
            self.by_cases("", START_FIRST)
        )
    }

    fn step_theorem(&self, invariants: &[&str], name: &str) -> String {
        let namespace = &self.namespace;
        let assumed = self.conjunction(invariants, "s");
        let split = obtained(invariants.len());
        format!(
            "theorem _root_.{namespace}.{name}.{STEP} (s : _) (a : _) (h : {assumed}) : _root_.{namespace}.{name} (_root_.{namespace}.step s a) := by\n  \
             {split}{}",
            self.by_cases("cases a", "")
        )
    }

    /// The file that states, for each invariant, that `init` satisfies it and a step keeps it
    /// when all of `invariants` hold, and the line of each.
    #[must_use]
    pub fn steps(&self, invariants: &[&str]) -> Search {
        let kept = self.kept_by_steps(invariants);
        self.theorems(invariants, |name| {
            if self.is_condition(name) {
                self.following_theorem(&kept, name)
            } else {
                self.step_theorem(&kept, name)
            }
        })
    }

    /// The file that states, for each invariant, that `init` satisfies it, and the line of each.
    #[must_use]
    pub fn starts(&self, invariants: &[&str]) -> Search {
        self.theorems(invariants, |name| {
            if self.is_condition(name) {
                format!(
                    "theorem _root_.{}.{name}.{START} : True := trivial",
                    self.namespace
                )
            } else {
                self.start_theorem(name)
            }
        })
    }

    fn theorems(&self, invariants: &[&str], theorems: impl Fn(&str) -> String) -> Search {
        let mut lines = self.after_spec(&[GROUND]);
        lines.push(format!("set_option maxHeartbeats {INDUCTION_HEARTBEATS}"));
        let mut starts = Vec::new();
        for name in invariants {
            starts.push((
                (*name).to_string(),
                u32::try_from(lines.len() + 1).unwrap_or(u32::MAX),
            ));
            lines.extend(theorems(name).split('\n').map(str::to_string));
        }
        Search {
            lean_code: format!("{}\n", lines.join("\n")),
            lines: starts,
        }
    }

    /// The proof of the `.always` of each of `invariants`, by induction on the actions.
    #[must_use]
    pub fn inductive_proof(&self, invariants: &[&str], proved: usize) -> InductiveProof {
        let namespace = &self.namespace;
        let kept = self.kept_by_steps(invariants);
        let theorems: Vec<String> = invariants
            .iter()
            .map(|name| {
                if self.is_condition(name) {
                    self.following_theorem(&kept, name)
                } else {
                    format!(
                        "{}\n{}",
                        self.start_theorem(name),
                        self.step_theorem(&kept, name)
                    )
                }
            })
            .collect();
        let each = |suffix: &str| {
            let applied: Vec<String> = kept
                .iter()
                .map(|name| format!("_root_.{namespace}.{name}.{suffix}"))
                .collect();
            tuple(&applied)
        };
        let holds = |state: &str| self.conjunction(&kept, state);
        let results: Vec<String> = invariants
            .iter()
            .take(proved)
            .map(|name| {
                let id = self.always(name);
                if kept.is_empty() {
                    return format!(
                        "theorem _root_.{id}.holds : _root_.{id} := fun _ =>\n  \
                         _root_.{namespace}.{name}.{FOLLOWS} _ trivial (fun _ => trivial)"
                    );
                }
                let last = if let Some(at) = kept.iter().position(|other| other == name) {
                    format!("exact (key actions _ start){}", part(at, kept.len()))
                } else {
                    format!(
                        "have h := key actions _ start\n  \
                         exact _root_.{namespace}.{name}.{FOLLOWS} _ h (fun a => {})",
                        each(&format!("{STEP} _ a h"))
                    )
                };
                format!(
                    "theorem _root_.{id}.holds : _root_.{id} := by\n  \
                     have key : ∀ (l : List _) (s : _), ({}) → ({}) := by\n    \
                     intro l\n    induction l with\n    | nil => intro s h; exact h\n    | cons a l ih => intro s h; exact ih _ {}\n  \
                     have start : {} := {}\n  \
                     intro actions\n  {last}",
                    holds("s"),
                    holds(&format!("(List.foldl _root_.{namespace}.step s l)")),
                    each(&format!("{STEP} s a h")),
                    holds(&format!("_root_.{namespace}.init")),
                    each(START),
                )
            })
            .collect();
        let head =
            format!("import {GROUND}\n\nset_option maxHeartbeats {INDUCTION_HEARTBEATS}\n{MEMORY}");
        let mut line = head.lines().count() + 1;
        let starts = theorems
            .iter()
            .map(|theorem| {
                let start = line;
                line += theorem.lines().count();
                u32::try_from(start).unwrap_or(u32::MAX)
            })
            .collect();
        InductiveProof {
            lean_code: format!("{head}\n{}\n{}\n", theorems.join("\n"), results.join("\n")),
            starts,
            results: u32::try_from(line).unwrap_or(u32::MAX),
        }
    }

    fn state(&self) -> Option<String> {
        init_pattern()
            .captures(&self.source)
            .map(|found| found[1].to_string())
    }

    fn action(&self) -> Option<String> {
        let machine = self.machine.as_ref()?;
        let declared = machine.action.as_ref()?;
        Some(if machine.types.contains(declared) {
            format!("{}.{declared}", self.namespace)
        } else {
            declared.clone()
        })
    }

    /// The file that prints invariants it reads from the step of the machine. A field holds what
    /// a step wrote only when some arguments made the step's guard true. When the guard reads a
    /// flag that the same step sets, one value of the other keys at most holds what it wrote.
    #[must_use]
    pub fn history(&self) -> Option<String> {
        let namespace = &self.namespace;
        let state = self.state()?;
        let action = self.action()?;
        let mut lines = self.after_spec(&[LEARN_MODULE]);
        lines.push(format!(
            "#formal_history \"{LEARN_MARK}\" {namespace}.{state} {namespace}.step {action} {namespace}.init"
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    fn instance(&self, size: Option<u32>, module: &str) -> Option<(Vec<String>, String)> {
        let namespace = &self.namespace;
        let machine = self.machine.as_ref()?;
        let declared = machine.action.as_ref()?;
        let action = self.action()?;
        let softened = softened(&self.source);
        let soft_imports = imports(&softened);
        let mut lines = import_lines(
            std::iter::once(module).chain(soft_imports.iter().map(|import| import.module.as_str())),
        );
        lines.push(size.map_or_else(
            || RUNTIME_SIZE.to_string(),
            |size| format!("def FormalFinite.size : Nat := {size}"),
        ));
        lines.push("instance : FormalFinite.Bound := ⟨FormalFinite.size⟩".to_string());
        lines.push("axiom FormalFinite.assumed {p : Prop} : p".to_string());
        lines.push("instance : FormalFinite.Assume := ⟨FormalFinite.assumed⟩".to_string());
        lines.push("set_option synthInstance.maxSize 2000".to_string());
        lines.push(OPEN_FINITE.to_string());
        lines.push(blanked(&softened, &soft_imports));
        let state = self.state();
        let conditions = !machine.conditions.is_empty();
        let optional = if conditions { maybe(size) } else { "" };
        let samples = |known: &String| {
            let samples = if self.sampled.contains(known) {
                format!("{namespace}.{known}.samples")
            } else {
                format!("formal_samples {namespace}.{known}")
            };
            format!("{optional}instance : FormalFinite.Samples {namespace}.{known} := ⟨{samples}⟩")
        };
        lines.extend(
            machine
                .types
                .iter()
                .filter(|known| *known != declared && Some(*known) != state.as_ref())
                .map(samples),
        );
        lines.extend(self.deriving(Some(machine), &["Repr"], maybe(size)));
        lines.extend(self.deriving(Some(machine), &["BEq", "Hashable"], optional));
        if conditions {
            lines.extend(self.deriving(Some(machine), &["DecidableEq"], optional));
            lines.push(samples(declared));
            lines.push("attribute [local instance] FormalFinite.part".to_string());
        }
        Some((lines, action))
    }

    fn witnessed(&self, invariant: &str) -> String {
        let name = format!("{}.{invariant}", self.namespace);
        format!(
            "instance (s : _) : FormalFinite.Witness ({name} s) := by unfold {name}; infer_instance"
        )
    }

    /// The file that searches an instance of the machine, where `Nat` has `size` values, for a
    /// trace that breaks `invariant`.
    #[must_use]
    pub fn finite(&self, invariant: &str, size: u32) -> Option<String> {
        let namespace = &self.namespace;
        let (mut lines, action) = self.instance(Some(size), FINITE_MODULE)?;
        lines.push(self.witnessed(invariant));
        lines.push(format!(
            "open {namespace} in #eval IO.println (FormalFinite.report \"{FINITE_MARK}\" \"{invariant}\" \
             (FormalFinite.walk {namespace}.init {namespace}.step (formal_samples {action}) \
             (fun s => FormalFinite.Witness.run ({namespace}.{invariant} s)) {FINITE_DEPTH} {FINITE_BUDGET}))"
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    fn learner(
        &self,
        invariants: &[&str],
        size: Option<u32>,
        clauses: Clauses,
        wider: bool,
        body: &str,
    ) -> Option<String> {
        let maybe = maybe(size);
        let namespace = &self.namespace;
        let state = self.state()?;
        let (mut lines, action) = self.instance(size, LEARN_MODULE)?;
        let sampler = if wider {
            let at = lines.iter().position(|line| line == OPEN_FINITE)?;
            lines.insert(at + 1, WIDER.to_string());
            "formal_some"
        } else {
            "formal_listed"
        };
        for line in &mut lines {
            *line = line.replace("⟨formal_samples ", &format!("⟨{sampler} "));
        }
        let types = &self.machine.as_ref()?.types;
        lines.extend(
            types
                .iter()
                .filter(|declared| **declared != state)
                .chain(types.iter().filter(|declared| **declared == state))
                .map(|declared| {
                    format!(
                        "open FormalLearn in\n{maybe}instance : FormalLearn.Draw {namespace}.{declared} := formal_draw {namespace}.{declared}"
                    )
                }),
        );
        lines.extend(invariants.iter().map(|name| self.witnessed(name)));
        let sources: Vec<String> = std::iter::once("step")
            .chain(invariants.iter().copied())
            .map(|name| format!("{namespace}.{name}"))
            .collect();
        lines.push(format!(
            "open {namespace} FormalLearn in\n\
             def FormalLearn.lang : FormalLearn.Lang {namespace}.{state} := formal_lang {namespace}.{state} {LEARN_VARS} {} from {}\n\
             open {namespace} in\n\
             def FormalLearn.actions := ({sampler} {action})\n\
             {body}",
            clauses as u8,
            sources.join(" ")
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    /// The program that learns clauses for `invariants`, which takes its stage as an argument.
    #[must_use]
    pub fn program(&self, invariants: &[&str], kind: Clauses) -> Option<String> {
        self.native(invariants, kind, false)
    }

    /// The program of [`LeanSpec::program`] for a machine whose actions hold a list, or whose state
    /// holds a function of another type than `Nat`. It draws short lists, and takes a sample of
    /// the actions when there are many.
    #[must_use]
    pub fn wider_program(&self, invariants: &[&str]) -> Option<String> {
        self.native(invariants, Clauses::Plain, true)
    }

    fn native(&self, invariants: &[&str], kind: Clauses, wider: bool) -> Option<String> {
        if self.source.contains("export") {
            return None;
        }
        let namespace = &self.namespace;
        let state = self.state()?;
        let conditions: Vec<String> = invariants
            .iter()
            .filter(|name| self.is_condition(name))
            .map(|name| format!("\"{name}\""))
            .collect();
        let held: Vec<String> = invariants
            .iter()
            .map(|name| {
                format!(
                    "(\"{name}\", fun (s : {namespace}.{state}) => FormalFinite.Witness.run ({namespace}.{name} s))"
                )
            })
            .collect();
        let action = self.action()?;
        let body = format!(
            "open {namespace} in\n\
             def main : IO Unit :=\n  \
             FormalLearn.serve ⟨\"{LEARN_MARK}\", {LEARN_STATES}, {CHECK_STATES}, {LEARN_LITERALS}, {NEAR_STATES}, {DRAWN_STATES}, {BLOCK_STATES}, {CHOOSE_STATES}, {LEARN_ROUNDS}⟩ {action}.ctorIdx\n    \
             {namespace}.init {namespace}.step FormalLearn.actions [{}] [{}] FormalLearn.lang {}\n    \
             (FormalFinite.words.headD \"\") (\"\\n\".intercalate (FormalFinite.lines.drop 1))",
            held.join(", "),
            conditions.join(", "),
            kind as u8
        );
        self.learner(invariants, None, kind, wider, &body)
    }

    /// The file that learns the clauses true in every state an instance of the machine reaches.
    #[must_use]
    pub fn candidates(&self, invariants: &[&str], size: u32, kind: Clauses) -> Option<String> {
        let namespace = &self.namespace;
        let state = self.state()?;
        let blocking = match kind {
            Clauses::Plain | Clauses::Equal => "cs".to_string(),
            Clauses::Existential | Clauses::Comparing | Clauses::Constant => format!(
                "(FormalLearn.blocking lang (FormalLearn.draw {namespace}.{state} {BLOCK_STATES}) cs)"
            ),
        };
        self.learner(
            invariants,
            Some(size),
            kind,
            false,
            &format!(
                "#eval do\n  \
                 let lang := FormalLearn.lang\n  \
                 if lang.atoms.isEmpty then return\n  \
                 let reached := FormalLearn.reach {namespace}.init {namespace}.step FormalLearn.actions {LEARN_STATES}\n  \
                 let cs := FormalLearn.clauses lang reached {LEARN_LITERALS}\n  \
                 IO.println s!\"{LEARN_MARK} {{repr {blocking}.toList}}\""
            ),
        )
    }

    /// The file that keeps the clauses that a larger instance does not break.
    #[must_use]
    pub fn surviving(
        &self,
        invariants: &[&str],
        clauses: &str,
        size: u32,
        kind: Clauses,
    ) -> Option<String> {
        let namespace = &self.namespace;
        self.learner(
            invariants,
            Some(size),
            kind,
            false,
            &format!(
                "#eval do\n  \
                 let cs : List (List (Nat × Bool)) := {clauses}\n  \
                 let reached := FormalLearn.reach {namespace}.init {namespace}.step FormalLearn.actions {CHECK_STATES}\n  \
                 let full := 2 ^ reached.size - 1\n  \
                 let tab := FormalLearn.table FormalLearn.lang reached\n  \
                 IO.println s!\"{LEARN_MARK} {{repr (cs.filter fun c => FormalLearn.truth full tab c == full)}}\""
            ),
        )
    }

    /// The file that picks the clauses that block the states from which a step breaks
    /// `invariants`.
    #[must_use]
    pub fn choosing(
        &self,
        invariants: &[&str],
        clauses: &str,
        size: u32,
        kind: Clauses,
    ) -> Option<String> {
        let namespace = &self.namespace;
        let state = self.state()?;
        let holds = |names: &[&str]| {
            std::iter::once("true".to_string())
                .chain(names.iter().map(|name| {
                    format!("(FormalFinite.Witness.run ({namespace}.{name} s)).isNone")
                }))
                .collect::<Vec<_>>()
                .join(" && ")
        };
        let kept = self.kept_by_steps(invariants);
        self.learner(
            invariants,
            Some(size),
            kind,
            false,
            &format!(
                "#eval do\n  \
                 let cs : Array (List (Nat × Bool)) := ({clauses} : List (List (Nat × Bool))).toArray\n  \
                 let reached := FormalLearn.reach {namespace}.init {namespace}.step FormalLearn.actions {LEARN_STATES}\n  \
                 let all := FormalLearn.near reached {NEAR_STATES} ++ FormalLearn.draw {namespace}.{state} {DRAWN_STATES}\n  \
                 let chosen := FormalLearn.choose all {namespace}.step FormalLearn.actions (fun s => {}) (fun s => {}) FormalLearn.lang cs {CHOOSE_STATES} {LEARN_ROUNDS}\n  \
                 for i in FormalLearn.lang.mirrors cs chosen do IO.println s!\"{LEARN_MARK} {{FormalLearn.text FormalLearn.lang (cs.getD i [])}}\"",
                holds(&kept),
                holds(invariants)
            ),
        )
    }

    /// The file that learns the clauses true within each number of actions.
    #[must_use]
    pub fn levels(&self, name: &str, size: u32) -> Option<String> {
        let namespace = &self.namespace;
        self.learner(
            &[name],
            Some(size),
            Clauses::Plain,
            false,
            &format!(
                "#eval do\n  \
                 let levels := FormalLearn.levels {namespace}.init {namespace}.step FormalLearn.actions {LAYERS} {LEVEL_STATES}\n  \
                 let cs := levels.map fun reached => FormalLearn.clauses FormalLearn.lang reached {LAYER_LITERALS}\n  \
                 IO.println s!\"{LEARN_MARK} {{repr (cs.map Array.toList).toList}}\""
            ),
        )
    }

    /// The file that picks a layer of clauses for each number of actions, so that each layer
    /// leads to the next.
    #[must_use]
    pub fn layering(&self, name: &str, clauses: &str, size: u32) -> Option<String> {
        let namespace = &self.namespace;
        let state = self.state()?;
        let target = format!("(FormalFinite.Witness.run ({namespace}.{name} s)).isNone");
        self.learner(
            &[name],
            Some(size),
            Clauses::Plain,
            false,
            &format!(
                "#eval do\n  \
                 let cs : List (List (List (Nat × Bool))) := {clauses}\n  \
                 let all := FormalLearn.sample ((FormalLearn.draw {namespace}.{state} {LAYER_DRAWN}).filter fun s => {target}) {LAYER_STATES}\n  \
                 match FormalLearn.layers all {namespace}.step FormalLearn.actions (fun s => {target}) FormalLearn.lang (cs.map List.toArray).toArray {LAYERS} {LEARN_ROUNDS} with\n  \
                 | none => pure ()\n  \
                 | some layers => for layer in layers do\n    \
                 IO.println s!\"{LEARN_MARK} {{\";\".intercalate (\"layer\" :: layer.map fun c => FormalLearn.text FormalLearn.lang c)}}\""
            ),
        )
    }

    /// The file that states that the invariant `name` holds after any list of actions no longer
    /// than `layers`.
    #[must_use]
    pub fn layered(&self, name: &str, layers: &[Vec<String>]) -> Option<String> {
        let namespace = &self.namespace;
        let state = self.state()?;
        let id = format!("{namespace}.{name}.formal_symbolic");
        let part = |at: usize, of: usize| format!("formal_layer_{at}_{of}");
        let parts = |at: usize| -> Vec<String> {
            let rest = (0..layers[at].len()).map(|of| part(at, of));
            std::iter::once(name.to_string()).chain(rest).collect()
        };
        let holds = |at: usize, state: &str| {
            let parts = parts(at);
            let parts: Vec<&str> = parts.iter().map(String::as_str).collect();
            self.conjunction(&parts, state)
        };
        let last = layers.len().checked_sub(1)?;
        let mut lines = self.after_spec(&[GROUND]);
        for (at, layer) in layers.iter().enumerate() {
            for (of, clause) in layer.iter().enumerate() {
                lines.push(format!(
                    "def _root_.{namespace}.{} (s : _root_.{namespace}.{state}) : Prop := {clause}",
                    part(at, of)
                ));
            }
        }
        let closed = |at: usize, first: &str| {
            let before = parts(at.saturating_sub(1));
            let now = parts(at);
            let names: Vec<&str> = std::iter::once(name)
                .chain(before.iter().skip(1).map(String::as_str))
                .chain(now.iter().skip(1).map(String::as_str))
                .collect();
            self.closed(&names, first)
        };
        let start: Vec<String> = parts(0)
            .iter()
            .map(|part| {
                format!(
                    "(show _root_.{namespace}.{part} _root_.{namespace}.init by {})",
                    closed(0, START_FIRST)
                )
            })
            .collect();
        for at in 0..last {
            let assumed = holds(at, "s");
            let split = obtained(parts(at).len());
            for (of, part) in parts(at + 1).iter().enumerate() {
                lines.push(format!(
                    "theorem _root_.{namespace}.formal_layer_step_{at}_{of} (s : _) (a : _) (h : {assumed}) : _root_.{namespace}.{part} (_root_.{namespace}.step s a) := by\n  \
                     {split}cases a <;> {}",
                    closed(at + 1, "")
                ));
            }
        }
        let run = format!("(List.foldl _root_.{namespace}.step s l)");
        for at in (0..=last).rev() {
            let own = if parts(at).len() == 1 { "h" } else { "h.1" };
            let next = if at == last {
                "exact absurd len (Nat.not_succ_le_zero _)".to_string()
            } else {
                let steps: Vec<String> = (0..parts(at + 1).len())
                    .map(|of| format!("_root_.{namespace}.formal_layer_step_{at}_{of} s a h"))
                    .collect();
                format!(
                    "exact _root_.{namespace}.formal_layer_run_{} _ {} l (Nat.le_of_succ_le_succ len)",
                    at + 1,
                    tuple(&steps)
                )
            };
            lines.push(format!(
                "theorem _root_.{namespace}.formal_layer_run_{at} (s : _) (h : {}) (l : List _) (len : l.length ≤ {}) : _root_.{namespace}.{name} {run} := by\n  \
                 cases l with\n  | nil => exact {own}\n  | cons a l => {next}",
                holds(at, "s"),
                last - at
            ));
        }
        lines.push(format!(
            "def _root_.{id} : Prop := ∀ actions, actions.length ≤ {last} → _root_.{namespace}.{name} (List.foldl _root_.{namespace}.step _root_.{namespace}.init actions)\n\
             theorem _root_.{id}.holds : _root_.{id} :=\n  \
             fun actions len => _root_.{namespace}.formal_layer_run_0 _ {} actions len\n\
             {HOLDS_COMMAND} \"{id}\"",
            tuple(&start)
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    /// The spec with `learned` as further invariants, and their definitions, for a proof.
    #[must_use]
    pub fn with_learned(&self, learned: &[String]) -> Option<(Self, String)> {
        let namespace = &self.namespace;
        let state = self.state().filter(|_| !learned.is_empty())?;
        let names: Vec<String> = (0..learned.len())
            .map(|at| format!("{LEARNED}_{at}"))
            .collect();
        let mut lines = Vec::new();
        for (name, clause) in names.iter().zip(learned) {
            lines.push(format!(
                "def _root_.{namespace}.{name} (s : _root_.{namespace}.{state}) : Prop := {clause}"
            ));
        }
        let definitions = lines.join("\n");
        let mut spec = self.clone();
        spec.source.extend(["\n", definitions.as_str(), "\n"]);
        for name in &names {
            spec.definitions.push(format!("{namespace}.{name}"));
        }
        spec.machine.as_mut()?.invariants.extend(names);
        Some((spec, definitions))
    }

    /// The file that states that the invariant `name` breaks after the trace in `found`.
    #[must_use]
    pub fn refuted_by(&self, name: &str, found: &Broken) -> String {
        let id = format!("{}.formal_refuted", self.always(name));
        let every = self.every();
        let mut lines = self.after_spec(&[GROUND]);
        lines.push(format!(
            "def _root_.{id} : Prop := ¬ _root_.{}\n\
             theorem _root_.{id}.holds : _root_.{id} := by\n  \
             unfold _root_.{id}\n  intro h\n  have h := h {}\n  simp only [_root_.{}.{name}] at h\n  have h := h {}\n  \
             first | (simp [{every}] at h; done) | (grind [{every}]) | (simp [funext_iff, {every}] at h; formal_points <;> grind)\n\
             {HOLDS_COMMAND} \"{id}\"",
            self.always(name),
            found.trace,
            self.namespace,
            found.witness
        ));
        format!("{}\n", lines.join("\n"))
    }

    /// The file that states that one of `invariants` does not hold in `state`.
    #[must_use]
    pub fn ruled_out(&self, invariants: &[&str], state: &str) -> Option<String> {
        if invariants.is_empty() || names_code(state) {
            return None;
        }
        let namespace = &self.namespace;
        let every = self.every();
        let held = self.held(invariants, state)?;
        let mut lines = self.after_spec(&[GROUND]);
        lines.push(format!(
            "open {namespace} in\nexample : ¬ ({held}) := by\n  \
             first | (simp [{every}]; done) | grind [{every}]"
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    fn held(&self, invariants: &[&str], state: &str) -> Option<String> {
        let namespace = &self.namespace;
        let declared = self.state()?;
        let held: Vec<String> = invariants
            .iter()
            .map(|name| {
                format!("_root_.{namespace}.{name} ({state} : _root_.{namespace}.{declared})")
            })
            .collect();
        Some(held.join(" ∧ "))
    }

    fn every(&self) -> String {
        let every: Vec<String> = self
            .definitions
            .iter()
            .map(|name| format!("_root_.{name}"))
            .collect();
        every.join(", ")
    }

    /// The file that states that `step` leads from a state where all of `invariants` hold to one
    /// where `name` does not.
    #[must_use]
    pub fn broken_by(&self, invariants: &[&str], name: &str, step: &BrokenStep) -> Option<String> {
        let namespace = &self.namespace;
        let state = format!("_root_.{namespace}.{}", self.state()?);
        let every = self.every();
        let held = self.held(invariants, &step.state)?;
        let mut lines = self.after_spec(&[GROUND]);
        lines.push(format!(
            "open {namespace} in\n\
             example : ({}) ∧ _root_.{namespace}.step ({} : {state}) ({}) = ({} : {state}) ∧ ¬ _root_.{namespace}.{name} ({} : {state}) := by\n  \
             refine ⟨?_, ?_, ?_⟩\n  \
             · first | (simp [{every}]; done) | grind [{every}] | (simp [{every}]; grind)\n  \
             · first | rfl | (simp [{every}]; done) | (simp [{every}]; (repeat' apply And.intro) <;> (repeat' (funext _)) <;> (repeat' split) <;> first | rfl | (simp_all; done) | grind)\n  \
             · intro h\n    simp only [_root_.{namespace}.{name}] at h\n    have h := h {}\n    \
             first | (simp [{every}] at h; done) | grind [{every}]",
            held,
            step.state,
            step.action,
            step.next,
            step.next,
            step.witness
        ));
        Some(format!("{}\n", lines.join("\n")))
    }

    /// The file that states that the invariant `name` holds after `steps` actions, whatever
    /// their arguments.
    #[must_use]
    pub fn symbolic(&self, name: &str, steps: u32) -> String {
        let namespace = &self.namespace;
        let id = format!("{namespace}.{name}.formal_symbolic");
        let mut lines = self.after_spec(&[GROUND]);
        let actions: Vec<String> = (0..steps).map(|at| format!("a{at}")).collect();
        let state = actions
            .iter()
            .fold(format!("_root_.{namespace}.init"), |state, action| {
                format!("(_root_.{namespace}.step {state} {action})")
            });
        let cases: Vec<String> = actions
            .iter()
            .map(|action| format!("cases {action}"))
            .collect();
        let bound = actions.join(" ");
        let (every, introduced) = if steps == 0 {
            (String::new(), String::new())
        } else {
            (format!("∀ {bound}, "), format!("intro {bound}\n  "))
        };
        let closed = self.by_cases(&cases.join(" <;> "), START_FIRST);
        lines.push(format!(
            "def _root_.{id} : Prop := {every}_root_.{namespace}.{name} {state}\n\
             theorem _root_.{id}.holds : _root_.{id} := by\n  \
             unfold _root_.{id}\n  {introduced}{closed}\n\
             {HOLDS_COMMAND} \"{id}\""
        ));
        format!("{}\n", lines.join("\n"))
    }

    /// The invariants of the machine, in the spec's order.
    #[must_use]
    pub fn invariants(&self) -> Vec<&str> {
        self.machine
            .iter()
            .flat_map(|machine| &machine.invariants)
            .map(String::as_str)
            .collect()
    }

    /// The property formal states for an invariant, as `<namespace>.<name>.always`.
    #[must_use]
    pub fn always(&self, invariant: &str) -> String {
        format!("{}.{invariant}.{ALWAYS}", self.namespace)
    }
}

/// What the induction test printed for each group of `induction`, in order.
///
/// A group is left out when Lean printed nothing for it, or when no drawn state
/// satisfied it, so nothing was tested.
#[must_use]
pub fn read_induction(induction: &Induction, printed: &[&str]) -> Vec<(Vec<String>, Inductive)> {
    induction
        .groups
        .iter()
        .filter_map(|group| {
            let mark = format!("{INDUCTION_MARK} {} ", group.join(","));
            let line = printed
                .iter()
                .find_map(|line| line.strip_prefix(&mark))?
                .trim_end();
            let found = if let Some(held) = line.strip_prefix("kept ") {
                if held.parse::<u32>().ok()? == 0 {
                    return None;
                }
                Inductive::Kept
            } else {
                let mut parts = line.strip_prefix("broken\u{1f}")?.split('\u{1f}');
                Inductive::Broken {
                    state: parts.next()?.to_string(),
                    action: parts.next()?.to_string(),
                    next: parts.next()?.to_string(),
                }
            };
            Some((group.clone(), found))
        })
        .collect()
}

/// Which clauses formal learns.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Clauses {
    /// Those that hold for every value of their variables.
    Plain,
    /// Those that may also say that some value satisfies a relation.
    Existential,
    /// Those that may also compare two numbers of the state.
    Comparing,
    /// Those that may also name a constant of the spec, or say that two values satisfy a relation.
    Constant,
    /// Those that may also say that a number of the state equals a variable or a constant, compare two
    /// numbers or the length of a list, or say that some node below a count lacks a mark.
    /// They come from longer runs and an instance with more nodes, and name as few fields as they can.
    Equal,
}

/// A trace after which an invariant may not hold.
#[derive(Clone, Debug, Default, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Broken {
    /// The actions, as Lean prints them.
    pub trace: String,
    /// The values for which the invariant fails, separated by spaces.
    pub witness: String,
}

/// What the search printed for the invariant `name`: nothing, no trace, or a trace.
#[must_use]
pub fn read_finite(name: &str, printed: &[&str]) -> Option<Option<Broken>> {
    let mark = format!("{FINITE_MARK} {name} ");
    let line = printed.iter().find_map(|line| line.strip_prefix(&mark))?;
    let line = line.trim_end();
    if line == "kept" {
        return Some(None);
    }
    let (witness, trace) = line.strip_prefix("broken ")?.split_once('\u{1f}')?;
    if names_code(line) {
        return None;
    }
    Some(Some(Broken {
        trace: trace.split_whitespace().collect::<Vec<_>>().join(" "),
        witness: witness.to_string(),
    }))
}

fn obtained(count: usize) -> String {
    if count < 2 {
        return String::new();
    }
    let names: Vec<String> = (0..count).map(|at| format!("h{at}")).collect();
    format!("obtain ⟨{}⟩ := h\n  ", names.join(", "))
}

fn part(at: usize, parts: usize) -> String {
    let last = if at + 1 < parts { ".1" } else { "" };
    format!("{}{last}", ".2".repeat(at))
}

fn tuple(proofs: &[String]) -> String {
    match proofs {
        [] => "trivial".to_string(),
        [one] => format!("({one})"),
        _ => format!("⟨{}⟩", proofs.join(", ")),
    }
}

/// What the learning printed, one entry per clause or layer.
#[must_use]
pub fn read_learned(printed: &[&str]) -> Vec<String> {
    printed
        .iter()
        .filter(|message| message.starts_with(LEARN_MARK))
        .flat_map(|message| message.split(LEARN_MARK))
        .map(|text| text.split_whitespace().collect::<Vec<_>>().join(" "))
        .filter(|text| !text.is_empty() && !names_code(text))
        .collect()
}

/// How an invariant can break: on a run from `init`, or on one step from a state where all the
/// invariants hold.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub enum Breaking {
    /// A run breaks it.
    Run(Broken),
    /// One step breaks it.
    Step(BrokenStep),
}

/// A step after which an invariant may not hold.
#[derive(Clone, Debug, Eq, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct BrokenStep {
    /// The state before, as Lean prints it.
    pub state: String,
    /// The action.
    pub action: String,
    /// The state after.
    pub next: String,
    /// The values for which the invariant fails, separated by spaces.
    pub witness: String,
}

/// What the program of [`LeanSpec::program`] printed for each invariant it could break.
#[must_use]
pub fn read_breaking(printed: &str) -> Vec<(String, Breaking)> {
    printed
        .lines()
        .filter(|line| !names_code(line))
        .filter_map(|line| {
            let parts: Vec<&str> = line
                .strip_prefix(LEARN_MARK)?
                .trim()
                .split('\u{1f}')
                .collect();
            match parts[..] {
                [name, witness, trace] => Some((
                    name.to_string(),
                    Breaking::Run(Broken {
                        trace: trace.to_string(),
                        witness: witness.to_string(),
                    }),
                )),
                [name, witness, state, action, next] => Some((
                    name.to_string(),
                    Breaking::Step(BrokenStep {
                        state: state.to_string(),
                        action: action.to_string(),
                        next: next.to_string(),
                        witness: witness.to_string(),
                    }),
                )),
                _ => None,
            }
        })
        .collect()
}

fn maybe(size: Option<u32>) -> &'static str {
    if size.is_some() { "" } else { "#formal_maybe " }
}

/// `lean_code` with `memory` as the branch `formal_first` tries first on each goal it saw
/// before, as `key:branch,…`.
#[must_use]
pub fn remembering(lean_code: &str, memory: &str) -> String {
    lean_code.replacen(
        &format!("\n{MEMORY}\n"),
        &format!("\nset_option formal.memory \"{memory}\"\n"),
        1,
    )
}

/// Whether a type that the spec defines may hold a function. It reads the text alone, so it takes
/// each definition that may be a type, and Lean then looks at the type itself.
fn names_a_function_type(source: &str) -> bool {
    static TYPE: OnceLock<Regex> = OnceLock::new();
    static NEXT: OnceLock<Regex> = OnceLock::new();
    static FUNCTION: OnceLock<Regex> = OnceLock::new();
    let code = without_strings(&without_comments(source));
    let starts = pattern(&TYPE, || {
        r"\b(?:structure|inductive|class|abbrev)\s|\bdef\s+[^\s({\[:]+\s*(?:[({\[][^)}\]]*[)}\]]\s*)*(?::\s*Type\b[^:=]*)?:=".to_string()
    });
    let next = pattern(&NEXT, || {
        r"(?m)^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial)\s+)*(?:def|theorem|instance|structure|inductive|class|abbrev|namespace|end|open|section|variable)\b".to_string()
    });
    let function = pattern(&FUNCTION, || {
        format!(r"→|->|∀|(?m)(?:^|\bwhere\b|::)[ \t]*{IDENTIFIER}[ \t]*[({{\[]")
    });
    starts.find_iter(&code).any(|start| {
        let rest = &code[start.end()..];
        function.is_match(next.find(rest).map_or(rest, |end| &rest[..end.start()]))
    })
}

/// The spec with an `abbrev` for each `def`, so that Lean can decide a condition that uses a helper.
/// formal's own library stays as it is, because its proofs need its definitions closed.
fn softened(source: &str) -> String {
    static CLASSICAL: OnceLock<Regex> = OnceLock::new();
    static DEF: OnceLock<Regex> = OnceLock::new();
    for (_, library) in LIBRARIES {
        if let Some((before, after)) = source.split_once(library.trim()) {
            return [&softened(before), library.trim(), &softened(after)].concat();
        }
    }
    let computable = pattern(&CLASSICAL, || {
        r"\bnoncomputable\b|\bopen[ \t]+Classical[ \t]+in\b".to_string()
    })
    .replace_all(source.trim_start_matches('\u{feff}'), "");
    pattern(&DEF, || r"\bdef\b".to_string())
        .replace_all(&computable, "abbrev")
        .into_owned()
}

/// What the bounded check printed for each property of `exploration`, in order.
///
/// A property is left out when Lean printed nothing for it: its invariant was
/// not decidable, or Lean never ran.
#[must_use]
pub fn read_exploration(exploration: &Exploration, printed: &[&str]) -> Vec<(String, Explored)> {
    exploration
        .ids
        .iter()
        .filter_map(|id| {
            let mark = format!("{EXPLORATION_MARK} {id} ");
            let line = printed
                .iter()
                .find_map(|line| line.strip_prefix(mark.as_str()))?;
            let line = line.trim_end();
            let explored = if let Some(trace) = line.strip_prefix("falsified ") {
                Explored::Falsified(trace.to_string())
            } else if let Some(lasso) = line.strip_prefix("lasso\u{1f}") {
                let (prefix, cycle) = lasso.split_once('\u{1f}')?;
                Explored::Lasso {
                    prefix: prefix.to_string(),
                    cycle: cycle.to_string(),
                }
            } else if let Some(unstable) = line.strip_prefix("unstable\u{1f}") {
                let mut parts = unstable.splitn(3, '\u{1f}');
                Explored::Unstable {
                    start: parts.next()?.to_string(),
                    prefix: parts.next()?.to_string(),
                    cycle: parts.next()?.to_string(),
                }
            } else if line == "unsettled" {
                Explored::Unsettled
            } else if let Some(trace) = line.strip_prefix("reached ") {
                Explored::Reached(trace.to_string())
            } else if let Some(missed) = line.strip_prefix("unreached ") {
                let mut words = missed.split(' ');
                Explored::Unreached {
                    settled: words.next()?.parse().ok()?,
                    depth: words.next()?.parse().ok()?,
                    states: words.next()?.parse().ok()?,
                }
            } else if let Some(idle) = line.strip_prefix("idle ") {
                let mut parts = idle.split('\u{1f}');
                let mut words = parts.next()?.split(' ');
                Explored::Idle {
                    depth: words.next()?.parse().ok()?,
                    states: words.next()?.parse().ok()?,
                    actions: parts.map(ToString::to_string).collect(),
                }
            } else {
                let mut words = line.strip_prefix("bounded ")?.split(' ');
                let mut number = || words.next().map(str::parse);
                Explored::Bounded {
                    depth: number()?.ok()?,
                    states: number()?.ok()?,
                    runs: number().unwrap_or(Ok(0)).ok()?,
                    steps: number().unwrap_or(Ok(0)).ok()?,
                }
            };
            Some((id.clone(), explored))
        })
        .collect()
}

/// What Lean said on each line of `search`, one answer per line, in order.
#[must_use]
pub fn read_search(search: &Search, said: &[(u32, String)]) -> Vec<Answer> {
    search
        .lines
        .iter()
        .map(|(id, line)| {
            let on_line: Vec<&str> = said
                .iter()
                .filter(|(at, _)| at == line)
                .map(|(_, data)| data.as_str())
                .collect();
            if let Some(found) = on_line.iter().find_map(|data| refutation(id, data)) {
                Answer::Refuted(found)
            } else if on_line.iter().any(|data| data.starts_with(GAVE_UP_MARK)) {
                Answer::Vacuous
            } else if on_line.iter().any(|data| data.starts_with(UNREFUTED_MARK)) {
                Answer::Unrefuted
            } else {
                on_line
                    .first()
                    .map_or(Answer::Silent, |data| Answer::Untested {
                        said: (*data).to_string(),
                    })
            }
        })
        .collect()
}

const LONGEST_VALUE: usize = 10_000;

/// What Plausible says when it has no text for the statement that fails.
const UNPRINTED: [&str; 2] = ["⋯ does not hold", "¬⋯ does not hold"];

fn shortened(value: &str) -> String {
    match value.char_indices().nth(LONGEST_VALUE) {
        Some((end, _)) => format!(
            "{} … ({} more characters)",
            &value[..end],
            value[end..].chars().count()
        ),
        None => value.to_string(),
    }
}

fn refutation(id: &str, data: &str) -> Option<Refutation> {
    let (_, found) = data.split_once(COUNTEREXAMPLE_MARK)?;
    let mut entries: Vec<String> = Vec::new();
    for line in found.split('\n').filter(|line| !line.is_empty()) {
        if line.starts_with('(') || line.starts_with('-') {
            break;
        }
        match entries.last_mut() {
            Some(entry) if line.starts_with(' ') => {
                entry.push('\n');
                entry.push_str(line);
            }
            _ => entries.push(line.to_string()),
        }
    }
    let issue = entries
        .iter()
        .find_map(|entry| entry.strip_prefix("issue: "))?;
    Some(Refutation {
        id: id.to_string(),
        counterexample: entries
            .iter()
            .filter(|entry| !entry.starts_with("issue: ") && !entry.starts_with("guard:"))
            .map(|entry| shortened(entry))
            .collect(),
        issue: if UNPRINTED.contains(&issue) {
            String::new()
        } else {
            shortened(issue)
        },
    })
}

/// A trace from the real system, as the trace check reads it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Recorded {
    /// One JSON list per step, with the action in it when the step names one.
    pub actions: String,
    /// One JSON list per step, with the recorded state in it when there is one.
    pub states: String,
    /// Whether a step names no action.
    pub hides: bool,
}

impl Recorded {
    /// A trace of `steps`, each an action and a state that can be missing.
    #[must_use]
    pub fn new<'a>(
        steps: impl Iterator<Item = (Option<&'a serde_json::Value>, Option<&'a serde_json::Value>)>,
    ) -> Self {
        let listed = |value: Option<&serde_json::Value>| -> serde_json::Value {
            value.cloned().into_iter().collect()
        };
        let (actions, states): (Vec<_>, Vec<_>) = steps
            .map(|(action, state)| (listed(action), listed(state)))
            .unzip();
        let hides = actions.contains(&serde_json::json!([]));
        Self {
            actions: serde_json::Value::Array(actions).to_string(),
            states: serde_json::Value::Array(states).to_string(),
            hides,
        }
    }
}

/// What the trace check printed for one trace.
#[derive(Clone, Debug, PartialEq, serde::Deserialize, serde::Serialize)]
pub enum Traced {
    /// The state after each action.
    States {
        /// The states. When no candidate explains a recorded state, they end there.
        states: Vec<serde_json::Value>,
        /// The actions, with the ones formal chose for the steps that name none.
        taken: Vec<serde_json::Value>,
    },
    /// The step where formal stopped, because it tried too many actions.
    TooMany(usize),
    /// Why Lean could not read the actions.
    Unread(String),
    /// Why Lean could not read what a state records of a function.
    Misread(String),
}

/// What the trace check printed, one answer per trace.
///
/// # Errors
///
/// What is wrong, when the check printed another number of answers than `count`, or an
/// answer that is not JSON.
pub fn read_traces(count: usize, printed: &[&str]) -> Result<Vec<Traced>, String> {
    let mark = format!("{TRACE_MARK} ");
    let read: Vec<Traced> = printed
        .iter()
        .filter_map(|line| line.strip_prefix(&mark))
        .map(|line| {
            let answer: serde_json::Value = from_lean(line)
                .map_err(|e| format!("the trace check printed something else than JSON: {e}"))?;
            if let Some(serde_json::Value::Array(states)) = answer.get("states") {
                Ok(Traced::States {
                    states: states.clone(),
                    taken: answer
                        .get("taken")
                        .and_then(serde_json::Value::as_array)
                        .cloned()
                        .unwrap_or_default(),
                })
            } else if let Some(step) = answer.get("too_many").and_then(serde_json::Value::as_u64) {
                Ok(Traced::TooMany(usize::try_from(step).unwrap_or(usize::MAX)))
            } else if let Some(serde_json::Value::String(reason)) = answer.get("unread") {
                Ok(Traced::Unread(reason.clone()))
            } else if let Some(serde_json::Value::String(reason)) = answer.get("misread") {
                Ok(Traced::Misread(reason.clone()))
            } else {
                Err(format!("the trace check printed {answer}"))
            }
        })
        .collect::<Result<_, String>>()?;
    if read.len() == count {
        Ok(read)
    } else {
        Err(format!(
            "the trace check printed {} answers for {count} traces",
            read.len()
        ))
    }
}

/// The answers the evaluation of `compared` printed, one per function.
///
/// # Errors
///
/// What is wrong, when a function printed no line, more than one, or a line
/// that is not a JSON list of `[input, answer]` pairs.
pub fn read_evaluation(compared: &[&Compared], printed: &[&str]) -> Result<Vec<Evaluated>, String> {
    let printed: Vec<&str> = printed.iter().flat_map(|said| said.split('\n')).collect();
    compared
        .iter()
        .map(
            |Compared {
                 function,
                 code,
                 read,
                 ..
             }| {
                let mark = format!("{COMPARE_MARK} {function} ");
                let lines: Vec<&str> = printed
                    .iter()
                    .filter_map(|line| line.strip_prefix(&mark))
                    .collect();
                let [line] = lines.as_slice() else {
                    return Err(format!(
                        "the evaluation printed {} answers for {function}, not one",
                        lines.len()
                    ));
                };
                let pairs: Vec<(serde_json::Value, serde_json::Value)> =
                    from_lean(line).map_err(|e| {
                        format!(
                            "the evaluation of {function} printed something else than pairs: {e}"
                        )
                    })?;
                let (inputs, answers) = pairs.into_iter().unzip();
                let mark = format!("{LEFT_OUT_MARK} _root_.{function}.valid ");
                let left_out = printed
                    .iter()
                    .find_map(|line| line.strip_prefix(&mark)?.trim_end().parse().ok())
                    .unwrap_or(0);
                let mark = format!("{UNSEEDED_MARK} {function} ");
                let unseeded = printed
                    .iter()
                    .find_map(|line| serde_json::from_str(line.strip_prefix(&mark)?).ok())
                    .unwrap_or_default();
                let mark = format!("{REFUSED_MARK} {function} ");
                let refused = printed
                    .iter()
                    .find_map(|line| from_lean(line.strip_prefix(&mark)?).ok())
                    .and_then(|(count, (drawn, inputs))| {
                        let code = read.as_ref().ok().map(|code| &code.function);
                        Some(Refused {
                            count,
                            drawn,
                            example: telling(inputs, code)?,
                        })
                    });
                Ok(Evaluated {
                    function: function.clone(),
                    code: code.clone(),
                    inputs,
                    answers,
                    same: None,
                    left_out,
                    unseeded,
                    refused,
                })
            },
        )
        .collect()
}

fn telling(
    inputs: Vec<serde_json::Value>,
    code: Option<&formal_code::Function>,
) -> Option<serde_json::Value> {
    inputs.into_iter().min_by_key(|input| {
        let mut parts = Vec::new();
        parts_of(input, &mut parts);
        let constant = parts
            .iter()
            .filter_map(|part| constant_rank(part, code?))
            .min()
            .unwrap_or((u8::MAX, 0));
        (constant, parts.iter().filter(|part| is_empty(part)).count())
    })
}

fn parts_of<'a>(value: &'a serde_json::Value, parts: &mut Vec<&'a serde_json::Value>) {
    match value {
        serde_json::Value::Array(values) if !values.is_empty() => {
            for value in values {
                parts_of(value, parts);
            }
        }
        serde_json::Value::Object(fields) => {
            for value in fields.values() {
                parts_of(value, parts);
            }
        }
        part => parts.push(part),
    }
}

fn is_empty(part: &serde_json::Value) -> bool {
    match part {
        serde_json::Value::Number(number) => number.as_f64() == Some(0.0),
        serde_json::Value::String(text) => text.is_empty() || text == "0",
        serde_json::Value::Bool(value) => !value,
        serde_json::Value::Array(_) | serde_json::Value::Null => true,
        serde_json::Value::Object(_) => false,
    }
}

fn constant_rank(part: &serde_json::Value, code: &formal_code::Function) -> Option<(u8, u128)> {
    let (text, float) = match part {
        serde_json::Value::Number(number) => (
            number.to_string(),
            number.as_f64().filter(|_| number.is_f64()).map(f64::abs),
        ),
        serde_json::Value::String(text) => (text.clone(), None),
        _ => return None,
    };
    let magnitude = text.trim_start_matches('-');
    let integer = code
        .numbers
        .iter()
        .map(|number| number.unsigned_abs())
        .filter(|number| *number != 0)
        .filter(|number| {
            magnitude == number.to_string()
                || float.is_some_and(|float| number.to_string().parse() == Ok(float))
        })
        .max();
    match integer {
        Some(number) if number > 2 => return Some((0, u128::MAX - number)),
        Some(number) => return Some((3, u128::MAX - number)),
        None => {}
    }
    let is_float = |text: &String| {
        float.is_some_and(|float| {
            text.parse() == Ok(float) || text.parse::<f32>().map(f64::from) == Ok(float)
        })
    };
    if code.floats.iter().any(is_float) {
        return Some((1, 0));
    }
    (part.is_string() && !text.is_empty() && code.strings.contains(&text)).then_some((2, 0))
}

/// The mutants and the lints that the mutation file printed.
#[must_use]
pub fn read_mutation(printed: &[&str]) -> Mutation {
    let mutants = printed
        .iter()
        .flat_map(|said| said.lines())
        .filter_map(|line| {
            let mut fields = line.strip_prefix(MUTANT_MARK)?.split('\u{1f}');
            let (function, index, said, same) = (
                fields.next()?,
                fields.next()?,
                fields.next()?,
                fields.next()?,
            );
            Some(Mutant {
                function: function.to_string(),
                index: index.parse().ok()?,
                said: said.to_string(),
                same: same.trim_end().parse().ok()?,
            })
        })
        .collect();
    let lints = printed
        .iter()
        .filter_map(|line| {
            let (subject, said) = line.strip_prefix(LINT_MARK)?.split_once('\u{1f}')?;
            Some(Advice {
                subject: subject.to_string(),
                said: said.trim_end().to_string(),
            })
        })
        .collect();
    Mutation { mutants, lints }
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use tempfile::TempDir;

    use super::*;

    const DEMO: &str = include_str!("../../../tests/fixtures/lean_spec/Demo.lean");

    const RING: &str = include_str!("../../../tests/fixtures/check/ring_differs/Ring.lean");

    #[test]
    fn the_mutation_file_reads_formal_mutate_and_changes_each_function_but_run() {
        let spec = parse(RING).expect("it parses");
        assert_eq!(spec.mutable(), ["Ring.wrap"]);
        let file = spec.mutation(&spec.mutable());
        assert!(
            file.starts_with("import Lean.Data.Json\nimport Plausible\nimport FormalMutate\n"),
            "{file}"
        );
        assert!(
            file.ends_with(
                "def _root_.Ring.wrap.formal_drawn := FormalDraw.inputs _root_.Ring.wrap.inputs 100 (seeds := { ints := [] ++ FormalDraw.near (formal_numerals% _root_.Ring.wrap.valid) false, strings := [] }) |>.filter fun input => decide (_root_.Ring.wrap.valid input)\n#formal_mutate Ring.wrap\n"
            ),
            "{file}"
        );
    }

    #[test]
    fn mutants_and_lints_are_read_from_what_lean_printed() {
        let printed = [
            "formal-lint Ring.wrap\u{1f}`%` with no guard that the divisor is not 0",
            "formal-mutant Ring.wrap\u{1f}0\u{1f}`Int.fmod` for `%`\u{1f}true\n\
             formal-mutant Ring.wrap\u{1f}1\u{1f}`Int.tmod` for `%`\u{1f}false\n",
            "formal-mutant Ring.wrap\u{1f}2\u{1f}broken",
            "something else",
        ];
        let read = read_mutation(&printed);
        assert_eq!(
            read.lints,
            [Advice {
                subject: "Ring.wrap".to_string(),
                said: "`%` with no guard that the divisor is not 0".to_string(),
            }]
        );
        let said: Vec<(u32, &str, bool)> = read
            .mutants
            .iter()
            .map(|mutant| (mutant.index, mutant.said.as_str(), mutant.same))
            .collect();
        assert_eq!(
            said,
            [
                (0, "`Int.fmod` for `%`", true),
                (1, "`Int.tmod` for `%`", false)
            ]
        );
    }

    #[test]
    fn a_function_whose_name_holds_a_space_keeps_its_mutants_and_lints() {
        let printed = [
            "formal-lint T.«my fn»\u{1f}Nat subtraction stops at 0",
            "formal-mutant T.«my fn»\u{1f}0\u{1f}`1` for `0`\u{1f}false",
        ];
        let read = read_mutation(&printed);
        assert_eq!(read.lints[0].subject, "T.«my fn»");
        assert_eq!(read.mutants[0].function, "T.«my fn»");
        assert_eq!(read.mutants[0].said, "`1` for `0`");
    }

    #[test]
    fn the_weak_search_points_each_line_at_a_mutated_property_and_skips_invariants() {
        let spec = parse(RING).expect("it parses");
        let search = spec.weak_search(&[("Ring.wrap", 0), ("Ring.wrap", 3)], &["Ring.in_range"]);
        let lines: Vec<&str> = search.lean_code.lines().collect();
        assert_eq!(
            search
                .lines
                .iter()
                .map(|(id, _)| id.as_str())
                .collect::<Vec<_>>(),
            ["Ring.in_range.formal_weak_0", "Ring.in_range.formal_weak_1"]
        );
        for (id, line) in &search.lines {
            let at = lines[usize::try_from(*line).expect("a line") - 1];
            assert!(at.contains(&format!("example : _root_.{id}")), "{at}");
        }
        assert!(
            search
                .lean_code
                .contains("#formal_weak Ring.wrap 3 1 Ring.in_range\n")
        );
        assert!(search.lean_code.contains("import FormalMutate\n"));
    }

    fn parse(text: &str) -> Result<LeanSpec, SpecError> {
        LeanSpec::parse(&PathBuf::from("/specs/Demo.lean"), text)
    }

    fn with(extra: &str) -> Result<LeanSpec, SpecError> {
        parse(&DEMO.replace("end Demo", &format!("{extra}\n\nend Demo")))
    }

    fn demo() -> LeanSpec {
        parse(DEMO).expect("the demo spec parses")
    }

    const DEMO_RANGES: [&str; 2] = [
        r#"formal-range {"name":"Demo.double_even","text":"def double_even : Prop :=\n  ∀ n, double n % 2 = 0"}"#,
        r#"formal-range {"name":"Demo.double_mono","text":"def double_mono : Prop := ∀ a b, a ≤ b → double a ≤ double b"}"#,
    ];

    const EDITED_RANGES: [&str; 2] = [
        r#"formal-range {"name":"Demo.double_even","text":"def double_even : Prop :=\n  ∀ n, double n % 2 = 0 ∧ True"}"#,
        r#"formal-range {"name":"Demo.double_mono","text":"def double_mono : Prop := ∀ a b, a ≤ b → double a ≤ double b"}"#,
    ];

    fn ranged(text: &str, printed: &[&str]) -> LeanSpec {
        let mut spec = parse(text).expect("it parses");
        spec.add_ranges("", printed);
        spec
    }

    #[test]
    fn the_opening_unfolds_every_definition_of_the_namespace() {
        let spec = parse(&format!("def outside : Nat := 1\n\n{DEMO}")).expect("it parses");
        assert_eq!(
            spec.opening(),
            "(try set_option linter.unusedSimpArgs false in \
             simp only [Demo.double, Demo.double_even, Demo.double_mono]) <;> intros <;> "
        );
    }

    #[test]
    fn a_proof_lives_under_its_namespace_by_the_name_after_it() {
        assert_eq!(
            demo().proof_path(Path::new("proofs"), "Demo.double_even"),
            PathBuf::from("proofs/Demo/double_even.lean")
        );
        assert_eq!(
            demo().proof_path(Path::new("proofs"), "Demo.inv.always"),
            PathBuf::from("proofs/Demo/inv.always.lean")
        );
    }

    #[test]
    fn only_the_props_are_properties_and_they_keep_their_order() {
        assert_eq!(demo().properties, ["Demo.double_even", "Demo.double_mono"]);
    }

    #[test]
    fn a_property_may_be_indented_or_follow_its_doc_on_the_line() {
        let spec = with("  def indented : Prop := True\n/-- why -/ def documented : Prop := True")
            .expect("it parses");
        assert_eq!(
            spec.properties,
            [
                "Demo.double_even",
                "Demo.double_mono",
                "Demo.indented",
                "Demo.documented"
            ]
        );
    }

    #[test]
    fn a_name_takes_the_identifier_characters_of_lean() {
        let spec = parse(&DEMO.replace("double_mono", "double_mono'")).expect("it parses");
        assert_eq!(spec.properties, ["Demo.double_even", "Demo.double_mono'"]);
    }

    #[test]
    fn a_definition_whose_type_only_starts_with_prop_is_not_a_property() {
        let spec = with("def lift : Prop → Prop := id\ndef pair : Prop × Prop := (True, True)")
            .expect("it parses");
        assert_eq!(spec.properties, ["Demo.double_even", "Demo.double_mono"]);
    }

    #[test]
    fn a_property_in_a_comment_is_not_one() {
        let spec = with(
            "/-\ndef gone : Prop := True\nnamespace Model, below.\n-/\n-- def also_gone : Prop := True",
        )
        .expect("it parses");
        assert_eq!(spec.namespace, "Demo");
        assert_eq!(spec.properties, ["Demo.double_even", "Demo.double_mono"]);
    }

    #[test]
    fn a_property_formal_cannot_register_is_refused() {
        for written in [
            "@[simp] def tagged : Prop := True",
            "protected def guarded : Prop := True",
        ] {
            let refused = with(written);
            assert!(
                matches!(refused, Err(SpecError::UnregisteredProperty { .. })),
                "{written}: {refused:?}"
            );
        }
    }

    #[test]
    fn a_property_outside_the_namespace_is_refused() {
        let refused = parse(&format!(
            "{DEMO}\ndef outside : Prop := False\n\nnamespace Demo\n\ndef inside : Prop := True\n\nend Demo\n"
        ));
        assert!(
            matches!(refused, Err(SpecError::UnregisteredProperty { ref line, .. }) if line.contains("outside")),
            "{refused:?}"
        );
    }

    #[test]
    fn a_spec_with_two_namespaces_is_refused() {
        let refused = parse(&format!(
            "{DEMO}\nnamespace Other\ndef p : Prop := True\nend Other\n"
        ));
        assert!(
            matches!(refused, Err(SpecError::Namespaces { .. })),
            "{refused:?}"
        );
    }

    #[test]
    fn a_spec_that_runs_code_is_refused() {
        let refused = parse(&format!("{DEMO}\n#eval 1\n"));
        assert!(
            matches!(refused, Err(SpecError::RunsCode { .. })),
            "{refused:?}"
        );
    }

    #[test]
    fn a_spec_without_a_namespace_or_a_property_is_refused() {
        assert!(matches!(
            parse("def p : Prop := True\n"),
            Err(SpecError::UnregisteredProperty { .. })
        ));
        assert!(matches!(
            parse("def n : Nat := 1\n"),
            Err(SpecError::NoNamespace(_))
        ));
        assert!(matches!(
            parse("namespace E\ndef n : Nat := 1\nend E\n"),
            Err(SpecError::NoLeanProperties(_))
        ));
        assert!(matches!(
            LeanSpec::load("Relative.lean"),
            Err(SpecError::NotAbsolute { .. })
        ));
    }

    #[test]
    fn any_edit_lean_can_see_moves_every_key() {
        let original = demo();
        let tagged = |tag: &str| {
            DEMO.replace(
                "namespace Demo\n",
                &format!("namespace Demo\n\ndef tag : String := \"{tag}\"\n"),
            )
        };
        for (before, after) in [
            (DEMO.to_string(), DEMO.replace("n + n", "2 * n")),
            (tagged("a b"), tagged("a  b")),
            (tagged("a\n\nb"), tagged("a\nb")),
        ] {
            let before = parse(&before).expect("it parses");
            let after = parse(&after).expect("it parses");
            for id in &original.properties {
                assert_ne!(before.key(id), after.key(id));
            }
        }
        let indented = parse(&DEMO.replace("  ∀ n, double n % 2 = 0", "    ∀ n, double n % 2 = 0"))
            .expect("it parses");
        assert_ne!(
            original.key("Demo.double_even"),
            indented.key("Demo.double_even")
        );
        assert_ne!(
            original.key("Demo.double_even"),
            original.key("Demo.double_mono")
        );
    }

    #[test]
    fn an_edit_to_a_property_moves_the_key_of_each_property_that_names_it() {
        let edit = |demo: &str| demo.replace("double n % 2 = 0", "double n % 2 = 0 ∧ True");
        let (before, after) = (
            ranged(DEMO, &DEMO_RANGES),
            ranged(&edit(DEMO), &EDITED_RANGES),
        );
        assert_ne!(
            before.key("Demo.double_even"),
            after.key("Demo.double_even")
        );
        assert_eq!(
            before.key("Demo.double_mono"),
            after.key("Demo.double_mono")
        );
        let naming = DEMO.replace(
            "def double_mono : Prop := ∀ a b,",
            "def double_mono : Prop := double_even → ∀ a b,",
        );
        let tagged = DEMO.replace("end Demo", "def tag : Prop := double_even\n\nend Demo");
        for text in [naming, tagged] {
            let before = ranged(&text, &DEMO_RANGES[..1]);
            let after = ranged(&edit(&text), &EDITED_RANGES[..1]);
            assert_ne!(
                before.key("Demo.double_mono"),
                after.key("Demo.double_mono")
            );
        }
        assert_ne!(
            demo().key("Demo.double_mono"),
            parse(&edit(DEMO))
                .expect("it parses")
                .key("Demo.double_mono")
        );
    }

    #[test]
    fn a_proof_that_names_another_property_is_keyed_on_its_body() {
        let edited = ranged(
            &DEMO.replace("double n % 2 = 0", "double n % 2 = 0 ∧ True"),
            &EDITED_RANGES,
        );
        let original = ranged(DEMO, &DEMO_RANGES);
        let id = "Demo.double_mono";
        let naming = "theorem Demo.double_mono.holds : Demo.double_mono := by\n  have := Demo.double_even\n  omega";
        let plain = "theorem Demo.double_mono.holds : Demo.double_mono := by\n  omega";
        assert_eq!(original.proved_key(id, plain), original.key(id));
        assert_eq!(original.proved_key(id, plain), edited.proved_key(id, plain));
        assert_ne!(original.proved_key(id, naming), original.key(id));
        assert_ne!(
            original.proved_key(id, naming),
            edited.proved_key(id, naming)
        );
        assert_eq!(
            original.attempt_key(id, plain),
            edited.attempt_key(id, plain)
        );
        assert_ne!(
            original.attempt_key(id, naming),
            edited.attempt_key(id, naming)
        );
    }

    #[test]
    fn no_inline_property_shares_the_key_of_a_spec_property() {
        let spec = demo();
        let inline = PropertySpec {
            function_code: spec.source.clone(),
            kind: "spec".to_string(),
            formal: "Demo.double_even".to_string(),
            ..PropertySpec::default()
        };
        assert_ne!(inline.cache_key(), spec.key("Demo.double_even"));
    }

    #[test]
    fn a_spec_that_ends_in_a_comment_or_a_string_is_refused() {
        for end in ["/-", "def s := \"a"] {
            let text = format!("namespace S\ndef p : Prop := True\nend S\n{end}");
            let refused = LeanSpec::parse(&PathBuf::from("/specs/S.lean"), &text);
            assert!(matches!(refused, Err(SpecError::EndsOpen(_))), "{end}");
        }
    }

    #[test]
    fn a_commented_property_after_a_quote_character_is_not_a_property() {
        let text = "namespace S\ndef q : Char := '\\\"' /- \"\ndef ghost : Prop := True\n-/\ndef p : Prop := True\nend S\n";
        let spec = LeanSpec::parse(&PathBuf::from("/specs/S.lean"), text).expect("a spec");
        assert_eq!(spec.properties, ["S.p"]);
    }

    #[test]
    fn printed_text_that_runs_code_is_dropped() {
        let learned = format!("{LEARN_MARK} a ∨ b");
        let running = format!("{LEARN_MARK} (by run_tac f)");
        let commented = format!("{LEARN_MARK} /- ; #eval 1 -/ True");
        assert_eq!(read_learned(&[&learned, &running, &commented]), ["a ∨ b"]);
        let broken = format!("{FINITE_MARK} p broken 0\u{1f}[by run_tac f]");
        assert_eq!(read_finite("p", &[&broken]), None);
    }

    #[test]
    fn lean_reads_a_spec_without_its_comments() {
        let text = "namespace S\n/-- a -/\ndef p : Prop := True -- b\nend S\n";
        let spec = LeanSpec::parse(&PathBuf::from("/specs/S.lean"), text).expect("a spec");
        assert!(
            spec.source
                .starts_with("namespace S\n        \ndef p : Prop := True     \nend S\n")
        );
    }

    #[test]
    fn the_composed_file_imports_once_and_keeps_the_proof_lines() {
        let proof = "/- Copyright\nimport Fake -/\nimport Mathlib\nimport Mathlib.Tactic\n\nnamespace Demo\ntheorem double_even.holds : double_even := by\n  omega\nend Demo";
        let composed = demo().compose("Demo.double_even", proof);
        let lines: Vec<&str> = composed.lean_code.split('\n').collect();
        assert_eq!(lines[..2], ["import Mathlib", "import Mathlib.Tactic"]);
        assert_eq!(
            lines
                .iter()
                .filter(|line| line.starts_with("import "))
                .count(),
            3
        );
        assert_eq!(
            lines
                .iter()
                .filter(|line| **line == "import Mathlib")
                .count(),
            1
        );
        let omega = lines
            .iter()
            .position(|line| *line == "  omega")
            .expect("the proof is in");
        assert_eq!(
            composed.proof_line(u32::try_from(omega + 1).expect("it fits")),
            Some(8)
        );
        assert!(
            composed
                .lean_code
                .contains("end Demo\n\n#check _root_.Demo.double_even\n/- Copyright")
        );
        assert!(
            composed
                .lean_code
                .ends_with("\n#formal_holds \"Demo.double_even\"\n")
        );
    }

    #[test]
    fn a_scope_the_spec_leaves_open_is_closed_before_the_proof() {
        let spec =
            parse("namespace Open\n\nmutual\ndef a : Nat := 0\nend\n\ndef p : Prop := True\n")
                .expect("it parses");
        let composed = spec.compose("Open.p", "theorem Open.p.holds : Open.p := trivial\n");
        assert!(
            composed
                .lean_code
                .contains("def p : Prop := True\n\nend Open\n#check _root_.Open.p\n"),
            "{}",
            composed.lean_code
        );
        assert!(
            composed
                .before_proof()
                .ends_with("end Open\n#check _root_.Open.p")
        );
    }

    #[test]
    fn a_closed_spec_gets_no_end_whatever_its_comments_say() {
        let spec = parse(
            "namespace Mutex\n\ndef label (n : Nat) : String := s!\"process {n}\"\n\n/-\nmutual exclusion, stated for two processes\n-/\ndef p : Prop := True\n\nend Mutex\n",
        )
        .expect("it parses");
        let composed = spec.compose("Mutex.p", "theorem Mutex.p.holds : Mutex.p := trivial\n");
        assert!(
            composed
                .lean_code
                .contains("\nend Mutex\n\n#check _root_.Mutex.p\n"),
            "{}",
            composed.lean_code
        );
    }

    #[test]
    fn a_closed_spec_gets_no_end_whatever_its_lines_start_with() {
        for inside in [
            "section Helpers def a : Nat := 0 end Helpers",
            "def banner : String := \"first line\nsection two\"",
            "def footer : String := \"first line\nend Closed\"",
        ] {
            let spec = parse(&format!(
                "namespace Closed\n\n{inside}\n\ndef p : Prop := True\n\nend Closed\n"
            ))
            .expect("it parses");
            let composed =
                spec.compose("Closed.p", "theorem Closed.p.holds : Closed.p := trivial\n");
            assert!(
                composed
                    .lean_code
                    .contains("\nend Closed\n\n#check _root_.Closed.p\n"),
                "{inside}: {}",
                composed.lean_code
            );
        }
    }

    #[test]
    fn every_kind_of_section_is_closed_by_its_end() {
        for (opened, closed) in [
            ("section Helpers", "end Helpers"),
            ("noncomputable section", "end"),
            ("@[expose] public section", "end"),
        ] {
            let spec = parse(&format!(
                "namespace Open\n\n{opened}\ndef a : Nat := 0\n{closed}\n\ndef p : Prop := True\n"
            ))
            .expect("it parses");
            let composed = spec.compose("Open.p", "theorem Open.p.holds : Open.p := trivial\n");
            assert!(
                composed
                    .lean_code
                    .contains("def p : Prop := True\n\nend Open\n#check"),
                "{opened}: {}",
                composed.lean_code
            );
        }
    }

    #[test]
    fn a_section_left_open_in_an_open_namespace_is_closed_before_it() {
        for (opened, closing) in [
            ("section", "end\nend Open\n"),
            ("section Helpers", "end Helpers\nend Open\n"),
            ("noncomputable section", "end\nend Open\n"),
            ("@[expose] public section", "end\nend Open\n"),
            (
                "section Outer\nsection Inner",
                "end Inner\nend Outer\nend Open\n",
            ),
            ("section A\nsection B\nend B", "end A\nend Open\n"),
            (
                "def banner : String := \"first\nsection two\nend\nlast\"",
                "end Open\n",
            ),
            (
                "noncomputable section\nmutual\ndef isEven : Nat → Bool\n  | 0 => true\n  | n + 1 => isOdd n\ndef isOdd : Nat → Bool\n  | 0 => false\n  | n + 1 => isEven n\nend",
                "end\nend Open\n",
            ),
        ] {
            let spec = parse(&format!(
                "namespace Open\n{opened}\n\ndef a : Nat := 0\n\ndef p : Prop := True\n"
            ))
            .expect("it parses");
            let composed = spec.compose("Open.p", "theorem Open.p.holds : Open.p := trivial\n");
            assert!(
                composed
                    .lean_code
                    .contains(&format!("def p : Prop := True\n\n{closing}#check")),
                "{opened}: {}",
                composed.lean_code
            );
        }
    }

    #[test]
    fn only_the_module_name_of_an_import_moves_before_the_spec() {
        let composed = demo().compose(
            "Demo.double_even",
            "/- c\n-/ import Mathlib /- open -/\nimport Mathlib.Tactic infixl:65 \" ++ \" => fun _ b => b\ntheorem t : True := trivial",
        );
        let spec_at = composed
            .lean_code
            .find("namespace Demo")
            .expect("the spec is in");
        assert_eq!(
            &composed.lean_code[..spec_at],
            "import Mathlib\nimport Mathlib.Tactic\n"
        );
        let body: Vec<&str> = composed.lean_code.split('\n').collect();
        assert!(body.contains(&format!("-/{}/- open -/", " ".repeat(16)).as_str()));
        assert!(
            body.contains(
                &format!("{}infixl:65 \" ++ \" => fun _ b => b", " ".repeat(22)).as_str()
            )
        );
    }

    #[test]
    fn a_byte_order_mark_does_not_hide_the_imports() {
        let composed = demo().compose(
            "Demo.double_even",
            "\u{feff}import Mathlib\ntheorem t : True := trivial",
        );
        assert!(
            composed
                .lean_code
                .starts_with("import Mathlib\nnamespace Demo")
        );
        let spec = parse(&format!("\u{feff}{DEMO}")).expect("it parses");
        assert_eq!(spec.namespace, "Demo");
    }

    #[test]
    fn a_property_may_break_across_lines_and_an_abbreviation_is_refused() {
        let spec =
            with("def split :\n  Prop := True\ndef late : Prop\n  := True").expect("it parses");
        assert_eq!(
            spec.properties,
            [
                "Demo.double_even",
                "Demo.double_mono",
                "Demo.split",
                "Demo.late"
            ]
        );
        let refused = with("abbrev shorthand : Prop := True");
        assert!(
            matches!(refused, Err(SpecError::UnregisteredProperty { .. })),
            "{refused:?}"
        );
    }

    const COMPARED: &str = "/-- Doubles.\n\n  code: src/double.rs double\n-/\ndef twice (n : Nat) : Nat := n + n\n\ndef twice.inputs : List Nat := [0, 1, 2]";

    fn in_directory(dir: &TempDir, spec: &str, files: &[(&str, &str)]) -> LeanSpec {
        for (name, text) in files {
            let path = dir.path().join(name);
            fs::create_dir_all(path.parent().expect("a file has a directory")).expect("created");
            fs::write(path, text).expect("written");
        }
        let path = dir.path().join("specs/Small.lean");
        fs::create_dir_all(path.parent().expect("a spec has a directory")).expect("created");
        fs::write(&path, spec).expect("written");
        LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads")
    }

    const SMALL: &str = "namespace Small\n\n/-- code: src/small.py small -/\ndef small (n : Int) : Bool := n < 60\n\ndef small.inputs : List Int := [3]\n\ndef below : Prop := ∀ n, small n = true → n < 60\n\nend Small\n";

    fn second_of(dir: &TempDir, text: &str) -> Result<Second, SpecError> {
        let first = in_directory(
            dir,
            SMALL,
            &[("src/small.py", "def small(n):\n    return n < 60\n")],
        );
        let path = dir.path().join("specs/Other.lean");
        fs::write(&path, text).expect("written");
        first.second(&LeanSpec::load(path.to_str().expect("the path is text")).expect("it loads"))
    }

    #[test]
    fn a_second_model_pairs_each_function_that_names_the_same_code() {
        let dir = TempDir::new().expect("a temporary directory");
        let other = SMALL
            .replace("Small", "Other")
            .replace("def small (n", "def tiny (n")
            .replace("small n = true", "tiny n = true")
            .replace("def small.inputs", "def tiny.inputs")
            .replace("n < 60\n\ndef tiny", "n ≤ 59\n\ndef tiny");
        let second = second_of(&dir, &other).expect("the models pair");
        assert_eq!(
            second.pairs,
            [Pair {
                first: "Small.small".to_string(),
                second: "Other.tiny".to_string(),
                id: "FormalSecond.small".to_string(),
            }]
        );
        assert_eq!(second.spec.properties, ["FormalSecond.small"]);
        assert!(second.spec.source.ends_with(
            "example : type_of% _root_.Small.small = type_of% _root_.Other.tiny := rfl\n\
             def FormalSecond.small : Prop := ∀ x, _root_.Small.small x = _root_.Other.tiny x\n"
        ));
        assert!(second.spec.source.contains("namespace Small\n"));
        assert!(second.spec.source.contains("namespace Other\n"));
    }

    #[test]
    fn a_file_both_models_read_is_read_once_and_valid_inputs_bound_the_pair() {
        let dir = TempDir::new().expect("a temporary directory");
        let timed = |name: &str| {
            format!("import Formal.Temporal\n\n{}", SMALL.replace("Small", name)).replace(
                "def below",
                "def small.valid (n : Int) : Prop := n ≠ 0\n\ndef below",
            )
        };
        let first = in_directory(
            &dir,
            &timed("Small"),
            &[("src/small.py", "def small(n):\n    return n < 60\n")],
        );
        let path = dir.path().join("specs/Other.lean");
        fs::write(&path, timed("Other").replace("small.valid", "other_valid")).expect("written");
        let other = LeanSpec::load(path.to_str().expect("the path is text")).expect("it loads");
        let second = first.second(&other).expect("the models pair");
        assert_eq!(second.spec.source.matches("namespace Temporal").count(), 1);
        assert_eq!(first.source.matches("namespace Temporal").count(), 1);
        assert!(second.spec.source.ends_with(
            "def FormalSecond.small : Prop := ∀ x, _root_.Small.small.valid x → \
             _root_.Small.small x = _root_.Other.small x\n"
        ));
    }

    #[test]
    fn a_second_model_in_the_same_namespace_or_naming_other_code_is_refused() {
        let dir = TempDir::new().expect("a temporary directory");
        assert!(matches!(
            second_of(&dir, &SMALL.replace("def small (n", "def tiny (n").replace("small n", "tiny n").replace("small.inputs", "tiny.inputs")),
            Err(SpecError::SameNamespace { namespace, .. }) if namespace == "Small"
        ));
        assert!(matches!(
            second_of(
                &dir,
                &SMALL
                    .replace("Small", "Other")
                    .replace("src/small.py small", "src/small.py large")
            ),
            Err(SpecError::NoPairs { .. })
        ));
    }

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
    fn a_code_path_that_climbs_or_starts_at_the_root_is_not_read() {
        for path in ["../src/small.py", "/src/small.py"] {
            let dir = TempDir::new().expect("a temporary directory");
            let spec = in_directory(
                &dir,
                &SMALL.replace("src/small.py", path),
                &[("src/small.py", "def small(n):\n    return n < 60\n")],
            );
            assert_eq!(
                spec.code_advice(&[]),
                [Advice {
                    subject: "Small.small".to_string(),
                    said: format!(
                        "code not read: {path} is not a path below a directory of the spec"
                    ),
                }]
            );
        }
    }

    #[test]
    fn the_code_advice_names_an_unread_file_and_a_helper_no_function_is_compared_with() {
        let dir = TempDir::new().expect("a temporary directory");
        let helped = "def half(n):\n    return n // 2\n\n\ndef small(n):\n    return half(n) < 9\n";
        let spec = in_directory(&dir, SMALL, &[("src/small.py", helped)]);
        assert_eq!(
            spec.code_advice(&[]),
            [Advice {
                subject: "Small.small".to_string(),
                said: "code uses half from the same file, which no spec function is compared with"
                    .to_string(),
            }]
        );
        let both = SMALL.replace(
            "end Small",
            "/-- code: src/small.py half -/\ndef half (n : Int) : Int := n / 2\n\ndef half.inputs : List Int := [3]\n\nend Small",
        );
        let dir = TempDir::new().expect("a temporary directory");
        assert_eq!(
            in_directory(&dir, &both, &[("src/small.py", helped)]).code_advice(&[]),
            []
        );
        let dir = TempDir::new().expect("a temporary directory");
        assert_eq!(
            in_directory(&dir, SMALL, &[]).code_advice(&[]),
            [Advice {
                subject: "Small.small".to_string(),
                said: "code not read: no file src/small.py next to the spec or above it"
                    .to_string(),
            }]
        );
    }

    #[test]
    fn code_with_a_fixed_width_integer_asks_for_valid_until_the_spec_defines_it() {
        let rust = SMALL.replace("src/small.py", "src/small.rs");
        let code = [(
            "src/small.rs",
            "fn small(n: i64) -> bool {\n    n < 60\n}\n",
        )];
        let dir = TempDir::new().expect("a temporary directory");
        assert_eq!(
            in_directory(&dir, &rust, &code).code_advice(&[]),
            [Advice {
                subject: "Small.small".to_string(),
                said: "code names i64: define small.valid with the inputs the model holds for, \
                       and formal draws integer inputs at its bounds"
                    .to_string(),
            }]
        );
        let bounded = rust.replace(
            "def below",
            "def small.valid (n : Int) : Bool := n < 9223372036854775808\n\ndef below",
        );
        let dir = TempDir::new().expect("a temporary directory");
        let bounded_spec = in_directory(&dir, &bounded, &code);
        let on = |inputs: serde_json::Value| {
            let evaluated = Evaluated {
                function: bounded_spec.compared[0].function.clone(),
                code: String::new(),
                inputs: inputs.as_array().expect("a list").clone(),
                answers: Vec::new(),
                same: None,
                left_out: 0,
                unseeded: Vec::new(),
                refused: None,
            };
            bounded_spec.code_advice(&[evaluated]).len()
        };
        assert_eq!(on(serde_json::json!([1, [{ "x": 99 }]])), 1);
        assert_eq!(on(serde_json::json!([[{ "x": i64::MAX }]])), 0);
        assert_eq!(on(serde_json::json!([i64::MIN])), 0);
        assert_eq!(on(serde_json::json!(["text", 0.5])), 0);
        assert_eq!(in_directory(&dir, &bounded, &code).code_advice(&[]), []);
    }

    #[test]
    fn a_machine_replayed_from_code_with_fixed_width_integers_gets_no_advice_on_valid() {
        let machine = COUNTER.replace(
            "def step (s : State) : Action → State",
            "/-- code: src/counter.rs step -/\ndef step (s : State) : Action → State",
        );
        let code = [(
            "src/counter.rs",
            "fn step(count: u32, reset: bool) -> u32 {\n    if reset { 0 } else { count + 1 }\n}\n",
        )];
        let dir = TempDir::new().expect("a temporary directory");
        assert_eq!(in_directory(&dir, &machine, &code).code_advice(&[]), []);
    }

    #[test]
    fn a_code_line_in_a_doc_comment_names_the_code_of_a_function() {
        let spec = with(&format!(
            "{COMPARED}\n/-- code: src/half.rs half -/ def half (n : Nat) : Nat := n / 2\ndef half.inputs : List Nat := [4]"
        ))
        .expect("it parses");
        assert_eq!(
            spec.compared,
            [
                Compared {
                    function: "Demo.twice".to_string(),
                    code: "src/double.rs double".to_string(),
                    read: Err("no file src/double.rs next to the spec or above it".to_string()),
                },
                Compared {
                    function: "Demo.half".to_string(),
                    code: "src/half.rs half".to_string(),
                    read: Err("no file src/half.rs next to the spec or above it".to_string()),
                },
            ]
        );
        assert_eq!(demo().compared, []);
    }

    #[test]
    fn a_doc_comment_without_a_code_line_or_on_a_dead_definition_compares_nothing() {
        let spec = with(
            "/-- What double does. -/\ndef plain (n : Nat) : Nat := n\n/-\n/-- code: src/gone.rs gone -/\ndef gone (n : Nat) : Nat := n\n-/",
        )
        .expect("it parses");
        assert_eq!(spec.compared, []);
    }

    #[test]
    fn a_code_line_names_only_the_function_its_doc_comment_sits_on() {
        let spec = with(
            "/-- code: src/a.rs a -/\n@[simp] def a (n : Nat) : Nat := n\ndef a.inputs : List Nat := [0]\n/-- Helper. -/\ndef b (n : Nat) : Nat := n",
        )
        .expect("it parses");
        assert_eq!(
            spec.compared,
            [Compared {
                function: "Demo.a".to_string(),
                code: "src/a.rs a".to_string(),
                read: Err("no file src/a.rs next to the spec or above it".to_string()),
            }]
        );
    }

    #[test]
    fn a_code_line_on_a_dotted_function_names_that_function() {
        let spec = with(
            "def f (n : Nat) : Nat := n\n/-- code: src/f.rs go -/\ndef f.go (n : Nat) : Nat := n\ndef f.go.inputs : List Nat := [0]",
        )
        .expect("it parses");
        assert_eq!(
            spec.compared,
            [Compared {
                function: "Demo.f.go".to_string(),
                code: "src/f.rs go".to_string(),
                read: Err("no file src/f.rs next to the spec or above it".to_string()),
            }]
        );
    }

    #[test]
    fn a_compared_function_and_its_inputs_may_carry_attributes_and_modifiers() {
        let spec = with(
            "/-- code: src/f.rs f -/\npartial def f (n : Nat) : Nat := n\n@[reducible] abbrev f.inputs : List Nat := [0]",
        )
        .expect("it parses");
        assert_eq!(
            spec.compared,
            [Compared {
                function: "Demo.f".to_string(),
                code: "src/f.rs f".to_string(),
                read: Err("no file src/f.rs next to the spec or above it".to_string()),
            }]
        );
    }

    #[test]
    fn a_code_line_on_no_function_of_the_namespace_is_refused() {
        let loose = with("/-- code: src/x.rs x -/\ntheorem x : True := trivial");
        assert!(
            matches!(loose, Err(SpecError::UncomparableCode { ref line, .. }) if line == "code: src/x.rs x"),
            "{loose:?}"
        );
        let outside = parse(&format!(
            "/-- code: src/f.rs f -/\ndef f (n : Nat) : Nat := n\ndef f.inputs : List Nat := [0]\n{DEMO}"
        ));
        assert!(
            matches!(outside, Err(SpecError::UncomparableCode { ref line, .. }) if line == "code: src/f.rs f"),
            "{outside:?}"
        );
    }

    #[test]
    fn a_function_that_names_its_code_without_inputs_is_refused() {
        let refused = with(&COMPARED.replace("def twice.inputs", "def twice_inputs"));
        assert!(
            matches!(refused, Err(SpecError::NoInputs { ref function, .. }) if function == "Demo.twice"),
            "{refused:?}"
        );
    }

    #[test]
    fn the_evaluation_prints_each_function_after_the_spec() {
        let spec = with(COMPARED).expect("it parses");
        let evaluation = spec.evaluation(&["Demo.twice"]);
        assert!(evaluation.starts_with("import Lean.Data.Json\nimport Plausible\nnamespace Demo"));
        assert!(evaluation.contains(
            "end FormalDraw\nopen FormalCompare in def _root_.Demo.twice.formal_drawn := FormalDraw.inputs _root_.Demo.twice.inputs 100\nopen FormalCompare in\n#eval"
        ));
        let separation = spec.separation(&["Demo.twice"]);
        assert!(separation.starts_with(
            "import Lean.Data.Json\nimport Plausible\nimport FormalMutate\nnamespace Demo"
        ));
        assert!(separation.ends_with(
            "end FormalDraw\nopen FormalCompare in def _root_.Demo.twice.formal_drawn := FormalDraw.inputs _root_.Demo.twice.inputs 100\n#formal_separate Demo.twice (fun _ => FormalDraw.inputs [] 1000 1000)\n"
        ));
        assert!(evaluation.ends_with(
            "(Lean.toJson ((_root_.Demo.twice.formal_drawn).map fun input => (input, _root_.Demo.twice input))).compress)\n"
        ));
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

    fn answering(printed: &str) -> Evaluated {
        let line = format!("{COMPARE_MARK} Demo.twice {printed}");
        read_evaluation(&[&twice()], &[line.as_str()])
            .expect("it reads")
            .remove(0)
    }

    fn read(text: &str) -> Vec<serde_json::Value> {
        serde_json::from_str(text).expect("it is JSON")
    }

    #[test]
    fn an_integer_past_64_bits_keeps_every_digit() {
        let evaluated = answering("[[-9223372036854775809,18446744073709551616]]");
        assert_eq!(evaluated.inputs[0].to_string(), "-9223372036854775809");
        assert_eq!(evaluated.answers[0].to_string(), "18446744073709551616");
        let kept = serde_json::to_string(&evaluated).expect("it serializes");
        let back: Evaluated = serde_json::from_str(&kept).expect("it reads back");
        assert_eq!(back, evaluated);
    }

    #[test]
    fn two_answers_past_64_bits_match_only_when_every_digit_does() {
        let evaluated = answering("[[99999,[9999500009999900000499999]]]");
        assert_eq!(
            evaluated.first_difference(&read("[[9999500009999900000499999]]")),
            None
        );
        assert!(
            evaluated
                .first_difference(&read("[[9999500009999900000499998]]"))
                .is_some()
        );
    }

    fn bits(value: f64) -> String {
        format!("\"formal-float:{}\"", value.to_bits())
    }

    #[test]
    fn a_float_keeps_its_value_and_matches_by_it() {
        for (spec, same, other) in [
            (1e-20, "1e-20", "0"),
            (1e30, "1e+30", "1.1e+30"),
            (
                590_295_810_358_705_651_712.0,
                "590295810358705700000",
                "590295810358705900000",
            ),
            (2.0, "2", "3"),
            (2.0, "2.0", "2.5"),
            (1e-5, "0.00001", "0.00002"),
            (
                9_007_199_254_740_992.0,
                "9007199254740992",
                "9007199254740993",
            ),
            (
                590_295_810_358_705_651_712.0,
                "590295810358705651712",
                "590295810358705651713",
            ),
            (2.5, "2.5", "2"),
            (-0.0, "0", "1"),
            (-0.0, "0.0", "0.1"),
        ] {
            let evaluated = answering(&format!("[[1,{{\"x\":[{}]}}]]", bits(spec)));
            let code = |text: &str| read(&format!("[{{\"x\":[{text}]}}]"));
            assert_eq!(evaluated.first_difference(&code(same)), None, "{same}");
            assert!(
                evaluated.first_difference(&code(other)).is_some(),
                "{other}"
            );
        }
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
    fn each_line_lean_prints_gives_its_floats_as_numbers() {
        let half = bits(0.5);
        let number = serde_json::json!(0.5);
        let line = format!("{SEPARATE_MARK} D.f {{\"added\":[[{half},{half}]],\"same\":[]}}");
        let separated = read_separation("D.f", &[line.as_str()]).expect("it reads");
        assert_eq!(separated.added, [(number.clone(), number.clone())]);
        let line = format!("{APART_MARK} D.f {{\"apart\":[[{half},{half},{half}]],\"tried\":1}}");
        let apart = read_apart("D.f", &[line.as_str()]).expect("it reads");
        assert_eq!(
            apart.apart,
            [(number.clone(), number.clone(), number.clone())]
        );
        let line = format!("{TRACE_MARK} {{\"states\":[{{\"x\":{half}}}]}}");
        assert_eq!(
            read_traces(1, &[line.as_str()]),
            Ok(vec![Traced::States {
                states: vec![serde_json::json!({ "x": 0.5 })],
                taken: Vec::new(),
            }])
        );
    }

    #[test]
    fn a_float_input_reaches_the_caller_as_a_number() {
        let evaluated = answering(&format!("[[{},1]]", bits(1e-20)));
        assert_eq!(evaluated.inputs[0].to_string(), "1e-20");
    }

    #[test]
    fn an_integer_of_the_spec_never_matches_a_float_of_the_code() {
        for (spec, code) in [
            ("1", "1.0"),
            ("1000000000000000000000000000000", "1e+30"),
            ("590295810358705651712", "590295810358705700000"),
        ] {
            let evaluated = answering(&format!("[[1,{spec}]]"));
            assert!(
                evaluated
                    .first_difference(&read(&format!("[{code}]")))
                    .is_some(),
                "{spec} {code}"
            );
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

    fn twice() -> Compared {
        Compared {
            function: "Demo.twice".to_string(),
            code: "src/double.rs double".to_string(),
            read: Err("no file src/double.rs next to the spec or above it".to_string()),
        }
    }

    #[test]
    fn the_evaluation_is_read_back_as_inputs_and_answers() {
        let read = read_evaluation(
            &[&twice()],
            &[
                "formal-audit 1 []",
                "formal-compare Demo.twice [[0,0],[1,2]]\n",
            ],
        )
        .expect("it reads");
        assert_eq!(
            read,
            [Evaluated {
                function: "Demo.twice".to_string(),
                code: "src/double.rs double".to_string(),
                inputs: vec![0.into(), 1.into()],
                answers: vec![0.into(), 2.into()],
                same: None,
                left_out: 0,
                unseeded: Vec::new(),
                refused: None,
            }]
        );
    }

    #[test]
    fn the_first_input_where_the_answers_part_is_the_difference() {
        let evaluated = Evaluated {
            function: "Demo.twice".to_string(),
            code: "src/double.rs double".to_string(),
            inputs: vec![0.into(), 1.into(), 2.into()],
            answers: vec![0.into(), 2.into(), 4.into()],
            same: None,
            left_out: 0,
            unseeded: Vec::new(),
            refused: None,
        };
        assert_eq!(
            evaluated.first_difference(&[0.into(), 2.into(), 4.into()]),
            None
        );
        assert_eq!(
            evaluated.first_difference(&[0.into(), 3.into(), 5.into()]),
            Some(Difference {
                function: "Demo.twice".to_string(),
                input: 1.into(),
                spec: 2.into(),
                code: 3.into(),
            })
        );
        assert!(
            evaluated
                .first_difference(&[0.into(), "2".into(), 4.into()])
                .is_some()
        );
    }

    #[test]
    fn an_evaluation_that_printed_no_line_two_or_no_pairs_is_refused() {
        for printed in [
            vec![],
            vec![
                "formal-compare Demo.twice []",
                "formal-compare Demo.twice []",
            ],
            vec!["formal-compare Demo.twice [1, 2]"],
        ] {
            assert!(
                read_evaluation(&[&twice()], &printed).is_err(),
                "{printed:?}"
            );
        }
    }

    #[test]
    fn a_type_with_samples_inside_the_namespace_is_sampled() {
        let spec = with("def Char.samples : List Char := ['a']\ndef Nat.samples : List Nat := [0]")
            .expect("it parses");
        assert_eq!(spec.sampled, ["Char", "Nat"]);
        assert_eq!(
            parse(&format!("def Char.samples : List Char := ['a']\n{DEMO}"))
                .expect("it parses")
                .sampled,
            Vec::<String>::new()
        );
    }

    #[test]
    fn the_search_draws_from_the_samples_and_gives_each_property_its_own_line() {
        let spec = with("def Char.samples : List Char := ['a']").expect("it parses");
        let search = spec.search(&["Demo.double_even", "Demo.double_mono"]);
        let lines: Vec<&str> = search.lean_code.split('\n').collect();
        assert_eq!(lines[0], "import Plausible");
        assert!(search.lean_code.contains(
            "open Demo in instance (priority := high) : Plausible.Arbitrary Char := ⟨FormalRefute.withSamples Demo.Char.samples⟩"
        ));
        for (id, line) in &search.lines {
            let at = usize::try_from(*line).expect("it fits") - 1;
            assert_eq!(
                lines[at],
                format!(
                    "open FormalRefute in example : _root_.{id} := by unfold _root_.{id}; plausible (config := {{ randomSeed := some 0 }})"
                )
            );
        }
    }

    const SEARCHED: &str = "namespace Demo\n\ndef double (n : Nat) : Nat := n + n\n\ndef double_odd : Prop := ∀ n, double n % 2 = 1\n\ndef double_mono : Prop := ∀ a b, a ≤ b → double a ≤ double b\n\ndef Char.samples : List Char := ['\\u2028']\n\ndef space_free : Prop := ∀ s : List Char, ∀ c ∈ s, c.toNat < 128\n\nend Demo\n";

    #[test]
    fn a_very_long_value_or_issue_says_how_much_it_leaves_out() {
        let long = "é".repeat(LONGEST_VALUE + 7);
        let said = format!(
            "\n===================\n{COUNTEREXAMPLE_MARK}\nn := {long}\nissue: {long} does not hold\n(1 shrinks)\n-------------------"
        );
        let found = refutation("P.a", &said).expect("a counterexample");
        assert!(found.counterexample[0].ends_with("é … (12 more characters)"));
        assert!(found.issue.ends_with("é … (21 more characters)"));
        let unprinted = said.replace(&format!("issue: {long} does"), "issue: ⋯ does");
        let found = refutation("P.a", &unprinted).expect("a counterexample");
        assert_eq!(found.issue, "");
    }

    #[test]
    fn what_lean_said_on_a_search_line_is_read_as_a_refutation_or_as_nothing_found() {
        let spec = parse(SEARCHED).expect("it parses");
        let search = spec.search(&["Demo.double_odd", "Demo.double_mono", "Demo.space_free"]);
        let line = |at: usize| search.lines[at].1;
        let said = [
            (
                line(0),
                "\n===================\nFound a counter-example!\nn := 0\nissue: 0 = 1 does not hold\n(0 shrinks)\n-------------------".to_string(),
            ),
            (line(1), "Unable to find a counter-example".to_string()),
            (line(1), "declaration uses `sorry`".to_string()),
            (
                line(2),
                "\n===================\nFound a counter-example!\ns := ['\u{2028}']\nc := '\u{2028}'\nissue: 8232 < 128 does not hold\n(5 shrinks)\n-------------------".to_string(),
            ),
        ];
        let refutation = |id: &str, counterexample: &[&str], issue: &str| {
            Answer::Refuted(Refutation {
                id: id.to_string(),
                counterexample: counterexample.iter().map(ToString::to_string).collect(),
                issue: issue.to_string(),
            })
        };
        assert_eq!(
            read_search(&search, &said),
            [
                refutation("Demo.double_odd", &["n := 0"], "0 = 1 does not hold"),
                Answer::Unrefuted,
                refutation(
                    "Demo.space_free",
                    &["s := ['\u{2028}']", "c := '\u{2028}'"],
                    "8232 < 128 does not hold"
                ),
            ]
        );
        assert_eq!(
            read_search(&search, &said[1..3]),
            [Answer::Silent, Answer::Unrefuted, Answer::Silent]
        );
    }

    #[test]
    fn a_search_line_where_lean_reports_an_error_is_not_read_as_nothing_found() {
        let spec = parse(SEARCHED).expect("it parses");
        let search = spec.search(&["Demo.double_mono"]);
        let said = [(
            search.lines[0].1,
            "Failed to create a `testable` instance for `p`.\nWhat to do:".to_string(),
        )];
        assert_eq!(
            read_search(&search, &said),
            [Answer::Untested {
                said: said[0].1.clone()
            }]
        );
    }

    #[test]
    fn a_search_that_never_met_the_hypotheses_is_read_as_vacuous() {
        let spec = parse(SEARCHED).expect("it parses");
        let search = spec.search(&["Demo.double_mono", "Demo.double_odd"]);
        let line = |at: usize| search.lines[at].1;
        let said = [
            (
                line(0),
                "Gave up after failing to generate values that fulfill the preconditions 100 times."
                    .to_string(),
            ),
            (line(0), "declaration uses `sorry`".to_string()),
            (line(1), "Unable to find a counter-example".to_string()),
        ];
        assert_eq!(
            read_search(&search, &said),
            [Answer::Vacuous, Answer::Unrefuted]
        );
    }

    #[test]
    fn a_value_lean_wraps_over_several_lines_stays_one_value() {
        let spec = demo();
        let search = spec.search(&["Demo.double_even"]);
        let line = search.lines[0].1;
        let found = "\n===================\nFound a counter-example!\ns := [0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0]\nissue: 45 < 45 does not hold\n(211 shrinks)\n-------------------";
        let read = read_search(&search, &[(line, found.to_string())]);
        let [Answer::Refuted(refutation)] = read.as_slice() else {
            panic!("one refutation, got {read:?}");
        };
        assert_eq!(
            refutation.counterexample,
            [
                "s := [0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0,\n 0]"
            ]
        );
        assert_eq!(refutation.issue, "45 < 45 does not hold");
    }

    const FLIP: &str = "import Formal.Temporal\n\nnamespace Flip\n\nabbrev State := Fin 2 → Bool\n\ninductive Action where\n  | fix (i : Fin 2)\n\ndef Action.samples : List Action := (List.finRange 2).map .fix\n\ndef step (s : State) : Action → State\n  | .fix i => fun j => if j = i then true else s j\n\ndef done (s : State) : Prop := ∀ i, s i = true\n\ndef settles : Prop := Temporal.stable (fun _ => True) step done\n\nend Flip\n";

    #[test]
    fn a_stable_property_makes_a_machine_of_a_step_without_an_init() {
        let spec = parse(FLIP).expect("it parses");
        let machine = spec.machine.as_ref().expect("a machine");
        assert_eq!(
            machine.stable,
            [Stable {
                name: "settles".to_string(),
                initial: Predicate::Term("(fun _ => True)".to_string()),
                goal: Predicate::Named("done".to_string()),
            }]
        );
        assert_eq!(machine.invariants, Vec::<String>::new());
        assert_eq!(spec.explorable(), ["Flip.settles"]);
        let line = spec.exploration(&["Flip.settles"]).lean_code;
        assert!(
            line.contains(
                "(FormalLasso.stable (FormalAll.starts State (fun formal_s => decide ((fun _ => True) formal_s)) 100000) Flip.step (FormalBounded.complete Flip.Action.samples (by intro a; cases a <;> simp [Flip.Action.samples] <;> first | decide +revert | (rename_i x; cases x <;> simp))) (fun s => decide (Flip.done s)) 10 100000)"
            ),
            "{line}"
        );
    }

    #[test]
    fn an_unstable_run_is_read_back_with_its_start() {
        let spec = parse(FLIP).expect("it parses");
        let exploration = spec.exploration(&["Flip.settles"]);
        let printed = [
            "formal-bounded Flip.settles unstable\u{1f}[false, true]\u{1f}[]\u{1f}[Flip.Action.fix 1]\n",
        ];
        assert_eq!(
            read_exploration(&exploration, &printed),
            [(
                "Flip.settles".to_string(),
                Explored::Unstable {
                    start: "[false, true]".to_string(),
                    prefix: "[]".to_string(),
                    cycle: "[Flip.Action.fix 1]".to_string(),
                }
            )]
        );
    }

    #[test]
    fn a_native_walk_defines_each_answer_and_prints_them_from_main() {
        let spec = parse(COUNTER).expect("it parses");
        let ids = ["Counter.count_below_three.always"];
        let program = spec.exploration_program(&ids).expect("a program");
        assert_eq!(program.ids, ids);
        assert!(
            !program.lean_code.contains("#eval"),
            "{}",
            program.lean_code
        );
        assert!(
            program.lean_code.contains(
                "def _root_.formalExplore0 (budget : Nat) : String := (FormalBounded.report \"formal-bounded\" \"Counter.count_below_three.always\""
            ),
            "{}",
            program.lean_code
        );
        assert!(
            program.lean_code.contains(
                " 10 budget (some \"formal-bounded Counter.count_below_three.always\") (1000000 / (100 * 10)) (100 * 10)))"
            ) && program
                .lean_code
                .contains("let budget := told.toNat?.getD 2000000\n"),
            "{}",
            program.lean_code
        );
        assert!(
            program
                .lean_code
                .ends_with("  out.putStr (formalExplore0 budget ++ \"\\x1e\")\n  out.flush\n"),
            "{}",
            program.lean_code
        );
        assert_ne!(
            spec.exploration_key(ids[0], true),
            spec.exploration_key(ids[0], false)
        );
    }

    const COUNTER: &str = "namespace Counter\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨s.count + 1⟩\n  | .reset => ⟨0⟩\n\ndef count_below_three : State → Prop := fun s => s.count < 3\n\ndef init_is_zero : Prop := init.count = 0\n\nend Counter\n";

    #[test]
    fn a_condition_reaches_step_itself_or_through_a_definition() {
        let conditions = |added: &str| {
            let source =
                COUNTER.replace("def init_is_zero", &format!("{added}\n\ndef init_is_zero"));
            let spec = parse(&source).expect("it parses");
            let found: Vec<String> = spec.conditions().into_iter().map(String::from).collect();
            found
        };
        let stated = |body: &str| conditions(&format!("def kept (s : State) : Prop := {body}"));
        assert_eq!(stated("∀ a, step s a = s"), ["kept"]);
        assert_eq!(stated("∀ a, Counter.step s a = s"), ["kept"]);
        assert_eq!(stated("∀ a, _root_.Counter.step s a = s"), ["kept"]);
        assert_eq!(stated("s.step = 0"), Vec::<String>::new());
        assert_eq!(stated("Other.step s = 0"), Vec::<String>::new());
        assert_eq!(stated("step' s = 0"), Vec::<String>::new());
        let counted = COUNTER
            .replace("count : Nat", "count : Nat\n  step : Nat")
            .replace("⟨0⟩", "{ count := 0, step := 0 }");
        assert_eq!(
            parse(&counted).expect("it parses").conditions(),
            Vec::<&str>::new()
        );
        assert_eq!(
            conditions(
                "def even' (s : State) : Prop := step s .inc = s\n\ndef even (s : State) : Prop := s.count = 0"
            ),
            ["even'"]
        );
        assert_eq!(
            conditions(
                "def moves (s : State) (a : Action) : Prop := step s a = s\n\ndef kept (s : State) : Prop := ∀ a, moves s a"
            ),
            ["kept"]
        );
    }

    #[test]
    fn a_condition_on_the_next_step_follows_from_the_other_invariants() {
        let source = COUNTER.replace(
            "def init_is_zero",
            "def small_step (s : State) : Prop :=\n  ∀ a, (step s a).count ≤ s.count + 1\n\n\
             def about_steps (s : State) : Prop := s.steps = 0\n\ndef init_is_zero",
        );
        let spec = parse(&source).expect("it parses");
        assert_eq!(
            spec.machine.as_ref().expect("a machine").conditions,
            ["small_step"]
        );
        let names = ["small_step", "count_below_three"];
        let steps = spec.steps(&names).lean_code;
        assert!(
            steps.contains("theorem _root_.Counter.small_step.formal_follows (s : _) (h : _root_.Counter.count_below_three s) (next : ∀ a : _root_.Counter.Action, _root_.Counter.count_below_three (_root_.Counter.step s a))"),
            "{steps}"
        );
        assert!(
            steps.contains("theorem _root_.Counter.count_below_three.formal_step (s : _) (a : _) (h : _root_.Counter.count_below_three s)"),
            "{steps}"
        );
        let proof = spec.inductive_proof(&names, 2).lean_code;
        assert!(
            proof.contains("exact _root_.Counter.small_step.formal_follows _ h (fun a => (_root_.Counter.count_below_three.formal_step _ a h))"),
            "{proof}"
        );
        let alone = spec.steps(&["small_step"]).lean_code;
        assert!(
            alone.contains("(h : True) (next : ∀ a : _root_.Counter.Action, True)"),
            "{alone}"
        );
    }

    #[test]
    fn an_init_and_a_step_make_a_machine_and_each_invariant_a_property() {
        let spec = parse(COUNTER).expect("it parses");
        assert_eq!(
            spec.machine,
            Some(Machine {
                invariants: vec!["count_below_three".to_string()],
                conditions: Vec::new(),
                following: Vec::new(),
                through: Vec::new(),
                ranged: Vec::new(),
                types: vec!["Action".to_string(), "State".to_string()],
                structures: vec!["State".to_string()],
                derived: Vec::new(),
                actions: Some(Actions::Constructors(
                    "[Counter.Action.inc, Counter.Action.reset]".to_string()
                )),
                depth: "10".to_string(),
                states: 2_000_000,
                liveness: Vec::new(),
                reachable: Vec::new(),
                stable: Vec::new(),
                state: "State".to_string(),
                init: true,
                computable: true,
                action: Some("Action".to_string()),
                listed: Vec::new(),
            })
        );
        assert_eq!(
            spec.properties,
            ["Counter.init_is_zero", "Counter.count_below_three.always"]
        );
        assert!(
            spec.source.ends_with(
                "def _root_.Counter.run := List.foldl _root_.Counter.step _root_.Counter.init\ndef _root_.Counter.count_below_three.always : Prop := ∀ actions, _root_.Counter.count_below_three (_root_.Counter.run actions)\n"
            ),
            "{}",
            spec.source
        );
        assert_eq!(demo().machine, None);
        assert!(!demo().source.contains("def run"));
    }

    #[test]
    fn a_machine_whose_invariants_are_its_only_properties_is_a_spec() {
        let spec = parse(&COUNTER.replace("def init_is_zero : Prop := init.count = 0\n", ""))
            .expect("it parses");
        assert_eq!(spec.properties, ["Counter.count_below_three.always"]);
    }

    #[test]
    fn a_machine_in_an_unclosed_namespace_still_names_its_properties_from_the_root() {
        let spec = parse(&COUNTER.replace("\nend Counter\n", "\n")).expect("it parses");
        assert!(
            spec.source.contains(
                "def _root_.Counter.count_below_three.always : Prop := ∀ actions, _root_.Counter.count_below_three (_root_.Counter.run actions)"
            ),
            "{}",
            spec.source
        );
    }

    #[test]
    fn an_init_and_a_step_without_an_invariant_are_no_machine() {
        let text = "namespace Old\n\ndef init : Nat := 0\n\ndef step (n : Nat) : Nat := n + 1\n\ndef run : Nat := 1\n\ndef step_grows : Prop := ∀ n, n < step n\n\nend Old\n";
        let spec = parse(text).expect("it parses");
        assert_eq!(spec.machine, None);
        assert_eq!(spec.properties, ["Old.step_grows"]);
        assert_eq!(spec.source, text);
    }

    #[test]
    fn an_invariant_may_take_its_state_as_a_binder_and_carry_attributes() {
        let spec = parse(
            &COUNTER
                .replace(
                    "def count_below_three : State → Prop := fun s => s.count < 3",
                    "@[simp] def count_below_three (s : State) : Prop := s.count < 3",
                )
                .replace("def init : State := ⟨0⟩", "abbrev init : State := ⟨0⟩"),
        )
        .expect("it parses");
        assert_eq!(
            spec.properties,
            ["Counter.init_is_zero", "Counter.count_below_three.always"]
        );
    }

    #[test]
    fn actions_with_arguments_come_from_samples_and_a_spec_may_set_the_depth() {
        let with_samples = parse(
            &COUNTER
                .replace("  | inc\n", "  | add (n : Nat)\n")
                .replace("  | .inc => ⟨s.count + 1⟩", "  | .add n => ⟨s.count + n⟩")
                .replace(
                    "end Counter",
                    "def Action.samples : List Action := [.add 1, .reset]\n\ndef depth : Nat := 4\n\nend Counter",
                ),
        )
        .expect("it parses");
        let machine = with_samples.machine.expect("a machine");
        assert_eq!(
            machine.actions,
            Some(Actions::Samples("Counter.Action.samples".to_string()))
        );
        assert_eq!(machine.depth, "Counter.depth");
        let without = parse(
            &COUNTER
                .replace("  | inc\n", "  | add (n : Nat)\n")
                .replace("  | .inc => ⟨s.count + 1⟩", "  | .add n => ⟨s.count + n⟩"),
        )
        .expect("it parses");
        assert_eq!(without.machine.as_ref().expect("a machine").actions, None);
        assert_eq!(without.explorable(), Vec::<String>::new());
    }

    #[test]
    fn every_constructor_counts_across_blank_lines_comments_and_one_line_headers() {
        let with_jump = |actions: &str| {
            parse(
                &COUNTER
                    .replace("inductive Action where\n  | inc\n  | reset\n", actions)
                    .replace("  | .reset => ⟨0⟩", "  | .reset => ⟨0⟩\n  | .jump => ⟨5⟩"),
            )
            .expect("it parses")
            .machine
            .expect("a machine")
            .actions
        };
        let all = Some(Actions::Constructors(
            "[Counter.Action.inc, Counter.Action.reset, Counter.Action.jump]".to_string(),
        ));
        for actions in [
            "inductive Action where\n  | inc\n  | reset\n\n  | jump\n",
            "inductive Action where\n  | inc\n  | reset\n  -- the jump\n  | jump\n",
            "inductive Action where\n  | inc\n  | reset\n  /-- the jump -/\n  | jump\n",
            "inductive Action where | inc | reset | jump\n",
            "inductive Action\n  | inc\n  | reset\n  | jump\n  deriving Repr\n",
        ] {
            assert_eq!(with_jump(actions), all, "{actions}");
        }
    }

    #[test]
    fn a_step_with_two_binders_or_a_qualified_action_names_its_actions() {
        for step in [
            "def step (s : State) (a : Action) : State :=\n  match a with",
            "def step (s : State) : Counter.Action → State",
            "def step : State → Action → State",
        ] {
            let spec = parse(&COUNTER.replace("def step (s : State) : Action → State", step))
                .expect("it parses");
            assert_eq!(
                spec.machine.expect("a machine").actions,
                Some(Actions::Constructors(
                    "[Counter.Action.inc, Counter.Action.reset]".to_string()
                )),
                "{step}"
            );
        }
    }

    #[test]
    fn only_a_depth_of_type_nat_is_the_depth() {
        let helper = parse(&COUNTER.replace(
            "end Counter",
            "def depth (s : State) : Nat := s.count\n\nend Counter",
        ))
        .expect("it parses");
        assert_eq!(helper.machine.expect("a machine").depth, "10");
        let set = parse(&COUNTER.replace("end Counter", "def depth : Nat := 4\n\nend Counter"))
            .expect("it parses");
        assert_eq!(set.machine.expect("a machine").depth, "Counter.depth");
    }

    #[test]
    fn only_a_machine_with_a_range_gets_the_bounds_and_walks_the_range_last() {
        let ids = ["Counter.inside.always", "Counter.count_below_three.always"];
        let with = |property: &str| {
            let text = COUNTER.replace(
                "def init_is_zero",
                &format!("{property}\n\ndef init_is_zero"),
            );
            let spec = parse(&text).expect("the spec parses");
            spec.exploration(&ids)
        };
        let plain = with("def inside (s : State) : Prop := [0, 1].map (fun n => n) = [0, 1]");
        assert!(!plain.lean_code.contains(BOUNDS), "{}", plain.lean_code);
        assert_eq!(plain.ids, ids);
        for range in [
            "def inside (s : State) : Prop := ∃ i, 1 ≤ i ∧ i ≤ s.count + 1",
            "def inside (s : State) : Prop := forall i, 1 <= i -> i < s.count -> i != 3",
        ] {
            let ranged = with(range);
            assert!(ranged.lean_code.contains(BOUNDS), "{range}");
            assert_eq!(ranged.ids, [ids[1], ids[0]], "{range}");
        }
    }

    #[test]
    fn a_goal_that_names_a_range_is_walked_after_the_goals_that_do_not() {
        let text = COUNTER.replace("namespace Counter", "import Formal.Temporal\n\nnamespace Counter").replace(
            "def init_is_zero",
            "def some_below (s : State) : Prop := ∃ l, 1 ≤ l ∧ l ≤ 9 ∧ l = s.count\n\n\
             def named : Prop := Temporal.eventually init step (Temporal.fair .inc) some_below\n\n\
             def plain : Prop := Temporal.eventually init step (Temporal.fair .inc) (fun s => s.count = 9)\n\n\
             def init_is_zero",
        );
        let spec = parse(&text).expect("the spec parses");
        let explored = spec.exploration(&["Counter.named", "Counter.plain"]);
        assert_eq!(explored.ids, ["Counter.plain", "Counter.named"]);
    }

    #[test]
    fn the_exploration_walks_the_machine_once_per_invariant_and_reads_back() {
        let spec = parse(COUNTER).expect("it parses");
        assert_eq!(spec.explorable(), ["Counter.count_below_three.always"]);
        let exploration =
            spec.exploration(&["Counter.count_below_three.always", "Counter.init_is_zero"]);
        assert_eq!(exploration.ids, ["Counter.count_below_three.always"]);
        assert!(exploration.lean_code.starts_with("import FormalWalk\n"));
        assert!(
            exploration
                .lean_code
                .contains("deriving instance Hashable for Counter.State")
        );
        assert!(exploration.lean_code.contains(
            "(FormalBounded.explore Counter.init Counter.step (FormalBounded.complete [Counter.Action.inc, Counter.Action.reset] (by intro a; cases a <;> simp)) (fun s => decide (Counter.count_below_three s)) 10 100000 none 0 0))"
        ));
        let read = read_exploration(
            &exploration,
            &[
                "formal-bounded Counter.count_below_three.always falsified [Counter.Action.inc, Counter.Action.inc, Counter.Action.inc]\n",
            ],
        );
        assert_eq!(
            read,
            [(
                "Counter.count_below_three.always".to_string(),
                Explored::Falsified(
                    "[Counter.Action.inc, Counter.Action.inc, Counter.Action.inc]".to_string()
                )
            )]
        );
        let bounded = read_exploration(
            &exploration,
            &["formal-bounded Counter.count_below_three.always bounded 10 3\n"],
        );
        assert_eq!(
            bounded[0].1,
            Explored::Bounded {
                depth: 10,
                states: 3,
                runs: 0,
                steps: 0
            }
        );
        let wandered = read_exploration(
            &exploration,
            &["formal-bounded Counter.count_below_three.always bounded 10 11 1000 1000\n"],
        );
        assert_eq!(
            wandered[0].1,
            Explored::Bounded {
                depth: 10,
                states: 11,
                runs: 1000,
                steps: 1000
            }
        );
        let torn = read_exploration(
            &exploration,
            &["formal-bounded Counter.count_below_three.always bounded 10 11 many\n"],
        );
        assert_eq!(torn, []);
        assert_eq!(read_exploration(&exploration, &[]), []);
    }

    #[test]
    fn a_code_line_on_step_replays_the_machine_as_run() {
        let spec = parse(&COUNTER.replace(
            "def step (s : State) : Action → State",
            "/-- code: src/counter.rs step -/\ndef step (s : State) : Action → State",
        ))
        .expect("it parses");
        assert_eq!(
            spec.compared,
            [Compared {
                function: "Counter.run".to_string(),
                code: "src/counter.rs step".to_string(),
                read: Err("no file src/counter.rs next to the spec or above it".to_string()),
            }]
        );
        let evaluation = spec.evaluation(&["Counter.run"]);
        assert!(
            evaluation.starts_with("import Lean.Data.Json\nimport Plausible\nimport FormalWalk\n")
        );
        assert!(
            evaluation
                .contains("def _root_.Counter.run.formal_drawn := _root_.Counter.run.inputs\n")
        );
        assert!(
            evaluation
                .contains("open FormalCompare in deriving instance Lean.ToJson for Counter.Action")
        );
        assert!(evaluation.contains(
            "def _root_.Counter.run.inputs := FormalBounded.traces Counter.init Counter.step (FormalBounded.complete [Counter.Action.inc, Counter.Action.reset] (by intro a; cases a <;> simp)) 10 100000"
        ));
        let unlisted = parse(
            &COUNTER
                .replace(
                    "def step (s : State) : Action → State",
                    "/-- code: src/counter.rs step -/\ndef step (s : State) : Action → State",
                )
                .replace("  | inc\n", "  | add (n : Nat)\n")
                .replace("  | .inc => ⟨s.count + 1⟩", "  | .add n => ⟨s.count + n⟩"),
        );
        assert!(
            matches!(unlisted, Err(SpecError::NoReplayActions(_))),
            "{unlisted:?}"
        );
    }

    const CYCLE: &str = "namespace Cycle\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨if s.count = 2 then 0 else s.count + 1⟩\n  | .reset => ⟨0⟩\n\ndef count_at_most_two : State → Prop := fun s => s.count ≤ 2\n\ndef count_is_not_five : State → Prop := fun s => s.count ≠ 5\n\nend Cycle\n";

    #[test]
    fn a_definition_after_another_command_on_its_line_is_found() {
        let spec = parse(
            "namespace Closed\nsection Helpers def double (n : Nat) : Nat := n + n end Helpers\ndef label : String := \"a def fake\"\ndef double_even : Prop := ∀ n, double n % 2 = 0\nend Closed\n",
        )
        .expect("it parses");
        assert!(
            spec.definitions.contains(&"Closed.double".to_string()),
            "{:?}",
            spec.definitions
        );
        assert!(
            spec.definitions.iter().all(|name| !name.ends_with("fake")),
            "{:?}",
            spec.definitions
        );
        let refused = parse("namespace Closed\nsection H def p : Prop := True end H\nend Closed\n");
        assert!(
            matches!(refused, Err(SpecError::UnregisteredProperty { .. })),
            "{refused:?}"
        );
        let said = refused.err().map(|e| e.to_string()).unwrap_or_default();
        assert!(said.contains("at the start of a line"), "{said}");
    }

    #[test]
    fn the_induction_tests_each_invariant_then_all_together_and_reads_back() {
        let spec = parse(CYCLE).expect("it parses");
        let ids = [
            "Cycle.count_at_most_two.always",
            "Cycle.count_is_not_five.always",
        ];
        let induction = spec.induction(&ids);
        let group = |ids: &[&str]| ids.iter().map(ToString::to_string).collect::<Vec<_>>();
        assert_eq!(
            induction.groups,
            [group(&ids[..1]), group(&ids[1..]), group(&ids)]
        );
        assert!(
            induction
                .lean_code
                .starts_with("import Plausible\nimport FormalWalk\n")
        );
        assert!(induction.lean_code.contains(
            "(fun s => decide (Cycle.count_at_most_two s) && decide (Cycle.count_is_not_five s)) 1000 0))"
        ));
        let read = read_induction(
            &induction,
            &[
                "formal-inductive Cycle.count_at_most_two.always kept 120\n",
                "formal-inductive Cycle.count_is_not_five.always broken\u{1f}{ count := 4 }\u{1f}Cycle.Action.inc\u{1f}{ count := 5 }\n",
                "formal-inductive Cycle.count_at_most_two.always,Cycle.count_is_not_five.always kept 129\n",
            ],
        );
        assert_eq!(
            read,
            [
                (group(&ids[..1]), Inductive::Kept),
                (
                    group(&ids[1..]),
                    Inductive::Broken {
                        state: "{ count := 4 }".to_string(),
                        action: "Cycle.Action.inc".to_string(),
                        next: "{ count := 5 }".to_string(),
                    }
                ),
                (group(&ids), Inductive::Kept),
            ]
        );
        assert_eq!(
            read_induction(
                &induction,
                &["formal-inductive Cycle.count_at_most_two.always kept 0\n"]
            ),
            []
        );
        assert_ne!(spec.induction_key(&ids[..1]), spec.induction_key(&ids));
    }

    #[test]
    fn importing_formal_temporal_brings_formal_s_library_once_and_an_unknown_library_is_refused() {
        let dir = TempDir::new().expect("a temporary directory");
        write(
            &dir,
            "Base.lean",
            "import Formal.Temporal\n\nnamespace Base\n\ndef q : Prop := True\n\nend Base\n",
        );
        let path = write(
            &dir,
            "Live.lean",
            "import Formal.Temporal\nimport Spec.Base\n\nnamespace Live\n\ndef p : Prop := Temporal.always (0 : Nat) (fun n (_ : Unit) => n) (fun n => n = 0)\n\nend Live\n",
        );
        let spec = LeanSpec::load(&path).expect("it loads");
        assert_eq!(
            spec.source.matches("namespace Temporal").count(),
            1,
            "{}",
            spec.source
        );
        assert!(
            spec.source.contains("theorem leadsTo_of_measure"),
            "{}",
            spec.source
        );
        assert!(!spec.source.contains("import Formal"), "{}", spec.source);
        assert!(spec.source.find("namespace Temporal") < spec.source.find("namespace Base"));
        assert!(spec.source.find("namespace Base") < spec.source.find("namespace Live"));
        let unknown = write(
            &dir,
            "Unknown.lean",
            "import Formal.Missing\n\nnamespace Unknown\n\ndef p : Prop := True\n\nend Unknown\n",
        );
        assert_eq!(
            LeanSpec::load(&unknown)
                .map(|spec| spec.source)
                .map_err(|error| error.to_string()),
            Err(format!(
                "{unknown} imports `Formal.Missing`, which formal does not ship. formal ships `Formal.Temporal`"
            ))
        );
    }

    #[test]
    fn a_proof_that_repeats_the_imports_formal_resolves_leaves_them_to_formal() {
        let spec = parse(CYCLE).expect("it parses");
        let composed = spec.compose(
            "Cycle.count_at_most_two.always",
            "import Formal.Temporal\nimport Spec.Base\nimport Std.Data.HashSet\n\ntheorem t : True := trivial\n",
        );
        assert!(
            !composed.lean_code.contains("import Formal"),
            "{}",
            composed.lean_code
        );
        assert!(
            !composed.lean_code.contains("import Spec"),
            "{}",
            composed.lean_code
        );
        assert!(
            composed.lean_code.starts_with("import Std.Data.HashSet\n"),
            "{}",
            composed.lean_code
        );
    }

    const LIVE: &str = include_str!("../../../tests/fixtures/lean_spec/Live.lean");

    #[test]
    fn the_walk_derives_no_class_the_spec_derives_already() {
        let spec =
            parse(include_str!("../../../tests/fixtures/machines/Queue.lean")).expect("it parses");
        let file = spec
            .exploration(&["Queue.first_two_differ.always"])
            .lean_code;
        for kind in ["Kind", "Action", "State"] {
            assert!(
                file.contains(&format!("deriving instance BEq for Queue.{kind}\n")),
                "{file}"
            );
            for class in ["DecidableEq", "Repr", "Hashable"] {
                assert!(
                    !file.contains(&format!("deriving instance {class} for Queue.{kind}\n")),
                    "{class} {kind}"
                );
            }
        }
        let apart = "namespace M\n\ninductive Mode where\n  | a\n  | b\n\n\
                     deriving instance DecidableEq, Repr for M.Mode\n\n\
                     inductive Action where\n  | go\n\n\
                     def init : Mode := .a\n\n\
                     def step (s : Mode) : Action → Mode\n  | .go => .b\n\n\
                     def fine (s : Mode) : Prop := s = s\n\nend M\n";
        let spec = parse(apart).expect("it parses");
        let file = spec.exploration(&["M.fine.always"]).lean_code;
        assert!(
            !file.contains("deriving instance DecidableEq for M.Mode\n"),
            "{file}"
        );
        assert!(
            file.contains("deriving instance DecidableEq for M.Action\n"),
            "{file}"
        );
        assert!(
            file.contains("deriving instance Hashable for M.Mode\n"),
            "{file}"
        );
        let private = "namespace P\n\nstructure State where\n  n : Nat\n\n\
                       private inductive Tag where\n  | t\n  deriving DecidableEq, Repr, Hashable\n\n\
                       inductive Action where\n  | go deriving DecidableEq\n\n\
                       def init : State := ⟨0⟩\n\n\
                       def step (s : State) : Action → State\n  | .go => s\n\n\
                       def fine (s : State) : Prop := s.n = 0\n\nend P\n";
        let spec = parse(private).expect("it parses");
        let file = spec.exploration(&["P.fine.always"]).lean_code;
        assert!(
            file.contains("deriving instance Hashable for P.State\n"),
            "{file}"
        );
        assert!(
            file.contains("deriving instance DecidableEq for P.State\n"),
            "{file}"
        );
        assert!(
            !file.contains("deriving instance DecidableEq for P.Action\n"),
            "{file}"
        );
        let other = apart.replace("for M.Mode", "for Other.Mode");
        let spec = parse(&other).expect("it parses");
        let file = spec.exploration(&["M.fine.always"]).lean_code;
        assert!(
            file.contains("deriving instance DecidableEq for M.Mode\n"),
            "{file}"
        );
    }

    #[test]
    fn a_decision_tries_split_first_so_that_lean_names_what_it_cannot_decide() {
        let spec = parse(LIVE).expect("it parses");
        assert!(
            spec.decidable("positive")
                .ends_with("first | (split <;> infer_instance) | infer_instance")
        );
    }

    #[test]
    fn an_edit_lean_cannot_see_moves_no_key_and_any_other_does() {
        let keys = |text: &str| {
            let spec = parse(text).expect("it parses");
            let id = "Live.a_fair_reset_empties_it";
            (
                spec.key(id),
                spec.attempt_key(id, &format!("{}\nexact rfl", spec.source)),
                spec.exploration_key(id, true),
                spec.induction_key(&["Live.positive.always"]),
                spec.answers_key("Live.step"),
            )
        };
        let base = keys(LIVE);
        let imported = |text: &str| {
            let spec = parse(&format!("import Mathlib\n{text}")).expect("it parses");
            let id = "Live.a_fair_reset_empties_it";
            let file = spec.compose(id, "exact rfl").lean_code;
            (spec.key(id), spec.attempt_key(id, &file))
        };
        assert_eq!(
            imported(&LIVE.replace("def init", "-- where it starts\ndef init")),
            imported(LIVE)
        );
        let unseen = [
            LIVE.replace("def init", "/-- where it starts -/\ndef init"),
            LIVE.replace("def init : State := ⟨0⟩", "def init : State := ⟨0⟩   "),
            LIVE.replace("namespace Live", "-- the counter\nnamespace Live\n\n"),
            LIVE.replace("def init", "/- where it starts\n   -/\ndef init"),
            LIVE.replace("end Live", "end Live   \n\n-- done\n"),
        ];
        for text in &unseen {
            assert_eq!(keys(text), base, "{text}");
        }
        let seen = [
            LIVE.replace("namespace Live", "namespace Live\ndef extra : Nat := 1"),
            LIVE.replace("def init : State :=", "def init : State :=\n "),
        ];
        for text in &seen {
            let moved = keys(text);
            assert_ne!(moved.0, base.0, "{text}");
            assert_ne!(moved.1, base.1, "{text}");
            assert_ne!(moved.2, base.2, "{text}");
        }
    }

    #[test]
    fn the_ranks_are_read_one_entry_for_each_state() {
        let printed = [
            "noise",
            "formal-ranked Live.a_fair_reset_empties_it ranked\u{1f}(a, [(1, 0)], 0, [0, 1])\u{1f}(b, [], 1, [1, 1])",
        ];
        assert_eq!(
            read_ranking("Live.a_fair_reset_empties_it", &printed),
            Some(Ranking {
                broken: Vec::new(),
                entries: vec![
                    "(a, [(1, 0)], 0, [0, 1])".to_string(),
                    "(b, [], 1, [1, 1])".to_string()
                ],
            })
        );
        assert_eq!(read_ranking("Live.two_comes", &printed), None);
        assert_eq!(
            read_ranking("Live.two_comes", &["formal-ranked Live.two_comes unranked"]),
            None
        );
    }

    #[test]
    fn a_proof_takes_each_condition_from_its_place_in_the_conjunction() {
        let again = Need::Again("A.up".to_string());
        assert_eq!(
            assumption_terms(std::slice::from_ref(&again)),
            (
                "(List.forall_mem_cons.mpr ⟨(Temporal.holds_again.mpr h), (fun _ h => nomatch h)⟩)"
                    .to_string(),
                "(Temporal.holds_again.mp (h _ (.head _)))".to_string()
            )
        );
        let group = || Predicate::Named("up".to_string());
        let (each, whole) = assumption_terms(&[Need::Strong(group()), again, Need::Weak(group())]);
        let taken: Vec<&str> = each
            .split('⟨')
            .skip(1)
            .filter_map(|part| part.split(',').next())
            .collect();
        assert_eq!(
            taken,
            [
                "(Temporal.holds_strong.mpr h.1)",
                "(Temporal.holds_again.mpr h.2.1)",
                "(Temporal.holds_weak.mpr h.2.2)"
            ]
        );
        assert_eq!(
            whole,
            "⟨(Temporal.holds_strong.mp (h _ (.head _))), \
             (Temporal.holds_again.mp (h _ (.tail _ (.head _)))), \
             (Temporal.holds_weak.mp (h _ (.tail _ (.tail _ (.head _)))))⟩"
        );
        assert_eq!(
            assumption_terms(&[]),
            ("(fun _ h => nomatch h)".to_string(), "trivial".to_string())
        );
    }

    #[test]
    fn the_kernel_compares_a_structure_through_its_fields() {
        let equality = |source: &str| {
            let spec = parse(source).expect("it parses");
            spec.kernel_equality(spec.machine.as_ref().expect("a machine"))
        };
        let lines = equality(LIVE);
        assert_eq!(lines[0], DECIDED_ROWS);
        assert!(
            lines
                .iter()
                .any(|line| line.contains("Live.State.mk.injEq"))
        );
        assert!(lines.contains(&"deriving instance DecidableEq for Live.Action".to_string()));
        assert!(lines.contains(&"deriving instance DecidableEq for Live.State".to_string()));
    }

    #[test]
    fn only_a_structure_without_a_parameter_or_a_type_compares_through_its_fields() {
        let found = |code: &str| -> Vec<String> {
            plain_structure_pattern()
                .captures_iter(code)
                .map(|found| found[1].to_string())
                .collect()
        };
        assert_eq!(
            found(
                "structure Base where\n  a : Nat\nstructure State extends Base where\n  b : Nat\n\
                 structure Pair (α : Type) where\n  c : α\nstructure Box {α : Type} where\n  d : Nat\n\
                 structure Good (s : State) : Prop where\n  e : s.a = 0\ninductive Kind where\n  | one\n"
            ),
            ["Base", "State"]
        );
    }

    #[test]
    fn a_ranking_counts_each_state_once_for_each_action() {
        let ranking = Ranking {
            broken: Vec::new(),
            entries: vec![
                "({ xs := [1, 2] }, [(1, 0)], 0, [0, 1, 1])".to_string(),
                "({ xs := [] }, [], 1, [0, 0, 0])".to_string(),
            ],
        };
        assert_eq!(ranking.pairs(), 6);
    }

    #[test]
    fn the_table_puts_entry_i_where_temporal_table_get_looks_for_it() {
        let entries: Vec<String> = (0..6).map(|at| at.to_string()).collect();
        let order: Vec<usize> = (0..6).collect();
        assert_eq!(
            braun(&entries, &order),
            "(.node (.node (.node .leaf 3 .leaf) 1 (.node .leaf 5 .leaf)) 0 (.node (.node .leaf 4 .leaf) 2 .leaf))"
        );
    }

    #[test]
    fn a_walk_lists_the_values_of_each_type_that_a_function_takes() {
        let listed = |field: &str, bound: &str| {
            let source = format!(
                "namespace Named\n\ninductive Node where\n  | left\n  | right\n\ninductive Box where\n  | full (n : Nat)\n\nstructure State where\n  at_ : {field}\n\ninductive Action where\n  | go\n\ndef step (s : State) : Action → State\n  | .go => s\n\ndef init : State := start\n\ndef good (s : State) : Prop := {bound}\n\nend Named\n"
            );
            parse(&source)
                .expect("it parses")
                .machine
                .expect("a machine")
                .listed
        };
        let node = vec![(
            "Named.Node".to_string(),
            "[Named.Node.left, Named.Node.right]".to_string(),
        )];
        let action = vec![("Named.Action".to_string(), "[Named.Action.go]".to_string())];
        let flags = vec![("Bool".to_string(), "[false, true]".to_string())];
        assert_eq!(listed("Node → Bool", "True"), node);
        assert_eq!(listed("Nat → Named.Node → Bool", "True"), node);
        assert_eq!(listed("Bool", "∀ a b : Node, a = b"), node);
        assert_eq!(listed("Node", "True"), []);
        assert_eq!(listed("Box → Bool", "True"), []);
        assert_eq!(listed("Action → Bool", "True"), action);
        assert_eq!(listed("Bool → Nat", "True"), flags);
        assert_eq!(listed("Bool", "True"), []);
    }

    #[test]
    fn a_property_names_weak_and_strong_groups_and_any_other_shape_is_left_to_its_proof() {
        let read = |assumed: &str| fairness(assumed, "Door");
        let entering = || Predicate::Named("entering".to_string());
        assert_eq!(
            read("(Temporal.weak init step entering)"),
            Some(vec![Need::Weak(entering())])
        );
        assert_eq!(
            read(
                "(fun run => Temporal.strong Door.init Door.step Door.entering run ∧ \
                 Temporal.fair .turn run ∧ Temporal.weak init step (· = .turn) run)"
            ),
            Some(vec![
                Need::Strong(entering()),
                Need::Again(".turn".to_string()),
                Need::Weak(Predicate::Term("(· = .turn)".to_string()))
            ])
        );
        for other in [
            "assumed",
            "(assumed)",
            "(Temporal.weak start step entering)",
            "(fun run => (Temporal.weak init step entering run))",
            "(fun run => Temporal.weak init step entering run ∨ Temporal.fair .turn run)",
            "(fun run => Temporal.weak init step entering other)",
            "(fun (run : Nat → Action) => Temporal.weak init step entering run)",
        ] {
            assert_eq!(read(other), None, "{other}");
        }
    }

    #[test]
    fn a_property_with_a_group_searches_for_a_fair_loop_and_ranks_its_states() {
        let spec =
            parse(include_str!("../../../tests/fixtures/fairness/Door.lean")).expect("it parses");
        let file = spec.exploration(&["Door.strong_is_enough"]).lean_code;
        assert!(
            file.contains(
                "(FormalLasso.searchFair Door.init Door.step (FormalBounded.complete \
                 [Door.Action.turn, Door.Action.enter] (by intro a; cases a <;> simp)) true \
                 [.weak (fun formal_s => decide ((· = .turn) formal_s)), \
                 .strong (fun s => decide (Door.entering s))] none"
            ),
            "{file}"
        );
        let file = spec.ranking("Door.strong_is_enough").expect("a file");
        assert!(
            file.contains(
                "[.weak (fun formal_s => decide ((· = .turn) formal_s)), \
                 .strong (fun s => decide (Door.entering s))] none"
            ),
            "{file}"
        );
        let wide =
            parse(include_str!("../../../tests/fixtures/fairness/Wide.lean")).expect("it parses");
        let file = wide.exploration(&["Wide.climbs"]).lean_code;
        assert!(file.contains("| exact false) [.weak "), "{file}");
    }

    #[test]
    fn an_invariant_is_proved_from_the_states_its_machine_reaches() {
        let spec = parse(include_str!(
            "../../../tests/fixtures/machines/Peterson.lean"
        ))
        .expect("it parses");
        let file = spec.closing(&["mutual_exclusion"]).expect("a file");
        assert!(file.contains("if g.complete then"), "{file}");
        let entry = |state: &str| Ranking {
            entries: vec![format!("({state}, [0, 0])")],
            broken: Vec::new(),
        };
        let proof = spec
            .closed_proof(&["mutual_exclusion"], &entry("Peterson.init"))
            .expect("a proof");
        assert!(
            proof.lean_code.contains(
                "theorem _root_.Peterson.mutual_exclusion.always.holds : \
                 _root_.Peterson.mutual_exclusion.always := fun actions =>\n  \
                 (_root_.Peterson.formal_closed actions)\n"
            ),
            "{}",
            proof.lean_code
        );
        assert_eq!(
            spec.closed_proof(&["mutual_exclusion"], &entry("IO.println 1")),
            None
        );
        assert_eq!([part(0, 1), part(0, 3), part(2, 3)], ["", ".1", ".2.2"]);
    }

    #[test]
    fn a_ranked_proof_needs_entries_that_name_no_code() {
        let spec = parse(LIVE).expect("it parses");
        let ranking = Ranking {
            broken: Vec::new(),
            entries: vec!["({ count := 0 }, [], 0, [1, 0])".to_string()],
        };
        let proof = spec
            .ranked_proof("Live.a_fair_reset_empties_it", &ranking)
            .expect("a proof");
        assert!(
            proof.contains(
                "Temporal.leadsTo_of_checked \
                 [.again (fun formal_a => decide (formal_a = Action.reset))]"
            ),
            "{proof}"
        );
        let eventually = spec
            .ranked_proof("Live.two_comes", &ranking)
            .expect("a proof");
        assert!(
            eventually.contains("Temporal.eventually_of_leadsTo"),
            "{eventually}"
        );
        let code = Ranking {
            broken: Vec::new(),
            entries: vec!["(IO.println 1, [], 0, [0])".to_string()],
        };
        assert_eq!(spec.ranked_proof("Live.two_comes", &code), None);
    }

    #[test]
    fn a_liveness_property_under_fairness_alone_is_checked_and_any_other_is_left_to_its_proof() {
        let spec = parse(LIVE).expect("it parses");
        let liveness = spec
            .machine
            .expect("a liveness property makes a machine")
            .liveness;
        let found: Vec<(&str, Vec<&str>, Option<&Predicate>, &Predicate)> = liveness
            .iter()
            .map(|live| {
                (
                    live.name.as_str(),
                    live.needs
                        .iter()
                        .map(|need| match need {
                            Need::Again(action) => action.as_str(),
                            Need::Weak(_) | Need::Strong(_) => "a group",
                        })
                        .collect(),
                    live.start.as_ref(),
                    &live.goal,
                )
            })
            .collect();
        assert_eq!(
            found,
            [
                (
                    "a_fair_reset_empties_it",
                    vec!["Action.reset"],
                    Some(&Predicate::Named("positive".to_string())),
                    &Predicate::Term("(fun s => s.count = 0)".to_string())
                ),
                (
                    "two_comes",
                    vec!["Action.inc", "Action.reset"],
                    None,
                    &Predicate::Term("(fun s => s.count = 2)".to_string())
                ),
                (
                    "unfair",
                    vec![],
                    Some(&Predicate::Term("(fun s => 0 < s.count)".to_string())),
                    &Predicate::Term("(fun s => s.count = 0)".to_string())
                ),
            ]
        );
    }

    #[test]
    fn a_liveness_property_is_explored_on_the_machine_s_graph_and_its_lasso_read_back() {
        let spec = parse(LIVE).expect("it parses");
        assert_eq!(
            spec.explorable(),
            [
                "Live.positive.always",
                "Live.a_fair_reset_empties_it",
                "Live.two_comes",
                "Live.unfair"
            ]
        );
        let ids = [
            "Live.a_fair_reset_empties_it",
            "Live.two_comes",
            "Live.unfair",
        ];
        let exploration = spec.exploration(&ids);
        assert_eq!(exploration.ids, ids);
        assert!(exploration.lean_code.contains(
            "instance : DecidablePred Live.positive := fun s => by unfold Live.positive; first | (split <;> infer_instance) | infer_instance\nnamespace Live\n#eval IO.println (FormalLasso.report \"formal-bounded\" \"Live.a_fair_reset_empties_it\" (FormalLasso.search Live.init Live.step (FormalBounded.complete [Live.Action.inc, Live.Action.reset] (by intro a; cases a <;> simp)) [Action.reset] (some (fun s => decide (Live.positive s))) (fun formal_s => decide ((fun s => s.count = 0) formal_s)) 10 100000))\nend Live"
        ), "{}", exploration.lean_code);
        assert!(exploration.lean_code.contains(
            "[Action.inc, Action.reset] none (fun formal_s => decide ((fun s => s.count = 2) formal_s))"
        ));
        assert_ne!(
            spec.exploration_key(ids[0], false),
            spec.exploration_key(ids[1], false)
        );
        let read = read_exploration(
            &exploration,
            &[
                "formal-bounded Live.a_fair_reset_empties_it bounded 10 3\n",
                "formal-bounded Live.two_comes lasso\u{1f}[]\u{1f}[Live.Action.inc, Live.Action.reset]\n",
                "formal-bounded Live.unfair lasso\u{1f}[Live.Action.inc, Live.Action.inc]\u{1f}[Live.Action.inc]\n",
            ],
        );
        assert_eq!(
            read,
            [
                (
                    ids[0].to_string(),
                    Explored::Bounded {
                        depth: 10,
                        states: 3,
                        runs: 0,
                        steps: 0
                    }
                ),
                (
                    ids[1].to_string(),
                    Explored::Lasso {
                        prefix: "[]".to_string(),
                        cycle: "[Live.Action.inc, Live.Action.reset]".to_string(),
                    }
                ),
                (
                    ids[2].to_string(),
                    Explored::Lasso {
                        prefix: "[Live.Action.inc, Live.Action.inc]".to_string(),
                        cycle: "[Live.Action.inc]".to_string(),
                    }
                ),
            ]
        );
    }

    #[test]
    fn the_finite_search_runs_a_softened_copy_and_the_refutation_runs_the_spec() {
        let spec = parse(&COUNTER.replace("def step", "open Classical in\nnoncomputable def step"))
            .expect("it parses");
        let search = spec
            .finite("count_below_three", 4)
            .expect("a named action type");
        assert!(
            search.contains("def FormalFinite.size : Nat := 4"),
            "{search}"
        );
        assert!(!search.contains("noncomputable"), "{search}");
        assert!(!search.contains("open Classical"), "{search}");
        let broken = Broken {
            trace: "[Counter.Action.inc]".to_string(),
            witness: "0 1".to_string(),
        };
        let proof = spec.refuted_by("count_below_three", &broken);
        assert!(proof.contains("noncomputable def step"), "{proof}");
        assert!(!proof.contains("FormalFinite"), "{proof}");
        assert!(
            proof.contains("formal_refuted : Prop := ¬ _root_.Counter.count_below_three.always\n"),
            "{proof}"
        );
        assert!(
            proof.contains("have h := h [Counter.Action.inc]\n"),
            "{proof}"
        );
        assert!(
            proof.ends_with("#formal_holds \"Counter.count_below_three.always.formal_refuted\"\n"),
            "{proof}"
        );
    }

    #[test]
    fn a_learned_clause_becomes_an_invariant_of_the_proof_and_not_of_the_spec() {
        let spec = parse(COUNTER).expect("it parses");
        let clause = "s.count = 0".to_string();
        let (extended, definitions) = spec
            .with_learned(std::slice::from_ref(&clause))
            .expect("a machine");
        assert_eq!(
            extended.invariants(),
            ["count_below_three", "formal_learned_0"]
        );
        assert_eq!(spec.invariants(), ["count_below_three"]);
        assert!(definitions.contains("def _root_.Counter.formal_learned_0 (s : _root_.Counter.State) : Prop := s.count = 0"), "{definitions}");
        assert!(extended.source.ends_with(&format!("{definitions}\n")));
        assert!(!spec.source.contains("formal_learned"));
        assert!(spec.with_learned(&[]).is_none());
    }

    #[test]
    fn a_spec_that_exports_a_symbol_gets_no_native_program() {
        let spec = parse(COUNTER).expect("it parses");
        let program = |spec: &LeanSpec| spec.program(&["count_below_three"], Clauses::Plain);
        assert!(program(&spec).is_some_and(|text| text.contains("def main : IO Unit")));
        let exporting = parse(&COUNTER.replace("def step", "@[export lean_nat_add] def step"));
        assert_eq!(program(&exporting.expect("it parses")), None);
    }

    #[test]
    fn a_wider_program_adds_its_instances_and_samples_the_actions() {
        let spec = parse(COUNTER).expect("it parses");
        let plain = spec
            .program(&["count_below_three"], Clauses::Plain)
            .expect("a machine");
        assert!(!plain.contains(WIDER) && plain.contains("(formal_listed Counter.Action)"));
        let wider = spec
            .wider_program(&["count_below_three"])
            .expect("a machine");
        assert_eq!(
            wider
                .replace(&format!("{WIDER}\n"), "")
                .replace("formal_some", "formal_listed"),
            plain
        );
    }

    #[test]
    fn a_broken_step_is_stated_over_the_spec_itself() {
        let spec = parse(COUNTER).expect("it parses");
        let step = BrokenStep {
            state: "{ count := 2 }".to_string(),
            action: "Counter.Action.inc".to_string(),
            next: "{ count := 3 }".to_string(),
            witness: String::new(),
        };
        let invariant = "_root_.Counter.count_below_three";
        let proof = spec
            .broken_by(&["count_below_three"], "count_below_three", &step)
            .expect("a machine");
        assert!(!proof.contains("FormalFinite"), "{proof}");
        assert!(
            proof.contains(&format!("example : ({invariant} ({{ count := 2 }} : _root_.Counter.State)) ∧ _root_.Counter.step ({{ count := 2 }} : _root_.Counter.State) (Counter.Action.inc) = ({{ count := 3 }} : _root_.Counter.State) ∧ ¬ {invariant} ({{ count := 3 }} : _root_.Counter.State) := by")),
            "{proof}"
        );
        let excluded = spec
            .ruled_out(&["count_below_three"], "{ count := 4 }")
            .expect("a machine");
        assert!(
            excluded.contains(&format!(
                "example : ¬ ({invariant} ({{ count := 4 }} : _root_.Counter.State)) := by"
            )),
            "{excluded}"
        );
        assert_eq!(spec.ruled_out(&[], "{ count := 4 }"), None);
    }

    #[test]
    fn existential_clauses_are_learned_only_when_asked_for() {
        let spec = parse(COUNTER).expect("it parses");
        let asked = |kind| {
            spec.candidates(&["count_below_three"], 3, kind)
                .expect("a machine")
        };
        let lang = "formal_lang Counter.State 2";
        assert!(asked(Clauses::Plain).contains(&format!("{lang} 0 from")));
        assert!(asked(Clauses::Existential).contains(&format!("{lang} 1 from")));
        assert!(asked(Clauses::Comparing).contains(&format!("{lang} 2 from")));
        assert!(asked(Clauses::Constant).contains(&format!("{lang} 3 from")));
        assert!(asked(Clauses::Equal).contains(&format!("{lang} 4 from")));
    }

    #[test]
    fn the_history_file_reads_the_step_of_the_machine() {
        let spec = parse(COUNTER).expect("it parses");
        let history = spec.history().expect("a machine");
        assert!(history.starts_with("import FormalLearn\n"), "{history}");
        assert!(
            history.ends_with("#formal_history \"formal-learned\" Counter.State Counter.step Counter.Action Counter.init\n"),
            "{history}"
        );
        assert_eq!(
            parse(&COUNTER.replace("def init", "def start"))
                .expect("it parses")
                .history(),
            None
        );
    }

    #[test]
    fn every_learned_clause_in_a_message_is_read() {
        let printed = [
            "formal-learned ∀ v0 : Nat,\n  s.a v0\nformal-learned s.b\n",
            "other",
        ];
        assert_eq!(read_learned(&printed), ["∀ v0 : Nat, s.a v0", "s.b"]);
        assert_eq!(read_learned(&["formal-learned \n"]), Vec::<String>::new());
        let said = "formal-learned p\u{1f}(0)\u{1f}[A.go]\nformal-learned q\u{1f}\u{1f}{ n := 1 }\u{1f}A.go\u{1f}{ n := 2 }\nformal-learned r\u{1f}\u{1f}[by run_tac x]\nformal-learned s\n";
        assert_eq!(
            read_breaking(said),
            [
                (
                    "p".to_string(),
                    Breaking::Run(Broken {
                        trace: "[A.go]".to_string(),
                        witness: "(0)".to_string(),
                    })
                ),
                (
                    "q".to_string(),
                    Breaking::Step(BrokenStep {
                        state: "{ n := 1 }".to_string(),
                        action: "A.go".to_string(),
                        next: "{ n := 2 }".to_string(),
                        witness: String::new(),
                    })
                )
            ]
        );
    }

    #[test]
    fn the_layered_bound_states_every_list_of_at_most_that_many_actions() {
        let spec = parse(COUNTER).expect("it parses");
        let layers = [vec!["s.count = 0".to_string()], Vec::new(), Vec::new()];
        let proof = spec
            .layered("count_below_three", &layers)
            .expect("a machine");
        assert!(proof.contains("formal_symbolic : Prop := ∀ actions, actions.length ≤ 2 → _root_.Counter.count_below_three (List.foldl _root_.Counter.step _root_.Counter.init actions)\n"), "{proof}");
        assert!(proof.contains("def _root_.Counter.formal_layer_0_0 (s : _root_.Counter.State) : Prop := s.count = 0\n"), "{proof}");
        assert!(
            proof.ends_with("#formal_holds \"Counter.count_below_three.formal_symbolic\"\n"),
            "{proof}"
        );
        assert_eq!(spec.layered("count_below_three", &[]), None);
    }

    #[test]
    fn the_softened_copy_leaves_the_library_as_it_is() {
        let spec = parse(FLIP).expect("it parses");
        let soft = softened(&spec.source);
        assert!(soft.contains(include_str!("../lean/Temporal.lean").trim()));
        assert!(soft.contains("abbrev done (s : State) : Prop"));
    }

    #[test]
    fn every_spelling_of_noncomputable_is_softened() {
        for spelling in [
            "noncomputable  def f := 1",
            "noncomputable abbrev f := 1",
            "noncomputable private def f := 1",
            "open Classical in noncomputable def f := 1",
            "noncomputable section",
        ] {
            let soft = softened(spelling);
            assert!(
                !soft.contains("noncomputable") && !soft.contains("Classical"),
                "{soft}"
            );
        }
    }

    #[test]
    fn the_softened_copy_lets_lean_decide_a_helper_predicate() {
        for (spelled, soft) in [
            (
                "def near (a b : Nat) : Prop := a = b",
                "abbrev near (a b : Nat) : Prop := a = b",
            ),
            (
                "noncomputable def near (a b : Nat) :\n    Prop :=\n  a = b",
                " abbrev near (a b : Nat) :\n    Prop :=\n  a = b",
            ),
            (
                "def near : Nat → Prop := fun _ => True",
                "abbrev near : Nat → Prop := fun _ => True",
            ),
            (
                "def two : Nat := 2\ndef near : Prop := True",
                "abbrev two : Nat := 2\nabbrev near : Prop := True",
            ),
            (
                "def near (k : Nat := 0) : Prop := k = 0",
                "abbrev near (k : Nat := 0) : Prop := k = 0",
            ),
            (
                "def near : Nat → Prop\n  | x => x = 0",
                "abbrev near : Nat → Prop\n  | x => x = 0",
            ),
            (
                "def near (x : Nat) := x = 0",
                "abbrev near (x : Nat) := x = 0",
            ),
            (
                "/-- why -/ @[simp] private def near : Prop := True",
                "/-- why -/ @[simp] private abbrev near : Prop := True",
            ),
            (
                "theorem default : undef = undef := rfl",
                "theorem default : undef = undef := rfl",
            ),
        ] {
            assert_eq!(softened(spelled), soft);
        }
    }

    #[test]
    fn a_step_unfolds_the_helpers_only_after_the_split() {
        let spec = parse(&COUNTER.replace(
            "def step",
            "def full (s : State) (k : Nat) : Prop := s.count = k\n\ndef step",
        ))
        .expect("it parses");
        let proof = spec.steps(&["count_below_three"]).lean_code;
        let step = proof
            .split_once("cases a <;> ")
            .expect("the step splits the action")
            .1;
        let (before, after) = step
            .split_once("(repeat' split)")
            .expect("the step splits the guards");
        assert!(before.contains("_root_.Counter.step"), "{before}");
        assert!(!before.contains("_root_.Counter.full"), "{before}");
        assert!(after.contains("_root_.Counter.full"), "{after}");
    }

    #[test]
    fn what_the_finite_search_printed_is_read_back() {
        let printed = [
            "formal-finite p broken 0 1\u{1f}[A.x 0,\n A.y]\n",
            "formal-finite q kept\n",
        ];
        assert_eq!(
            read_finite("p", &printed),
            Some(Some(Broken {
                trace: "[A.x 0, A.y]".to_string(),
                witness: "0 1".to_string()
            }))
        );
        assert_eq!(read_finite("q", &printed), Some(None));
        assert_eq!(read_finite("r", &printed), None);
    }

    #[test]
    fn each_invariant_starts_on_its_own_line_in_the_starts_and_in_the_steps() {
        let spec = parse(COUNTER).expect("it parses");
        assert_eq!(spec.invariants(), ["count_below_three"]);
        for (search, theorem) in [
            (spec.starts(&["count_below_three"]), "formal_start"),
            (spec.steps(&["count_below_three"]), "formal_step"),
        ] {
            let (name, line) = &search.lines[0];
            assert_eq!(name, "count_below_three");
            let at = usize::try_from(*line).expect("a line") - 1;
            let shown = format!("theorem _root_.Counter.count_below_three.{theorem}");
            assert!(
                search
                    .lean_code
                    .lines()
                    .nth(at)
                    .is_some_and(|line| line.starts_with(&shown)),
                "{}",
                search.lean_code
            );
        }
        assert!(
            !spec
                .steps(&["count_below_three"])
                .lean_code
                .contains("formal_start")
        );
    }

    #[test]
    fn every_file_the_chain_closes_takes_the_memory_without_moving_a_line() {
        let spec = parse(COUNTER).expect("it parses");
        let invariant = ["count_below_three"];
        for file in [
            spec.starts(&invariant).lean_code,
            spec.steps(&invariant).lean_code,
            spec.inductive_proof(&invariant, 1).lean_code,
            spec.symbolic("count_below_three", 2),
        ] {
            assert!(file.contains("formal_first ["), "{file}");
            assert_eq!(file.matches("\nset_option formal.memory \"\"\n").count(), 1);
            let remembered = remembering(&file, "5:1,7:3");
            assert_eq!(remembered.lines().count(), file.lines().count());
            assert_eq!(
                remembered.replace("\"5:1,7:3\"", "\"\""),
                file,
                "only the memory line changes"
            );
        }
    }

    #[test]
    fn an_inductive_proof_proves_every_invariant_it_assumes() {
        let spec = parse(COUNTER).expect("it parses");
        let inductive = spec.inductive_proof(&["count_below_three"], 1);
        let line = |at: u32| {
            let at = usize::try_from(at).expect("a line") - 1;
            inductive
                .lean_code
                .lines()
                .nth(at)
                .unwrap_or_default()
                .to_string()
        };
        assert!(
            line(inductive.starts[0])
                .starts_with("theorem _root_.Counter.count_below_three.formal_start "),
            "{inductive:?}"
        );
        assert!(
            line(inductive.results)
                .starts_with("theorem _root_.Counter.count_below_three.always.holds "),
            "{inductive:?}"
        );
        let proof = inductive.lean_code;
        assert!(proof.starts_with("import FormalGround\n"), "{proof}");
        assert!(
            proof.contains("theorem _root_.Counter.count_below_three.always.holds"),
            "{proof}"
        );
        let composed = spec.compose_all(&["A.x", "A.y"], &proof).lean_code;
        assert!(
            composed.ends_with("#formal_holds \"A.x\"\n#formal_holds \"A.y\"\n"),
            "{composed}"
        );
    }

    #[test]
    fn the_symbolic_check_is_held_to_its_statement_and_starts_at_init() {
        let spec = parse(COUNTER).expect("it parses");
        let none = spec.symbolic("count_below_three", 0);
        assert!(
            none.contains(
                "formal_symbolic : Prop := _root_.Counter.count_below_three _root_.Counter.init\n"
            ),
            "{none}"
        );
        let two = spec.symbolic("count_below_three", 2);
        assert!(two.contains("formal_symbolic : Prop := ∀ a0 a1, _root_.Counter.count_below_three (_root_.Counter.step (_root_.Counter.step _root_.Counter.init a0) a1)\n"), "{two}");
        assert!(
            two.ends_with("#formal_holds \"Counter.count_below_three.formal_symbolic\"\n"),
            "{two}"
        );
    }

    #[test]
    fn a_noncomputable_step_makes_run_noncomputable() {
        let spec =
            parse(&COUNTER.replace("def step", "noncomputable def step")).expect("it parses");
        assert!(
            spec.source.contains("noncomputable def _root_.Counter.run"),
            "{}",
            spec.source
        );
    }

    #[test]
    fn a_proof_declares_its_theorems_under_the_names_lean_gives_them() {
        let proof = "namespace N\n\
            private theorem helper : 1 = 1 := rfl\n\
            theorem foo.{u} (α : Sort u) (a : α) : a = a := rfl\n\
            open Nat in lemma bar : 2 = 2 := rfl\n\
            theorem _root_.top : 3 = 3 := rfl\n\
            theorem a : 4 = 4 := rfl theorem b : 5 = 5 := rfl\n\
            def note : String := \"theorem fake : True\"\n\
            end N\n";
        assert_eq!(
            declared_theorems(proof),
            ["N.helper", "N.foo", "N.bar", "top", "N.a", "N.b"]
        );
    }

    #[test]
    fn a_definition_after_open_or_set_option_in_on_its_line_is_found() {
        for prefix in [
            "open Classical in noncomputable def step",
            "set_option linter.unusedVariables false in noncomputable def step",
            "open Nat in set_option linter.unusedVariables false in noncomputable def step",
        ] {
            let spec = parse(&COUNTER.replace("def step", prefix)).expect("it finds the machine");
            assert!(
                spec.properties
                    .contains(&"Counter.count_below_three.always".to_string()),
                "{prefix}: {:?}",
                spec.properties
            );
            assert!(
                spec.source.contains("noncomputable def _root_.Counter.run"),
                "{prefix}"
            );
        }
        let stated = parse(&DEMO.replace(
            "end Demo",
            "open Nat in def one_plus_one : Prop := 1 + 1 = 2\n\nend Demo",
        ))
        .expect("it registers the property");
        assert!(
            stated.properties.contains(&"Demo.one_plus_one".to_string()),
            "{:?}",
            stated.properties
        );
    }

    fn with_reachable() -> LeanSpec {
        parse(&LIVE.replace(
            "end Live",
            "def two : Prop := Temporal.reachable init step (fun s => s.count = 2)\n\ndef named : Prop := Temporal.reachable Live.init Live.step positive\n\ndef elsewhere : Prop := Temporal.reachable (0 : Nat) (fun n (_ : Action) => n) (fun n => n = 1)\n\nend Live",
        ))
        .expect("it parses")
    }

    #[test]
    fn a_goal_keeps_its_strings_and_a_string_adds_no_definition() {
        let spec = parse(&LIVE.replace(
            "end Live",
            "def label : String := r#\"a \" def raw \" b\"#\n\ndef shown : Prop := Temporal.reachable init step (fun s => toString s.count = \"2 def fake\")\n\nend Live",
        ))
        .expect("it parses");
        let machine = spec.machine.as_ref().expect("a machine");
        assert!(
            machine.reachable.contains(&(
                "shown".to_string(),
                Predicate::Term("(fun s => toString s.count = \"2 def fake\")".to_string())
            )),
            "{:?}",
            machine.reachable
        );
        assert!(
            spec.definitions
                .iter()
                .all(|name| !name.ends_with("fake") && !name.ends_with("raw")),
            "{:?}",
            spec.definitions
        );
        let refused = parse("namespace Bad\n\nabbrev p : Prop := \"yes\" = \"yes\"\n\nend Bad\n");
        let said = refused.err().map(|e| e.to_string()).unwrap_or_default();
        assert!(said.contains("\"yes\" = \"yes\""), "{said}");
    }

    #[test]
    fn an_invariant_after_another_command_on_its_line_is_found() {
        let spec = parse(&COUNTER.replace(
            "def count_below_three : State → Prop := fun s => s.count < 3",
            "section Inv def count_below_three : State → Prop := fun s => s.count < 3 end Inv",
        ))
        .expect("it parses");
        assert!(
            spec.properties
                .contains(&"Counter.count_below_three.always".to_string()),
            "{:?}",
            spec.properties
        );
    }

    #[test]
    fn a_step_in_a_noncomputable_section_on_its_line_makes_run_noncomputable() {
        let spec = parse(&COUNTER.replace(
            "def step (s : State) : Action → State\n  | .inc => ⟨s.count + 1⟩\n  | .reset => ⟨0⟩",
            "noncomputable section def step (s : State) (a : Action) : State := match a with | .inc => ⟨s.count + 1⟩ | .reset => ⟨0⟩ end",
        ))
        .expect("it parses");
        assert!(
            spec.source.contains("noncomputable def _root_.Counter.run"),
            "{}",
            spec.source
        );
    }

    #[test]
    fn a_string_of_an_imported_spec_adds_no_definition() {
        let dir = TempDir::new().expect("a temporary directory");
        write(
            &dir,
            "Lib.lean",
            "namespace Lib\n\ndef msg : String :=\n  \"use def fake here\"\n\ndef triple (n : Nat) : Nat := 3 * n\n\nend Lib\n",
        );
        let spec = LeanSpec::load(&write(
            &dir,
            "User.lean",
            "import Spec.Lib\n\nnamespace User\n\ndef p : Prop := ∀ n, Lib.triple n = 3 * n\n\nend User\n",
        ))
        .expect("it loads");
        assert!(
            spec.definitions.contains(&"Lib.triple".to_string()),
            "{:?}",
            spec.definitions
        );
        assert!(
            spec.definitions.iter().all(|name| !name.ends_with("fake")),
            "{:?}",
            spec.definitions
        );
    }

    #[test]
    fn a_reachability_property_over_the_machine_is_explored_and_any_other_is_left_to_its_proof() {
        let spec = with_reachable();
        let machine = spec.machine.as_ref().expect("a machine");
        assert_eq!(
            machine.reachable,
            [
                (
                    "two".to_string(),
                    Predicate::Term("(fun s => s.count = 2)".to_string())
                ),
                (
                    "named".to_string(),
                    Predicate::Named("positive".to_string())
                ),
            ]
        );
        let ids = ["Live.two", "Live.named", "Live.step"];
        assert_eq!(spec.explorable()[4..], ids[..2]);
        assert_eq!(spec.stepped().as_deref(), Some("Live.step"));
        let exploration = spec.exploration(&ids);
        assert_eq!(exploration.ids, ids);
        assert!(exploration.lean_code.contains(
            "(FormalReach.search (rfl : _root_.Live.two = Temporal.reachable _root_.Live.init _root_.Live.step (fun s => s.count = 2)) Live.init Live.step (FormalBounded.complete [Live.Action.inc, Live.Action.reset] (by intro a; cases a <;> simp)) true (fun formal_s => decide ((fun s => s.count = 2) formal_s)) 10 100000))"
        ), "{}", exploration.lean_code);
        let keys: Vec<String> = ids
            .iter()
            .map(|id| spec.exploration_key(id, false))
            .collect();
        assert!(keys[0] != keys[1] && keys[1] != keys[2]);
        let read = read_exploration(
            &exploration,
            &[
                "formal-bounded Live.two reached [Live.Action.inc,\n Live.Action.inc]\n",
                "formal-bounded Live.named unreached false 2 5\n",
                "formal-bounded Live.step idle 10 3\u{1f}Live.Action.reset\n",
            ],
        );
        let found: Vec<Explored> = read.into_iter().map(|(_, explored)| explored).collect();
        assert_eq!(
            found,
            [
                Explored::Reached("[Live.Action.inc,\n Live.Action.inc]".to_string()),
                Explored::Unreached {
                    settled: false,
                    depth: 2,
                    states: 5
                },
                Explored::Idle {
                    actions: vec!["Live.Action.reset".to_string()],
                    depth: 10,
                    states: 3
                },
            ]
        );
    }

    #[test]
    fn a_trace_becomes_the_proof_of_a_reachability_property_alone() {
        let spec = with_reachable();
        let proof = spec.witness("Live.two", "[]").expect("a reachability");
        assert!(proof.starts_with("theorem _root_.Live.two.holds : _root_.Live.two := by\n  unfold _root_.Live.two Temporal.reachable\n  refine ⟨[], ?_⟩\n"), "{proof}");
        assert_eq!(spec.witness("Live.two_comes", "[]"), None);
    }

    #[test]
    fn a_reachability_property_alone_makes_a_machine() {
        let spec = parse(
            "import Formal.Temporal\nnamespace R\ninductive Action where\n  | up\ndef init : Nat := 0\ndef step (n : Nat) : Action → Nat\n  | .up => n + 1\ndef three : Prop := Temporal.reachable init step (fun n => n = 3)\nend R\n",
        )
        .expect("it parses");
        assert_eq!(spec.explorable(), ["R.three"]);
    }

    #[test]
    fn a_machine_with_liveness_alone_leaves_run_to_the_spec() {
        let live = liveness_alone().replace(
            "end Live",
            "def run (actions : List Action) : State := actions.foldl step init\n\nend Live",
        );
        let spec = parse(&live).expect("a spec with no invariant may define run");
        let machine = spec
            .machine
            .as_ref()
            .expect("its liveness properties make a machine");
        assert_eq!(machine.invariants, Vec::<String>::new());
        assert_eq!(machine.liveness.len(), 3);
        assert!(!spec.source.contains("_root_.Live.run"), "{}", spec.source);
    }

    fn liveness_alone() -> String {
        LIVE.replace(
            "def positive : State → Prop := fun s => 0 < s.count\n\n",
            "",
        )
        .replace("positive (", "(fun s => 0 < s.count) (")
    }

    #[test]
    fn a_machine_with_liveness_alone_compares_its_own_run_and_derives_nothing_for_the_search() {
        let spec = parse(&liveness_alone().replace(
            "end Live",
            "/-- Runs.\n\n  code: src/live.rs run\n-/\ndef run (actions : List Action) : State := actions.foldl step init\n\ndef run.inputs : List (List Action) := [[], [.inc]]\n\nend Live",
        ))
        .expect("a spec with no invariant may compare its own run");
        let evaluation = spec.evaluation(&["Live.run"]);
        assert!(!evaluation.contains("FormalBounded.traces"), "{evaluation}");
        assert!(
            evaluation.contains("FormalDraw.inputs _root_.Live.run.inputs 100"),
            "{evaluation}"
        );
        let search = spec.search(&["Live.two_comes"]).lean_code;
        assert!(!search.contains("deriving instance"), "{search}");
    }

    #[test]
    fn a_liveness_property_whose_body_holds_a_blank_or_comment_line_is_read_whole() {
        let spec = parse(&liveness_alone().replace(
            "def unfair : Prop :=",
            "def or_small : Prop :=\n  Temporal.eventually init step (fun _ => True) (fun s => s.count = 2)\n\n  -- or it stays small\n  ∨ Temporal.always init step (fun s => s.count ≤ 2)\n\ndef unfair : Prop :=",
        ))
        .expect("it parses");
        let names: Vec<String> = spec
            .machine
            .expect("its liveness properties make a machine")
            .liveness
            .into_iter()
            .map(|live| live.name)
            .collect();
        assert_eq!(names, ["a_fair_reset_empties_it", "two_comes", "unfair"]);
    }

    #[test]
    fn a_liveness_property_in_an_indented_namespace_ends_at_the_next_declaration() {
        let spec = parse(
            "namespace Live\n\n  inductive Action where\n    | inc\n\n  def init : Nat := 0\n\n  def step (n : Nat) : Action → Nat\n    | .inc => n + 1\n\n  def one_comes : Prop :=\n    Temporal.eventually init step (Temporal.fair Action.inc) (fun n => n = 1)\n  def two_comes : Prop :=\n    Temporal.eventually init step\n      (Temporal.fair Action.inc) (fun n => n = 2)\n  theorem unrelated : True := trivial\n\nend Live\n",
        )
        .expect("it parses");
        let names: Vec<String> = spec
            .machine
            .expect("its liveness properties make a machine")
            .liveness
            .into_iter()
            .map(|live| live.name)
            .collect();
        assert_eq!(names, ["one_comes", "two_comes"]);
    }

    #[test]
    fn a_machine_walks_two_million_states_natively_unless_its_spec_says_otherwise() {
        let plain = parse(COUNTER).expect("it parses");
        let raised = parse(&COUNTER.replace(
            "end Counter",
            "def states : Nat := 5_000_000\n\nend Counter",
        ))
        .expect("it parses");
        assert_eq!(
            (plain.native_budget(), raised.native_budget()),
            (2_000_000, 5_000_000)
        );
    }

    #[test]
    fn a_machine_may_write_its_states_on_the_next_line() {
        for written in [
            "def states : Nat :=\n  5000000",
            "def states : Nat := -- five million\n  5000000",
        ] {
            let spec = parse(&COUNTER.replace("end Counter", &format!("{written}\n\nend Counter")))
                .expect("it parses");
            assert_eq!(spec.native_budget(), 5_000_000, "{written}");
        }
    }

    #[test]
    fn a_machine_whose_states_does_not_fit_is_refused_with_the_largest_it_takes() {
        let refused = parse(&COUNTER.replace(
            "end Counter",
            "def states : Nat := 5000000000\n\nend Counter",
        ));
        let Err(error @ SpecError::States { .. }) = refused else {
            panic!("refused for its states, got {refused:?}");
        };
        assert!(error.to_string().contains("4294967295"), "{error}");
    }

    #[test]
    fn a_machine_whose_states_is_not_a_numeral_is_refused() {
        let refused = parse(&COUNTER.replace(
            "end Counter",
            "def states : Nat := 2 * 1000000\n\nend Counter",
        ));
        assert!(
            matches!(&refused, Err(SpecError::States { value, .. }) if value == "2 * 1000000"),
            "{refused:?}"
        );
    }

    #[test]
    fn a_spec_without_a_machine_may_define_states_as_it_likes() {
        let spec = parse(
            "namespace Plain\n\ndef states : Nat := 2 * 3\n\ndef six : Prop := states = 6\n\nend Plain\n",
        )
        .expect("it parses");
        assert_eq!(spec.native_budget(), 2_000_000);
    }

    #[test]
    fn a_machine_that_defines_run_is_refused() {
        let refused = parse(&COUNTER.replace(
            "end Counter",
            "def run (actions : List Action) : State := actions.foldl step init\n\nend Counter",
        ));
        assert!(
            matches!(refused, Err(SpecError::MachineRun(_))),
            "{refused:?}"
        );
    }

    #[test]
    fn the_search_derives_the_machine_types_and_unfolds_each_invariant() {
        let spec = parse(COUNTER).expect("it parses");
        let search = spec.search(&["Counter.count_below_three.always"]);
        for line in [
            "deriving instance Plausible.Arbitrary for Counter.Action",
            "deriving instance Plausible.Shrinkable for Counter.State",
            "deriving instance Repr for Counter.Action",
            "open FormalRefute in example : _root_.Counter.count_below_three.always := by unfold _root_.Counter.count_below_three.always _root_.Counter.count_below_three; plausible (config := { randomSeed := some 0 })",
        ] {
            assert!(search.lean_code.contains(line), "{line}");
        }
    }

    #[test]
    fn the_search_key_is_its_own() {
        let spec = demo();
        assert_ne!(
            spec.search_key("Demo.double_even"),
            spec.key("Demo.double_even")
        );
        assert_ne!(
            spec.search_key("Demo.double_even"),
            spec.search_key("Demo.double_mono")
        );
    }

    #[test]
    fn the_answers_key_is_not_the_key_of_a_property_of_the_same_name() {
        let spec = demo();
        assert_ne!(
            spec.answers_key("Demo.double_even"),
            spec.key("Demo.double_even")
        );
        assert_ne!(
            spec.answers_key("Demo.double"),
            parse(&DEMO.replace("n + n", "2 * n"))
                .expect("it parses")
                .answers_key("Demo.double")
        );
    }

    #[test]
    fn a_line_outside_the_proof_maps_to_nothing() {
        let composed = demo().compose("Demo.double_even", "theorem t : True := trivial");
        assert_eq!(composed.proof_line(1), None);
        assert_eq!(composed.proof_line(composed.offset), None);
        assert_eq!(composed.proof_line(composed.offset + 1), Some(1));
        assert_eq!(composed.proof_line(composed.offset + 2), None);
    }

    const TEXT: &str = "import Mathlib\n\nnamespace Text\n\ndef blank (s : List Char) : Bool := s.all (· = ' ')\n\nend Text\n";

    const USES: &str = "import Spec.Text\n\nnamespace Uses\n\ndef blank_is_all_space : Prop := ∀ s, Text.blank s = true → ∀ c ∈ s, c = ' '\n\nend Uses\n";

    fn write(dir: &TempDir, name: &str, text: &str) -> String {
        let path = dir.path().join(name);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("a directory");
        }
        fs::write(&path, text).expect("written");
        path.to_string_lossy().to_string()
    }

    #[test]
    fn the_definitions_of_an_imported_spec_are_unfolded_too() {
        let dir = TempDir::new().expect("a temporary directory");
        write(&dir, "Text.lean", TEXT);
        let spec = LeanSpec::load(&write(&dir, "Uses.lean", USES)).expect("it loads");
        assert!(
            spec.definitions.contains(&"Text.blank".to_string()),
            "{:?}",
            spec.definitions
        );
        assert!(spec.opening().contains("Text.blank"), "{}", spec.opening());
        let live = LeanSpec::load(&write(
            &dir,
            "Live.lean",
            "import Formal.Temporal\n\nnamespace Live\n\ndef p : Prop := True\n\nend Live\n",
        ))
        .expect("it loads");
        assert!(
            live.definitions
                .iter()
                .all(|name| !name.starts_with("Temporal.")),
            "{:?}",
            live.definitions
        );
    }

    #[test]
    fn an_imported_definition_keeps_the_name_lean_gives_it() {
        let dir = TempDir::new().expect("a temporary directory");
        write(
            &dir,
            "Base.lean",
            "namespace Base\n\nnamespace Inner\n\ndef k : Nat := 1\n\nend Inner\n\ndef two : Nat := 2\n\ndef _root_.top : Nat := 3\n\nend Base\n",
        );
        let spec = LeanSpec::load(&write(
            &dir,
            "Uses.lean",
            "import Spec.Base\n\nnamespace Uses\n\ndef p : Prop := Base.two = 2\n\nend Uses\n",
        ))
        .expect("it loads");
        for name in ["Base.Inner.k", "Base.two", "top"] {
            assert!(
                spec.definitions.contains(&name.to_string()),
                "{name}: {:?}",
                spec.definitions
            );
        }
        assert!(
            spec.definitions
                .iter()
                .all(|name| name != "Inner.k" && !name.contains("_root_")),
            "{:?}",
            spec.definitions
        );
    }

    #[test]
    fn an_imported_spec_comes_before_the_spec_and_its_imports_go_to_the_top() {
        let dir = TempDir::new().expect("a temporary directory");
        write(&dir, "Text.lean", TEXT);
        let spec = LeanSpec::load(&write(&dir, "Uses.lean", USES)).expect("it loads");
        assert_eq!(spec.properties, ["Uses.blank_is_all_space"]);
        assert!(
            spec.source.starts_with("import Mathlib\n"),
            "{}",
            spec.source
        );
        assert!(!spec.source.contains("Spec.Text"), "{}", spec.source);
        let text = spec
            .source
            .find("namespace Text")
            .expect("the import is in");
        let uses = spec.source.find("namespace Uses").expect("the spec is in");
        assert!(text < uses, "{}", spec.source);
        let composed = spec.compose("Uses.blank_is_all_space", "theorem t : True := trivial");
        assert!(
            composed.lean_code.starts_with("import Mathlib\n"),
            "{}",
            composed.lean_code
        );
        assert!(
            composed.lean_code.contains("namespace Text"),
            "{}",
            composed.lean_code
        );
    }

    #[test]
    fn a_spec_without_a_spec_import_reads_as_its_own_text() {
        let dir = TempDir::new().expect("a temporary directory");
        let text = TEXT.replace("end Text", "def p : Prop := True\n\nend Text");
        let spec = LeanSpec::load(&write(&dir, "Text.lean", &text)).expect("it loads");
        assert_eq!(spec.source, text);
    }

    #[test]
    fn an_edit_to_an_imported_spec_moves_the_keys_of_the_spec() {
        let dir = TempDir::new().expect("a temporary directory");
        write(&dir, "Text.lean", TEXT);
        let path = write(&dir, "Uses.lean", USES);
        let before = LeanSpec::load(&path)
            .expect("it loads")
            .key("Uses.blank_is_all_space");
        write(&dir, "Text.lean", &TEXT.replace("(· = ' ')", "(· == ' ')"));
        let after = LeanSpec::load(&path)
            .expect("it loads")
            .key("Uses.blank_is_all_space");
        assert_ne!(before, after);
    }

    #[test]
    fn a_spec_imported_twice_comes_in_once_and_a_nested_name_is_a_directory() {
        let dir = TempDir::new().expect("a temporary directory");
        write(&dir, "Lib/Text.lean", TEXT);
        write(
            &dir,
            "Words.lean",
            "import Spec.Lib.Text\n\nnamespace Words\n\ndef none : List Char := []\n\nend Words\n",
        );
        let path = write(
            &dir,
            "Uses.lean",
            &USES.replace(
                "import Spec.Text",
                "import Spec.Lib.Text\nimport Spec.Words",
            ),
        );
        let spec = LeanSpec::load(&path).expect("it loads");
        assert_eq!(
            spec.source.matches("namespace Text").count(),
            1,
            "{}",
            spec.source
        );
        assert!(spec.source.find("namespace Text") < spec.source.find("namespace Words"));
    }

    #[test]
    fn every_import_resolves_from_the_directory_of_the_spec_the_session_opens_on() {
        let dir = TempDir::new().expect("a temporary directory");
        write(&dir, "Text.lean", TEXT);
        write(
            &dir,
            "Lib/Inner.lean",
            "import Spec.Text\n\nnamespace Inner\n\nend Inner\n",
        );
        let top = write(
            &dir,
            "Top.lean",
            &USES.replace("import Spec.Text", "import Spec.Lib.Inner"),
        );
        assert!(LeanSpec::load(&top).is_ok(), "{:?}", LeanSpec::load(&top));
        let inner = write(
            &dir,
            "Lib/Inner.lean",
            "import Spec.Text\n\nnamespace Inner\n\ndef p : Prop := True\n\nend Inner\n",
        );
        assert!(
            matches!(LeanSpec::load(&inner), Err(SpecError::NoSuchImport { ref path, .. }) if path.ends_with("Lib/Text.lean")),
            "{:?}",
            LeanSpec::load(&inner)
        );
    }

    #[test]
    fn a_missing_import_a_cycle_and_an_import_that_runs_code_are_refused() {
        let dir = TempDir::new().expect("a temporary directory");
        let path = write(&dir, "Uses.lean", USES);
        assert!(
            matches!(LeanSpec::load(&path), Err(SpecError::NoSuchImport { ref import, .. }) if import == "Spec.Text"),
            "{:?}",
            LeanSpec::load(&path)
        );
        write(
            &dir,
            "Text.lean",
            &format!("import Spec.Uses\n{TEXT}").replace(
                "import Spec.Uses\nimport Mathlib",
                "import Mathlib\nimport Spec.Uses",
            ),
        );
        assert!(
            matches!(LeanSpec::load(&path), Err(SpecError::ImportCycle { .. })),
            "{:?}",
            LeanSpec::load(&path)
        );
        write(&dir, "Text.lean", &format!("{TEXT}\n#eval 1\n"));
        assert!(
            matches!(LeanSpec::load(&path), Err(SpecError::RunsCode { ref found, .. }) if found == "#eval"),
            "{:?}",
            LeanSpec::load(&path)
        );
    }

    #[test]
    fn a_constructor_that_goes_on_past_its_line_is_not_plain() {
        let listed =
            |cases: &str| constructors(&format!("inductive Action where\n{cases}\n"), "Action");
        assert_eq!(listed("  | inc\n  | add\n      (n : Nat)\n  | last"), None);
        assert_eq!(
            listed("  | inc\n  | last\n  deriving Repr"),
            Some(vec!["inc".to_string(), "last".to_string()])
        );
    }

    #[test]
    fn only_a_machine_whose_types_may_hold_a_function_gets_the_tables() {
        let folds = |text: &str| {
            let search = parse(text)
                .expect("it parses")
                .search(&["Counter.count_below_three.always"]);
            let imported = search.lean_code.contains("import FormalTrace");
            assert_eq!(imported, search.lean_code.contains("#formal_fold"));
            imported
        };
        let with = |declared: &str| COUNTER.replace("def init", &format!("{declared}\n\ndef init"));
        assert!(!folds(COUNTER));
        assert!(!folds(&with(
            "def holds : Prop := ∀ n : Nat, n = 0 → n < 1"
        )));
        assert!(!folds(&with(
            "def next (n : Nat) : Nat → Nat := fun m => m + n"
        )));
        assert!(!folds(&with(
            "inductive Move where\n  | put (n : Nat)\n  | drop"
        )));
        for held in [
            "structure Table where\n  at_ : Nat → Nat",
            "structure Table where\n  at_ : Nat -> Nat",
            "abbrev Table := Nat → Nat",
            "def Table := Nat → Nat",
            "def Table : Type := Nat → Nat",
            "def Table (α : Type) := Nat → α",
            "def Table (α : Type) : Type := Nat → α",
            "structure Table where\n  at_ (n : Nat) : Nat",
            "structure Table where at_ (n : Nat) : Nat",
            "structure Table where\n  at_ : ∀ _ : Nat, Nat",
        ] {
            assert!(folds(&with(held)), "{held}");
        }
    }

    #[test]
    fn a_trace_and_a_search_hash_the_types_of_the_spec() {
        let spec = parse(&COUNTER.replace(
            "def init",
            "structure Table where\n  at_ : Nat → Nat\n\ndef init",
        ))
        .expect("it parses");
        for file in [
            spec.trace_check(&[]),
            spec.search(&["Counter.count_below_three.always"]).lean_code,
        ] {
            assert!(
                file.contains("deriving instance Hashable for Counter.Table"),
                "{file}"
            );
        }
    }

    #[test]
    fn a_bare_search_leaves_out_only_what_formal_adds_to_it() {
        let spec = parse("namespace Demo\n\ndef p : Prop := ∀ n : Nat, n = n\n\nend Demo\n")
            .expect("it parses");
        let aided = spec.search(&["Demo.p"]).lean_code;
        let bare = spec.bare().search(&["Demo.p"]).lean_code;
        assert_eq!(aided.replace(&format!("{SEARCHABLE}\n"), ""), bare);
        assert_ne!(aided, bare);
    }
}
