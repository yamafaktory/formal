import FormalFinite

namespace FormalLearn
open Lean Elab Meta Term FormalFinite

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

end FormalLearn
