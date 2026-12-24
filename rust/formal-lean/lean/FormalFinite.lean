import Lean
import Std.Data.HashSet

namespace FormalFinite
open Lean Elab Meta Term

class Bound where
  bound : Nat

export Bound (bound)

class Assume where
  assume : ∀ {p : Prop}, p

class Samples (α : Type) where
  all : List α

instance [Bound] : Samples Nat := ⟨List.range bound⟩
instance [Bound] : Samples Int := ⟨(List.range bound).map Int.ofNat ++ [-1]⟩
instance : Samples Bool := ⟨[false, true]⟩
instance : Samples Unit := ⟨[()]⟩
instance {n : Nat} : Samples (Fin n) := ⟨List.finRange n⟩
instance {α : Type} [Samples α] : Samples (Option α) := ⟨none :: Samples.all.map some⟩
instance {α β : Type} [Samples α] [Samples β] : Samples (α × β) :=
  ⟨Samples.all.flatMap fun a => Samples.all.map fun b => (a, b)⟩

def distinct {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: rest => (distinct rest).flatMap fun l => [l, a :: l]

def short {α : Type} (values : List α) : List (List α) :=
  if values.length ≤ 5 then distinct values
  else [] :: values.map ([·]) ++ (values.take 12).flatMap fun a => (values.take 12).map ([a, ·])

abbrev lists {α : Type} [Samples α] : Samples (List α) := ⟨short Samples.all⟩

scoped instance (priority := high) [Assume] {α : Type} [Samples α] {p : α → Prop}
    [DecidablePred p] :
    Decidable (∀ a, p a) :=
  if Samples.all.all (fun a => decide (p a)) then isTrue Assume.assume else isFalse Assume.assume
scoped instance (priority := high) [Assume] {α : Type} [Samples α] {p : α → Prop}
    [DecidablePred p] :
    Decidable (∃ a, p a) :=
  if Samples.all.any (fun a => decide (p a)) then isTrue Assume.assume else isFalse Assume.assume
scoped instance (priority := low) [Assume] {α β : Type} [Samples α] [DecidableEq β] :
    DecidableEq (α → β) := fun f g =>
  if Samples.all.all (fun a => decide (f a = g a)) then isTrue Assume.assume
  else isFalse Assume.assume
scoped instance (priority := high) {α β : Type} [Samples α] [BEq β] : BEq (α → β) :=
  ⟨fun f g => Samples.all.all fun a => f a == g a⟩
scoped instance (priority := high) {α β : Type} [Samples α] [Hashable β] : Hashable (α → β) :=
  ⟨fun f => hash (Samples.all.map f)⟩

class Witness (p : Prop) where
  run : Option (List String)

instance (priority := low) {p : Prop} [Decidable p] : Witness p :=
  ⟨if p then none else some []⟩
instance (priority := high) {α : Type} [Samples α] [Repr α] {p : α → Prop}
    [∀ a, Witness (p a)] : Witness (∀ a, p a) :=
  ⟨Samples.all.findSome? fun a => (Witness.run (p a)).map (s!"({reprStr a})" :: ·)⟩

/-- The part of a conjunction that fails, for a condition on the next step. -/
abbrev part {p q : Prop} [Witness p] [Witness q] : Witness (p ∧ q) :=
  ⟨((Witness.run p).map ("|>.1" :: ·)).orElse fun _ => (Witness.run q).map ("|>.2" :: ·)⟩

elab "formal_samples " t:ident : term => do
  let n ← realizeGlobalConstNoOverload t
  let .inductInfo info ← getConstInfo n | throwError "not an inductive type"
  let mut out ← `([])
  for c in info.ctors.reverse do
    let ci ← getConstInfoCtor c
    let xs ← (List.range ci.numFields).toArray.mapM fun i => pure (mkIdent (.mkSimple s!"x{i}"))
    let mut e ← `([$(mkIdent c) $xs*])
    for x in xs.reverse do
      e ← `((Samples.all).flatMap fun $x => $e)
    out ← `($e ++ $out)
  elabTerm out (some (← mkAppM ``List #[mkConst n]))

unsafe def samePointer {σ : Type} (s t : σ) : Bool := ptrAddrUnsafe s == ptrAddrUnsafe t

/-- Whether two states are the same object. An action that cannot run gives its state back, and then
no function of the state needs a comparison. -/
@[implemented_by samePointer] def sameObject {σ : Type} (_ _ : σ) : Bool := false

def unmoved {σ : Type} [BEq σ] (s t : σ) : Bool := sameObject s t || t == s

def walk {σ α : Type} [BEq σ] [Hashable σ] (init : σ) (step : σ → α → σ) (actions : List α)
    (broken : σ → Option (List String)) (depth budget : Nat) :
    Option (List α × List String) := Id.run do
  if let some w := broken init then return some ([], w)
  let mut seen : Std.HashSet σ := (∅ : Std.HashSet σ).insert init
  let mut frontier : Array (σ × List α) := #[(init, [])]
  for _ in [0:depth] do
    let mut next : Array (σ × List α) := #[]
    for (s, trace) in frontier do
      for a in actions do
        let t := step s a
        if !unmoved s t && !seen.contains t then
          seen := seen.insert t
          if let some w := broken t then return some (trace ++ [a], w)
          if seen.size > budget then return none
          next := next.push (t, trace ++ [a])
    frontier := next
  return none

def report {α : Type} [Repr α] (mark id : String) : Option (List α × List String) → String
  | some (trace, w) => s!"{mark} {id} broken {" ".intercalate w}\x1f{reprStr trace}"
  | none => s!"{mark} {id} kept"
end FormalFinite
