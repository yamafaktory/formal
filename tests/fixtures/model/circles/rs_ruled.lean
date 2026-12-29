import Formal.Recursion

namespace Ruled

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

def Lang.mappedOrStop {α β : Type} (x : Option α) (f : α → Option β) : Option (Option β) :=
  match x with
  | some x => (f x).map some
  | none => some none

def Lang.eachOrStop {α β : Type} (xs : List α) (f : α → Option β) : Option (List β) := xs.mapM f

def Lang.firstHeldOrStop {α β : Type} : List α → (α → Option (Option β)) → Option (Option β)
  | [], _ => some none
  | x :: xs, f => do
    match ← f x with
    | some y => some (some y)
    | none => firstHeldOrStop xs f

def Lang.foldOrStop {α β : Type} (xs : List α) (y : β) (f : β → α → Option β) : Option β :=
  xs.foldlM f y

def Lang.loopFrom {β : Type} (f : β → Option (ForInStep β)) (b : β) : Option β := do
  match ← f b with
  | .done b => some b
  | .yield b => loopFrom f b
partial_fixpoint

inductive Lang.Forever where
  | forever
instance : ForIn Option Lang.Forever Unit where
  forIn _ b f := Lang.loopFrom (f ()) b

def Lang.nothingHeld {α : Type} (_ : Option α) : Option α := none

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.Forever_monotone {β γ : Type} [PartialOrder γ]
    (k : Lang.Forever) (b : β) (f : γ → Unit → β → Option (ForInStep β)) (hf : monotone f) :
    monotone fun c => forIn k b (f c) := by
  refine monotone_of fun x y r hxy held => ?_
  refine Lang.loopFrom.partial_correctness (f x ())
    (fun b r => Lang.loopFrom (f y ()) b = some r) (fun g ih b r held => ?_) b r held
  rw [Lang.loopFrom]
  cases step : f x () b with
  | none => simp [step] at held
  | some s =>
    have same := agrees (f := fun c => f c () b) (fun x y h => hf x y h () b) hxy step
    cases s with
    | done c => simpa [step, same] using held
    | yield c => simpa [same] using ih c r (by simpa [step] using held)

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.firstHeldOrStop_monotone {α β γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option (Option β)) (h : monotone f) :
    monotone fun c => Lang.firstHeldOrStop xs (f c) := by
  induction xs with
  | nil => exact monotone_const _
  | cons x xs ih =>
    unfold Lang.firstHeldOrStop
    formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.mappedOrStop_monotone {α β γ : Type} [PartialOrder γ]
    (x : Option α) (f : γ → α → Option β) (hf : monotone f) :
    monotone fun c => Lang.mappedOrStop x (f c) := by
  unfold Lang.mappedOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.eachOrStop_monotone {α β γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option β) (hf : monotone f) :
    monotone fun c => Lang.eachOrStop xs (f c) := by
  unfold Lang.eachOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.foldOrStop_monotone {α β γ : Type} [PartialOrder γ]
    (xs : List α) (y : β) (f : γ → β → α → Option β) (hf : monotone f) :
    monotone fun c => Lang.foldOrStop xs y (f c) := by
  unfold Lang.foldOrStop
  formal_monotone

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def usize.wrap (n : Int) : Int := (n - 0) % 2 ^ 64 + 0

structure Rule where
  id : Int
  sub : List Rule
  next : Option Rule
  deriving Repr, Inhabited

mutual
def Rule.same : (a b : Rule) → Decidable (a = b)
  | .mk a0 a1 a2, .mk b0 b1 b2 =>
    match decEq a0 b0, Rule.same'list a1 b1, Rule.same'option a2 b2 with
    | .isTrue h0, .isTrue h1, .isTrue h2 => .isTrue (by subst h0 h1 h2; rfl)
    | .isFalse h, _, _ => .isFalse (by intro e; cases e; exact h rfl)
    | _, .isFalse h, _ => .isFalse (by intro e; cases e; exact h rfl)
    | _, _, .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
def Rule.same'list : (a b : List Rule) → Decidable (a = b)
  | [], [] => .isTrue rfl
  | [], _ :: _ => .isFalse (by intro e; cases e)
  | _ :: _, [] => .isFalse (by intro e; cases e)
  | a :: as, b :: bs =>
    match Rule.same a b, Rule.same'list as bs with
    | .isTrue h, .isTrue hs => .isTrue (by subst h hs; rfl)
    | .isFalse h, _ => .isFalse (by intro e; cases e; exact h rfl)
    | _, .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
def Rule.same'option : (a b : Option Rule) → Decidable (a = b)
  | none, none => .isTrue rfl
  | none, some _ => .isFalse (by intro e; cases e)
  | some _, none => .isFalse (by intro e; cases e)
  | some a, some b =>
    match Rule.same a b with
    | .isTrue h => .isTrue (by subst h; rfl)
    | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
end

instance : DecidableEq Rule := Rule.same

mutual
def Rule.fits : Rule → Bool
  | .mk y0 y1 y2 => (u8 y0).isSome && Rule.fits'list y1 && Rule.fits'option y2
def Rule.fits'list : List Rule → Bool
  | [] => true
  | y :: ys => Rule.fits y && Rule.fits'list ys
def Rule.fits'option : Option Rule → Bool
  | none => true
  | some y => Rule.fits y
end

def Rule_find (input : Rule × Int) : Option (Option Rule) := do
  let self : Rule := input.1
  let id : Int := input.2
  if (self.id == id) then
    return (some self)
  let v'9 : (List Rule) := self.sub
  let v'8 := fun (v'6 : Rule) => do
    let v'7 ← Rule_find (v'6, id)
    return v'7
  let v'10 ← (Lang.firstHeldOrStop v'9 v'8)
  return v'10
partial_fixpoint

def Rule_total (input : Rule) : Option Int := do
  let self : Rule := input
  let v'16 : Int := (usize.wrap self.id)
  let v'14 ← (Lang.eachOrStop self.sub (fun (v'13 : Rule) => Rule_total (v'13)))
  let v'15 ← (Lang.foldOrStop v'14 0 (fun a b => (usize (a + b))))
  let v'17 ← (usize (v'16 + v'15))
  return v'17
partial_fixpoint

def Rule_chain (input : Rule) : Option Int := do
  let self : Rule := input
  let mut n : Int := 0
  let mut «at» : (Option Rule) := (some self)
  for _ in Lang.Forever.forever do
    let v'22 : (Option Rule) := «at»
    if (Option.isSome v'22) then
      let rule : Rule := (Option.getD v'22 default)
      let v'23 ← (usize (n + 1))
      n := v'23
      «at» := rule.next
      pure ()
    else
      break
    pure ()
  return n

/-- code: code.rs ruled -/
def ruled (input : (List Int) × Int) : Option (Int × (Option Int) × Int × Bool) := do
  let items : List Int := input.1
  let asked : Int := input.2
  let mut root : Rule := ({ id := 1, sub := [], next := none } : Rule)
  for v'1 in items do
    let item : Int := v'1
    let old : Rule := root
    root := { root with sub := (root.sub ++ [({ id := item, sub := [old], next := none } : Rule)]) }
    let v'5 : (List Rule) := []
    let v'2 : (Option Rule) := root.next
    let v'3 : (Option Rule) := v'2
    let v'4 : (Option Rule) := v'3
    root := { root with next := (Lang.nothingHeld v'3) }
    root := { root with next := (some ({ id := 2, sub := v'5, next := v'4 } : Rule)) }
    pure ()
  let v'11 ← Rule_find (root, asked)
  let v'19 := fun (v'12 : Rule) => do
    let v'18 ← Rule_total (v'12)
    return v'18
  let v'20 ← (Lang.mappedOrStop v'11 v'19)
  let found : (Option Int) := v'20
  let same : Bool := (((List.head? root.sub) == (List.getLast? root.sub)) && (List.contains root.sub root))
  let v'21 ← Rule_total (root)
  let v'25 : (Option Int) := found
  let v'24 ← Rule_chain (root)
  return (v'21, v'25, v'24, same)

def ruled.valid (input : (List Int) × Int) : Bool := input.1.length == 3 && input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def ruled.inputs : List ((List Int) × Int) := [([0, 0, 0], 0), ([1, 2, 3], 1), ([2, 4, 6], 2), ([3, 6, 9], 3), ([4, 8, 12], 4)]

def ruled_never_stops : Prop := ∀ input : (List Int) × Int, ruled.valid input = true → (ruled input).isSome = true

end Ruled
