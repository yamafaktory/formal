import Formal.Recursion

namespace RuleSums

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.eachOrStop {α β : Type} (xs : List α) (f : α → Option β) : Option (List β) := xs.mapM f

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

def Rule_total (input : Rule) : Option Int := do
  let self : Rule := input
  let v'4 : Int := (usize.wrap self.id)
  let v'2 ← (Lang.eachOrStop self.sub (fun (v'1 : Rule) => Rule_total (v'1)))
  let v'3 ← (Lang.foldOrStop v'2 0 (fun a b => (usize (a + b))))
  let v'5 ← (usize (v'4 + v'3))
  return v'5
partial_fixpoint

def Rule_chain (input : Rule) : Option Int := do
  let self : Rule := input
  let mut n : Int := 0
  let mut «at» : (Option Rule) := (some self)
  for _ in Lang.Forever.forever do
    let v'7 : (Option Rule) := «at»
    if (Option.isSome v'7) then
      let rule : Rule := (Option.getD v'7 default)
      let v'8 ← (usize (n + 1))
      n := v'8
      «at» := rule.next
      pure ()
    else
      break
    pure ()
  return n

/-- code: code.rs rule_sums -/
def rule_sums (input : Rule) : Option (Int × Int) := do
  let rule : Rule := input
  let v'6 ← Rule_total (rule)
  let v'9 ← Rule_chain (rule)
  return (v'6, v'9)

def rule_sums.valid (input : Rule) : Bool := (Rule.fits input)

def rule_sums.inputs : List Rule := [(Rule.mk (0) ([]) (none)), (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none)))), (Rule.mk (2) ([(Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))]) (some (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none)))))), (Rule.mk (3) ([(Rule.mk (2) ([(Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))]) (some (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))))]) (some (Rule.mk (2) ([(Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))]) (some (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none)))))))), (Rule.mk (4) ([(Rule.mk (2) ([(Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))]) (some (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))))]) (some (Rule.mk (2) ([(Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))]) (some (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))))))]

def rule_sums_never_stops : Prop := ∀ input : Rule, rule_sums.valid input = true → (rule_sums input).isSome = true

end RuleSums
