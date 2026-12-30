import Formal.Recursion

namespace RuleLoops

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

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

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u32.wrap (n : Int) : Int := (n - 0) % 2 ^ 32 + 0

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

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

def listed (input : Rule × (List Int)) : Option (List Int) := do
  let rule : Rule := input.1
  let mut out : List Int := input.2
  out := (out ++ [rule.id])
  let mut left : (Option Rule) := rule.next
  for _ in Lang.Forever.forever do
    let v'1 : (Option Rule) := left
    if (Option.isSome v'1) then
      let next : Rule := (Option.getD v'1 default)
      if (next.id == 0) then
        break
      let v'2 ← listed (next, out)
      out := v'2
      left := none
      pure ()
    else
      break
    pure ()
  return out
partial_fixpoint

def heaviest (input : Rule) : Option Int := do
  let rule : Rule := input
  let v'4 : (Int × Int) := (0, 0)
  let mut «at» : Int := v'4.1
  let mut most : Int := v'4.2
  for _ in Lang.Forever.forever do
    if (decide («at» < (Int.ofNat (List.length rule.sub)))) then
      let v'5 ← (Lang.item rule.sub «at»)
      let v'6 ← heaviest (v'5)
      let held : Int := v'6
      if (decide (held > most)) then
        most := held
        pure ()
      let v'7 ← (usize («at» + 1))
      «at» := v'7
      pure ()
    else
      break
    pure ()
  let v'8 ← (u32 (most + (u32.wrap rule.id)))
  return v'8
partial_fixpoint

/-- code: code.rs rule_loops -/
def rule_loops (input : Rule) : Option (Int × (List Int)) := do
  let rule : Rule := input
  let mut out : (List Int) := []
  let v'3 ← listed (rule, out)
  out := v'3
  let v'9 ← heaviest (rule)
  return (v'9, out)

def rule_loops.valid (input : Rule) : Bool := (Rule.fits input)

def rule_loops.inputs : List Rule := [(Rule.mk (0) ([]) (none)), (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none)))), (Rule.mk (2) ([(Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))]) (some (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none)))))), (Rule.mk (3) ([(Rule.mk (2) ([(Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))]) (some (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))))]) (some (Rule.mk (2) ([(Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))]) (some (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none)))))))), (Rule.mk (4) ([(Rule.mk (2) ([(Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))]) (some (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))))]) (some (Rule.mk (2) ([(Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))]) (some (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))))))]

def rule_loops_never_stops : Prop := ∀ input : Rule, rule_loops.valid input = true → (rule_loops input).isSome = true

end RuleLoops
