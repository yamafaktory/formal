import Formal.Recursion

namespace RuleWalks

def Int.samples : List Int := [0, 1, -1, 2, 255, 200, 199, 201, 100, 99, 101, 50, 49, 51]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.mappedOrOrStop {α β : Type} (x : Option α) (y : β) (f : α → Option β) : Option (β) :=
  match x with
  | some x => f x
  | none => some y

def Lang.eachOrStop {α β : Type} (xs : List α) (f : α → Option β) : Option (List β) := xs.mapM f

def Lang.firstHeldOrStop {α β : Type} : List α → (α → Option (Option β)) → Option (Option β)
  | [], _ => some none
  | x :: xs, f => do
    match ← f x with
    | some y => some (some y)
    | none => firstHeldOrStop xs f

def Lang.firstOfOrStop {α : Type} (xs : List α) (f : α → Option Bool) : Option (Option α) :=
  firstHeldOrStop xs fun x => (f x).map fun held => if held then some x else none

def Lang.anyOfOrStop {α : Type} (xs : List α) (f : α → Option Bool) : Option Bool :=
  (firstOfOrStop xs f).map Option.isSome

def Lang.foldOrStop {α β : Type} (xs : List α) (y : β) (f : β → α → Option β) : Option β :=
  xs.foldlM f y

def Lang.highest (xs : List Int) : Option Int := xs.foldl (fun held x => match held with
  | some y => some (max y x)
  | none => some x) none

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
theorem Lang.mappedOrOrStop_monotone {α β γ : Type} [PartialOrder γ]
    (x : Option α) (y : β) (f : γ → α → Option β) (hf : monotone f) :
    monotone fun c => Lang.mappedOrOrStop x y (f c) := by
  unfold Lang.mappedOrOrStop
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
theorem Lang.firstOfOrStop_monotone {α γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.firstOfOrStop xs (f c) := by
  unfold Lang.firstOfOrStop
  formal_monotone

open Formal.Recursion in
@[partial_fixpoint_monotone]
theorem Lang.anyOfOrStop_monotone {α γ : Type} [PartialOrder γ]
    (xs : List α) (f : γ → α → Option Bool) (hf : monotone f) :
    monotone fun c => Lang.anyOfOrStop xs (f c) := by
  unfold Lang.anyOfOrStop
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

def depth (input : Rule) : Option Int := do
  let rule : Rule := input
  let v'4 : (List Rule) := rule.sub
  let v'3 := fun (v'1 : Rule) => do
    let v'2 ← depth (v'1)
    return v'2
  let v'5 ← (Lang.eachOrStop v'4 v'3)
  let v'6 ← (usize ((Option.getD (Lang.highest v'5) 0) + 1))
  return v'6
partial_fixpoint

def last_id (input : Rule) : Option Int := do
  let rule : Rule := input
  let v'9 ← (Lang.mappedOrOrStop rule.next rule.id (fun (v'8 : Rule) => last_id (v'8)))
  return v'9
partial_fixpoint

def has_large (input : Rule) : Option Bool := do
  let rule : Rule := input
  let v'19 ← if (!(decide (rule.id > 200))) then
    let v'17 : (List Rule) := rule.sub
    let v'16 := fun (v'11 : Rule) => do
      let v'12 ← (Lang.nonzero v'11.id)
      let v'13 ← (u8 (Int.tdiv 100 v'12))
      let v'15 ← if (!(decide (v'13 > 50))) then
        let v'14 ← has_large (v'11)
        pure v'14
      else
        pure true
      return v'15
    let v'18 ← (Lang.anyOfOrStop v'17 v'16)
    pure v'18
  else
    pure true
  return v'19
partial_fixpoint

def folded (input : Rule) : Option Int := do
  let rule : Rule := input
  let v'27 : Int := rule.id
  let v'26 : (List Rule) := rule.sub
  let v'25 := fun (v'21 : Int) (v'22 : Rule) => do
    let v'23 ← folded (v'22)
    let v'24 ← (u8 (v'21 + v'23))
    return v'24
  let v'28 ← (Lang.foldOrStop v'26 v'27 v'25)
  return v'28
partial_fixpoint

/-- code: code.rs rule_walks -/
def rule_walks (input : Rule) : Option (Int × Int × Bool × Int) := do
  let rule : Rule := input
  let v'7 ← depth (rule)
  let v'10 ← last_id (rule)
  let v'20 ← has_large (rule)
  let v'29 ← folded (rule)
  return (v'7, v'10, v'20, v'29)

def rule_walks.valid (input : Rule) : Bool := (Rule.fits input)

def rule_walks.inputs : List Rule := [(Rule.mk (0) ([]) (none)), (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none)))), (Rule.mk (2) ([(Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))]) (some (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none)))))), (Rule.mk (3) ([(Rule.mk (2) ([(Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))]) (some (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))))]) (some (Rule.mk (2) ([(Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))]) (some (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none)))))))), (Rule.mk (4) ([(Rule.mk (2) ([(Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))]) (some (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))))]) (some (Rule.mk (2) ([(Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))]) (some (Rule.mk (1) ([(Rule.mk (0) ([]) (none))]) (some (Rule.mk (0) ([]) (none))))))))]

def rule_walks_never_stops : Prop := ∀ input : Rule, rule_walks.valid input = true → (rule_walks input).isSome = true

end RuleWalks
