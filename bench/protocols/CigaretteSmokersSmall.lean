namespace CigaretteSmokersSmall

abbrev Ingredient := Fin 3

structure State where
  started : Bool
  ingredient : Ingredient → Bool
  offered : Ingredient → Bool
  dealer : Ingredient → Bool
  smoking : Ingredient → Bool

inductive Action where
  | start (ingredient offered : Ingredient → Bool) (missing : Ingredient)
  | startSmoking
  | stopSmoking (r missing : Ingredient)

def init : State := ⟨false, fun _ => false, fun _ => false, fun _ => false, fun _ => false⟩

def step (s : State) : Action → State
  | .start ingredient offered missing =>
    if s.started = false ∧ offered missing = true ∧
        (∀ r, offered r = true → ingredient r = true) then
      ⟨true, ingredient, offered, fun x => ingredient x && decide (x ≠ missing), fun _ => false⟩
    else s
  | .startSmoking =>
    if s.started = true ∧ (∃ r, s.dealer r = true) then
      { s with
        smoking := fun r => s.ingredient r &&
          decide (∀ x, s.ingredient x = true → x = r ∨ s.dealer x = true)
        dealer := fun _ => false }
    else s
  | .stopSmoking r missing =>
    if s.started = true ∧ (∀ x, s.dealer x = false) ∧ s.smoking r = true ∧
        (∀ y, s.smoking y = true → y = r) ∧ s.offered missing = true then
      { s with
        smoking := fun x => if x = r then false else s.smoking x
        dealer := fun x => s.ingredient x && decide (x ≠ missing) }
    else s

def Action.samples : List Action :=
  .startSmoking :: (List.finRange 3).flatMap fun m =>
    .start (fun _ => true) (fun _ => true) m :: (List.finRange 3).map fun r => .stopSmoking r m

def depth : Nat := 60

def dealer_offers (s : State) : Prop :=
  (∀ x, s.dealer x = false) ∨
    ∃ m, s.offered m = true ∧ ∀ x, s.dealer x = true ↔ s.ingredient x = true ∧ x ≠ m

def one_smokes (s : State) : Prop := ∀ a b, s.smoking a = true → s.smoking b = true → a = b

end CigaretteSmokersSmall
