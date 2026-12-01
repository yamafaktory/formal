namespace Ring
structure State where
  member : Nat → Bool
  pos : Nat → Nat
  started : Bool
  leader : Nat → Bool
  pending : Nat → Nat → Bool
inductive Action where
  | join (n p : Nat)
  | start
  | send (n next : Nat)
  | recv (sender n next : Nat)
def init : State := ⟨fun _ => false, fun _ => 0, false, fun _ => false, fun _ _ => false⟩
def btw (s : State) (a b c : Nat) : Prop :=
  (s.pos a < s.pos b ∧ s.pos b < s.pos c) ∨ (s.pos b < s.pos c ∧ s.pos c < s.pos a) ∨ (s.pos c < s.pos a ∧ s.pos a < s.pos b)
def isNext (s : State) (n next : Nat) : Prop :=
  s.member n = true ∧ s.member next = true ∧ n ≠ next ∧ ∀ z, s.member z = true → z ≠ n → z ≠ next → btw s n next z
open Classical in
noncomputable def step (s : State) : Action → State
  | .join n p => if s.started = false ∧ s.member n = false ∧ (∀ m, s.member m = true → s.pos m ≠ p) then
      { s with member := fun x => if x = n then true else s.member x, pos := fun x => if x = n then p else s.pos x } else s
  | .start => { s with started := true }
  | .send n next => if s.started = true ∧ isNext s n next then
      { s with pending := fun x y => if x = n ∧ y = next then true else s.pending x y } else s
  | .recv sender n next => if s.started = true ∧ isNext s n next ∧ s.pending sender n = true then
      if sender = n then
        { s with leader := fun x => if x = n then true else s.leader x, pending := fun x y => if x = sender ∧ y = n then false else s.pending x y }
      else if n ≤ sender then
        { s with pending := fun x y => if x = sender ∧ y = next then true else if x = sender ∧ y = n then false else s.pending x y }
      else { s with pending := fun x y => if x = sender ∧ y = n then false else s.pending x y }
    else s
def single_leader (s : State) : Prop := ∀ a b, s.leader a = true → s.leader b = true → a = b
def pending_members (s : State) : Prop := ∀ a b, s.pending a b = true → s.member a = true ∧ s.member b = true
def distinct (s : State) : Prop := ∀ a b, s.member a = true → s.member b = true → s.pos a = s.pos b → a = b
def drop_smaller (s : State) : Prop := ∀ a b z, s.pending a b = true → s.member z = true → btw s a z b → z ≤ a
def self_msg_greatest (s : State) : Prop := ∀ a z, s.pending a a = true → s.member z = true → z ≤ a
def leader_greatest (s : State) : Prop := ∀ a z, s.leader a = true → s.member z = true → z ≤ a
def leader_member (s : State) : Prop := ∀ a, s.leader a = true → s.member a = true
def quiet (s : State) : Prop := s.started = false → ∀ a b, s.pending a b = false
def quiet_leader (s : State) : Prop := s.started = false → ∀ a, s.leader a = false
end Ring
