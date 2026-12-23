namespace Ewd840Refines

abbrev Node := Nat

def index (i : Node) : Nat := i

def node (k : Nat) : Node := k

structure State where
  n : Nat
  active : Node → Bool
  black : Node → Bool
  tpos : Node
  tblack : Bool

inductive Action where
  | start (n : Nat) (active black : Node → Bool) (tpos : Node)
  | initiateProbe
  | passToken (i : Node)
  | sendMsg (i j : Node)
  | deactivate (i : Node)

def init : State := ⟨0, fun _ => false, fun _ => false, 0, true⟩

open Classical in
noncomputable def step (s : State) : Action → State
  | .start n active black tpos =>
    if s.n = 0 ∧ 0 < n ∧ index tpos < n then ⟨n, active, black, tpos, true⟩ else s
  | .initiateProbe =>
    if 0 < s.n ∧ index s.tpos = 0 ∧ (s.tblack = true ∨ s.black s.tpos = true) then
      { s with
        tpos := node (s.n - 1)
        tblack := false
        black := fun x => if index x = 0 then false else s.black x }
    else s
  | .passToken i =>
    if 0 < index i ∧ index i < s.n ∧ s.tpos = i ∧
        (s.active i = false ∨ s.black i = true ∨ s.tblack = true) then
      { s with
        tpos := node (index i - 1)
        tblack := s.black i || s.tblack
        black := fun x => if x = i then false else s.black x }
    else s
  | .sendMsg i j =>
    if index i < s.n ∧ index j < s.n ∧ s.active i = true ∧ j ≠ i then
      { s with
        active := fun x => if x = j then true else s.active x
        black := fun x => if x = i ∧ index i < index j then true else s.black x }
    else s
  | .deactivate i =>
    if index i < s.n ∧ s.active i = true then
      { s with active := fun x => if x = i then false else s.active x }
    else s

structure Detection where
  active : Node → Bool
  detected : Prop

def terminated (n : Nat) (active : Node → Bool) : Prop := ∀ i, index i < n → active i = false

def Detection.starts (n : Nat) (d : Detection) : Prop := d.detected → terminated n d.active

def Detection.same (old new : Detection) : Prop :=
  new.active = old.active ∧ (new.detected ↔ old.detected)

def Detection.next (n : Nat) (old new : Detection) : Prop :=
  (∃ i, index i < n ∧ old.active i = true ∧
    new.active = (fun x => if x = i then false else old.active x) ∧
    ((new.detected ↔ old.detected) ∨ (new.detected ↔ terminated n new.active))) ∨
  (∃ i j, index i < n ∧ index j < n ∧ old.active i = true ∧
    new.active = (fun x => if x = j then true else old.active x) ∧
    (new.detected ↔ old.detected)) ∨
  (terminated n old.active ∧ new.detected ∧ new.active = old.active)

def view (s : State) : Detection :=
  ⟨s.active, index s.tpos = 0 ∧ s.tblack = false ∧ s.black s.tpos = false ∧
    s.active s.tpos = false⟩

def refines (s : State) : Prop :=
  ∀ a, 0 < (step s a).n →
    (s.n = 0 → (view (step s a)).starts (step s a).n) ∧
    (0 < s.n → (view s).same (view (step s a)) ∨ (view s).next s.n (view (step s a)))

end Ewd840Refines
