namespace Ewd840Small

abbrev Node := Fin 3

def index (i : Node) : Nat := i.val

def node (k : Nat) : Node := ⟨k % 3, Nat.mod_lt _ (by decide)⟩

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

def step (s : State) : Action → State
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

def sets : List (Node → Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c =>
    fun x => if x = 0 then a else if x = 1 then b else c

def Action.samples : List Action :=
  (sets.flatMap fun a => sets.flatMap fun b => (List.finRange 3).map fun t => .start 3 a b t) ++
    .initiateProbe :: (List.finRange 3).flatMap fun i =>
      .passToken i :: .deactivate i :: (List.finRange 3).map fun j => .sendMsg i j

def depth : Nat := 60

def detection (s : State) : Prop :=
  0 < s.n → index s.tpos = 0 → s.tblack = false → s.black s.tpos = false →
    s.active s.tpos = false → ∀ i, index i < s.n → s.active i = false

end Ewd840Small
