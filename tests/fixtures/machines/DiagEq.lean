namespace DiagEq
structure State where
  used : Nat → Nat
  cap : Nat → Nat
  marked : Nat → Bool
  ready : Nat → Bool
inductive Action where
  | set (n c : Nat)
  | grow (n c : Nat)
  | mark (n : Nat)
  | prepare (n : Nat)
def init : State := ⟨fun _ => 0, fun _ => 0, fun _ => false, fun _ => false⟩
def fits (s : State) (a b : Nat) : Prop := s.used a = s.cap b
instance (s : State) (a b : Nat) : Decidable (fits s a b) := by unfold fits; infer_instance
def step (s : State) : Action → State
  | .set n c => if s.marked n = false then { s with used := fun x => if x = n then c else s.used x } else s
  | .grow n c => if s.marked n = false then { s with cap := fun x => if x = n then c else s.cap x } else s
  | .mark n => if fits s n n then { s with marked := fun x => if x = n then true else s.marked x } else s
  | .prepare n => if s.marked n = true then { s with ready := fun x => if x = n then true else s.ready x } else s
def safe (s : State) : Prop := ∀ n, s.ready n = true → fits s n n
end DiagEq
