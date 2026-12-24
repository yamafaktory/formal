namespace ClientServer

structure State where
  started : Bool
  related : Nat → Nat → Bool
  request_sent : Nat → Nat → Bool
  response_sent : Nat → Nat → Bool
  response_received : Nat → Nat → Bool
inductive Action where
  | relate (r p : Nat)
  | start
  | newRequest (n r : Nat)
  | respond (n r p : Nat)
  | receiveResponse (n p : Nat)
def init : State := ⟨false, fun _ _ => false, fun _ _ => false, fun _ _ => false, fun _ _ => false⟩
def step (s : State) : Action → State
  | .relate r p => if s.started = false then
      { s with related := fun a b => if a = r ∧ b = p then true else s.related a b } else s
  | .start => { s with started := true }
  | .newRequest n r => if s.started = true then
      { s with request_sent :=
          fun a b => if a = n ∧ b = r then true else s.request_sent a b } else s
  | .respond n r p => if s.request_sent n r = true ∧ s.related r p = true then
      { s with response_sent :=
          fun a b => if a = n ∧ b = p then true else s.response_sent a b } else s
  | .receiveResponse n p => if s.response_sent n p = true then
      { s with response_received :=
          fun a b => if a = n ∧ b = p then true else s.response_received a b } else s
def safety (s : State) : Prop :=
  ∀ n p, s.response_received n p = true → ∃ r, s.request_sent n r = true ∧ s.related r p = true

end ClientServer
