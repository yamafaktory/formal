namespace ClientServerDb

structure State where
  started : Bool
  related : Nat → Nat → Bool
  request_sent : Nat → Nat → Bool
  response_sent : Nat → Nat → Bool
  response_received : Nat → Nat → Bool
  db_request_sent : Nat → Nat → Bool
  db_response_sent : Nat → Nat → Bool
  t : Nat → Nat → Bool
inductive Action where
  | relate (r p : Nat)
  | start
  | newRequest (n r : Nat)
  | serverProcessRequest (n r i : Nat)
  | dbProcessRequest (i r p : Nat)
  | serverProcessDbResponse (n i p : Nat)
  | receiveResponse (n p : Nat)
def init : State :=
  ⟨false, fun _ _ => false, fun _ _ => false, fun _ _ => false, fun _ _ => false,
    fun _ _ => false, fun _ _ => false, fun _ _ => false⟩
open Classical in
noncomputable def step (s : State) : Action → State
  | .relate r p => if s.started = false then
      { s with related := fun a b => if a = r ∧ b = p then true else s.related a b } else s
  | .start => { s with started := true }
  | .newRequest n r => if s.started = true then
      { s with request_sent :=
          fun a b => if a = n ∧ b = r then true else s.request_sent a b } else s
  | .serverProcessRequest n r i => if s.request_sent n r = true ∧ (∀ m, s.t i m = false) then
      { s with t := fun a b => if a = i ∧ b = n then true else s.t a b,
               db_request_sent :=
                 fun a b => if a = i ∧ b = r then true else s.db_request_sent a b } else s
  | .dbProcessRequest i r p => if s.db_request_sent i r = true ∧ s.related r p = true then
      { s with db_response_sent :=
          fun a b => if a = i ∧ b = p then true else s.db_response_sent a b } else s
  | .serverProcessDbResponse n i p => if s.db_response_sent i p = true ∧ s.t i n = true then
      { s with response_sent :=
          fun a b => if a = n ∧ b = p then true else s.response_sent a b } else s
  | .receiveResponse n p => if s.response_sent n p = true then
      { s with response_received :=
          fun a b => if a = n ∧ b = p then true else s.response_received a b } else s
def safety (s : State) : Prop :=
  ∀ n p, s.response_received n p = true → ∃ r, s.request_sent n r = true ∧ s.related r p = true

end ClientServerDb
