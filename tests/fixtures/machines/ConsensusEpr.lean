namespace ConsensusEpr
def size : Nat := 3
structure State where
  vote_request_msg : Nat → Nat → Bool
  voted : Nat → Bool
  vote_msg : Nat → Nat → Bool
  votes : Nat → Nat → Bool
  leader : Nat → Bool
  decided : Nat → Option Nat
inductive Action where
  | sendRequestVote (src dst : Nat)
  | sendVote (src dst : Nat) (keep : Bool)
  | recvVote (n sender : Nat)
  | becomeLeader (n : Nat) (q : List Nat)
  | decide (n v : Nat)
def init : State :=
  ⟨fun _ _ => false, fun _ => false, fun _ _ => false, fun _ _ => false, fun _ => false, fun _ => none⟩
def quorum (q : List Nat) : Prop := q.Nodup ∧ (∀ v ∈ q, v < size) ∧ 2 * q.length > size
open Classical in
noncomputable def step (s : State) : Action → State
  | .sendRequestVote src dst =>
      { s with vote_request_msg := fun a b => if a = src ∧ b = dst then true else s.vote_request_msg a b }
  | .sendVote src dst keep => if s.voted src = false ∧ s.vote_request_msg dst src = true then
      { s with vote_msg := fun a b => if a = src ∧ b = dst then true else s.vote_msg a b,
               voted := fun a => if a = src then true else s.voted a,
               vote_request_msg := fun a b => if a = src ∧ b = dst then keep else s.vote_request_msg a b } else s
  | .recvVote n sender => if s.vote_msg sender n = true then
      { s with votes := fun a b => if a = n ∧ b = sender then true else s.votes a b } else s
  | .becomeLeader n q => if quorum q ∧ (∀ m ∈ q, s.votes n m = true) then
      { s with leader := fun a => if a = n then true else s.leader a } else s
  | .decide n v => if s.leader n = true ∧ s.decided n = none then
      { s with decided := fun a => if a = n then some v else s.decided a } else s
def safety (s : State) : Prop :=
  ∀ n1 n2 v1 v2, s.decided n1 = some v1 → s.decided n2 = some v2 → v1 = v2

end ConsensusEpr
