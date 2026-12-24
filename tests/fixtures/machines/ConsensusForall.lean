namespace ConsensusForall

def size : Nat := 3
structure State where
  vote_request_msg : Nat → Nat → Bool
  voted : Nat → Bool
  vote_msg : Nat → Nat → Bool
  votes : Nat → Nat → Bool
  leader : Nat → Bool
  voting_quorum : List Nat
  decided : Nat → Nat → Bool
inductive Action where
  | sendRequestVote (i j : Nat)
  | sendVote (src dst : Nat)
  | recvVote (i sender : Nat)
  | chooseVotingQuorum (i : Nat) (q : List Nat)
  | becomeLeader (i : Nat)
  | decide (i v : Nat)
def init : State :=
  ⟨fun _ _ => false, fun _ => false, fun _ _ => false, fun _ _ => false, fun _ => false, [0, 1],
    fun _ _ => false⟩
def quorum (q : List Nat) : Prop := q.Nodup ∧ (∀ v ∈ q, v < size) ∧ 2 * q.length > size
open Classical in
noncomputable def step (s : State) : Action → State
  | .sendRequestVote i j =>
      { s with vote_request_msg :=
          fun a b => if a = i ∧ b = j then true else s.vote_request_msg a b }
  | .sendVote src dst => if s.voted src = false ∧ s.vote_request_msg dst src = true then
      { s with vote_msg := fun a b => if a = src ∧ b = dst then true else s.vote_msg a b,
               voted := fun a => if a = src then true else s.voted a } else s
  | .recvVote i sender => if s.vote_msg sender i = true then
      { s with votes := fun a b => if a = i ∧ b = sender then true else s.votes a b } else s
  | .chooseVotingQuorum i q => if quorum q ∧ (∀ v ∈ q, s.votes i v = true) then
      { s with voting_quorum := q } else s
  | .becomeLeader i => if ∀ v ∈ s.voting_quorum, s.votes i v = true then
      { s with leader := fun a => if a = i then true else s.leader a } else s
  | .decide i v => if s.leader i = true ∧ (∀ w, s.decided i w = false) then
      { s with decided := fun a b => if a = i ∧ b = v then true else s.decided a b } else s
def safety (s : State) : Prop :=
  ∀ n1 n2 v1 v2, s.decided n1 v1 = true → s.decided n2 v2 = true → v1 = v2

end ConsensusForall
