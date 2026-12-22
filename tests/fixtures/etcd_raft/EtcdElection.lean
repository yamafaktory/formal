namespace EtcdElection

inductive Role where
  | follower
  | candidate
  | leader
deriving DecidableEq

structure State where
  voters : List Nat
  term : Nat → Nat
  vote : Nat → Nat
  role : Nat → Role
  granted : Nat → Nat → Nat → Bool

inductive Action where
  | start (voters : List Nat)
  | campaign (n : Nat)
  | follow (n t : Nat)
  | grant (v c t : Nat)
  | lead (n : Nat) (q : List Nat)

def init : State :=
  { voters := [], term := fun _ => 0, vote := fun _ => 0, role := fun _ => .follower,
    granted := fun _ _ _ => false }

def quorum (voters q : List Nat) : Bool :=
  decide q.Nodup && q.all (fun v => voters.contains v) && decide (voters.length < 2 * q.length)

def step (s : State) (a : Action) : State :=
  match a with
  | .start voters =>
    if s.voters = [] ∧ voters.Nodup then { s with voters := voters } else s
  | .campaign n =>
    if n ≠ 0 ∧ s.role n ≠ .leader then
      { s with
        term := fun m => if m = n then s.term n + 1 else s.term m
        vote := fun m => if m = n then n else s.vote m
        role := fun m => if m = n then .candidate else s.role m }
    else s
  | .follow n t =>
    if s.term n ≤ t then
      { s with
        term := fun m => if m = n then t else s.term m
        vote := fun m => if m = n ∧ s.term n < t then 0 else s.vote m
        role := fun m => if m = n then .follower else s.role m }
    else s
  | .grant v c t =>
    if c ≠ 0 ∧ s.term v = t ∧ (s.vote v = c ∨ s.vote v = 0) then
      { s with
        vote := fun m => if m = v then c else s.vote m
        granted := fun x y z => (x = v ∧ y = c ∧ z = t) || s.granted x y z }
    else s
  | .lead n q =>
    if s.role n = .candidate ∧ quorum s.voters q ∧ q.all (fun v => s.granted v n (s.term n)) then
      { s with role := fun m => if m = n then .leader else s.role m }
    else s

def voter (s : State) : Prop :=
  ∀ v c t, s.granted v c t = true → c ≠ 0 ∧ t ≤ s.term v ∧ (t = s.term v → s.vote v = c)

def unique (s : State) : Prop :=
  ∀ v c d t, s.granted v c t = true → s.granted v d t = true → c = d

def backed (s : State) : Prop :=
  ∀ n, s.role n = .leader →
    ∃ q, quorum s.voters q = true ∧ ∀ v ∈ q, s.granted v n (s.term n) = true

def one_leader (s : State) : Prop :=
  ∀ a b, s.role a = .leader → s.role b = .leader → s.term a = s.term b → a = b

end EtcdElection
