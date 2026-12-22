namespace Election

inductive Role where
  | follower
  | candidate
  | leader
deriving DecidableEq

structure State where
  term : Nat → Nat
  role : Nat → Role
  votedFor : Nat → Option Nat
  voted : Nat → Nat → Nat → Bool

inductive Action where
  | timeout (c : Nat)
  | grant (v c t : Nat)
  | lead (c : Nat) (q : List Nat)

def isQuorum (q : List Nat) : Bool :=
  decide q.Nodup && q.all (fun n => n < 3) && decide (3 < 2 * q.length)

def init : State := { term := fun _ => 0, role := fun _ => .follower, votedFor := fun _ => none, voted := fun _ _ _ => false }

def step (s : State) (a : Action) : State :=
  match a with
  | .timeout c =>
    if c < 3 && s.role c != .leader then
      { s with
        term := fun n => if n == c then s.term c + 1 else s.term n
        role := fun n => if n == c then .candidate else s.role n
        votedFor := fun n => if n == c then some c else s.votedFor n
        voted := fun a b u => (a == c && b == c && u == s.term c + 1) || s.voted a b u }
    else s
  | .grant v c t =>
    if v < 3 && c < 3 && (s.term v < t || (t == s.term v && s.votedFor v == none)) then
      { s with
        term := fun n => if n == v then t else s.term n
        role := fun n => if n == v then .follower else s.role n
        votedFor := fun n => if n == v then some c else s.votedFor n
        voted := fun a b u => (a == v && b == c && u == t) || s.voted a b u }
    else s
  | .lead c q =>
    if s.role c == .candidate && isQuorum q && q.all (fun v => s.voted v c (s.term c)) then
      { s with role := fun n => if n == c then .leader else s.role n }
    else s

def safe (s : State) : Prop :=
  ∀ a b, s.role a = .leader → s.role b = .leader → s.term a = s.term b → a = b

end Election
