namespace EtcdRaft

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
  len : Nat → Nat
  log : Nat → Nat → Nat
  commit : Nat → Nat
  granted : Nat → Nat → Nat → Bool
  askedLen : Nat → Nat → Nat
  askedLast : Nat → Nat → Nat
  led : Nat → Nat
  size : Nat → Nat
  entry : Nat → Nat → Nat
  acked : Nat → Nat → Nat → Bool
  chosen : Nat → Nat → Bool

inductive Action where
  | start (voters : List Nat) (size : Nat)
  | campaign (n : Nat)
  | follow (n t : Nat)
  | grant (v c t : Nat)
  | lead (n : Nat) (q : List Nat)
  | propose (n : Nat)
  | accept (n t prev upto : Nat)
  | decide (n upto : Nat) (q : List Nat)
  | learn (n upto t k : Nat)

def init : State :=
  { voters := [], term := fun _ => 0, vote := fun _ => 0, role := fun _ => .follower
    len := fun _ => 0, log := fun _ _ => 0, commit := fun _ => 0
    granted := fun _ _ _ => false, askedLen := fun _ _ => 0, askedLast := fun _ _ => 0
    led := fun _ => 0, size := fun _ => 0, entry := fun _ _ => 0
    acked := fun _ _ _ => false, chosen := fun _ _ => false }

def quorum (voters q : List Nat) : Bool :=
  decide q.Nodup && q.all (fun v => voters.contains v) && decide (voters.length < 2 * q.length)

def last (s : State) (n : Nat) : Nat := s.log n (s.len n)

def agrees (s : State) (n t prev upto : Nat) : Bool :=
  (List.range (upto - prev)).all fun d =>
    s.len n < prev + d + 1 || s.log n (prev + d + 1) == s.entry t (prev + d + 1)

def step (s : State) (a : Action) : State :=
  match a with
  | .start voters size =>
    if s.voters = [] ∧ voters ≠ [] ∧ voters.Nodup then
      { s with
        voters := voters
        len := fun _ => size
        size := fun t => if t = 0 then size else s.size t
        commit := fun _ => size }
    else s
  | .campaign n =>
    if s.voters ≠ [] ∧ n ≠ 0 ∧ s.role n ≠ .leader then
      { s with
        term := fun m => if m = n then s.term n + 1 else s.term m
        vote := fun m => if m = n then n else s.vote m
        role := fun m => if m = n then .candidate else s.role m
        askedLen := fun m t => if m = n ∧ t = s.term n + 1 then s.len n else s.askedLen m t
        askedLast := fun m t =>
          if m = n ∧ t = s.term n + 1 then last s n else s.askedLast m t }
    else s
  | .follow n t =>
    if s.term n ≤ t then
      { s with
        term := fun m => if m = n then t else s.term m
        vote := fun m => if m = n ∧ s.term n < t then 0 else s.vote m
        role := fun m => if m = n then .follower else s.role m }
    else s
  | .grant v c t =>
    if c ≠ 0 ∧ s.term v = t ∧ t ≤ s.term c ∧ (s.vote v = c ∨ s.vote v = 0) ∧
        (last s v < s.askedLast c t ∨ last s v = s.askedLast c t ∧ s.len v ≤ s.askedLen c t) then
      { s with
        vote := fun m => if m = v then c else s.vote m
        granted := fun x y z => (x = v ∧ y = c ∧ z = t) || s.granted x y z }
    else s
  | .lead n q =>
    if s.role n = .candidate ∧ quorum s.voters q ∧ q.all (fun v => s.granted v n (s.term n)) then
      { s with
        role := fun m => if m = n then .leader else s.role m
        led := fun t => if t = s.term n then n else s.led t
        size := fun t => if t = s.term n then s.len n else s.size t
        entry := fun t i => if t = s.term n then s.log n i else s.entry t i }
    else s
  | .propose n =>
    if s.role n = .leader then
      { s with
        len := fun m => if m = n then s.len n + 1 else s.len m
        log := fun m i => if m = n ∧ i = s.len n + 1 then s.term n else s.log m i
        size := fun t => if t = s.term n then s.len n + 1 else s.size t
        entry := fun t i => if t = s.term n ∧ i = s.len n + 1 then s.term n else s.entry t i }
    else s
  | .accept n t prev upto =>
    if s.role n ≠ .candidate ∧ s.led t ≠ 0 ∧ s.term n = t ∧ prev ≤ upto ∧ upto ≤ s.size t ∧ prev ≤ s.len n ∧
        s.log n prev = s.entry t prev then
      { s with
        len := fun m =>
          if m = n then (if agrees s n t prev upto then max (s.len n) upto else upto) else s.len m
        log := fun m i => if m = n ∧ prev < i ∧ i ≤ upto then s.entry t i else s.log m i
        acked := fun x y k => (x = n ∧ y = t ∧ k ≤ upto) || s.acked x y k }
    else s
  | .decide n upto q =>
    if s.role n = .leader ∧ s.commit n ≤ upto ∧ upto ≤ s.len n ∧ s.log n upto = s.term n ∧
        quorum s.voters q ∧ q.all (fun v => s.acked v (s.term n) upto) then
      { s with
        commit := fun m => if m = n then upto else s.commit m
        chosen := fun t k => (t = s.term n ∧ k = upto) || s.chosen t k }
    else s
  | .learn n upto t k =>
    if s.commit n ≤ upto ∧ upto ≤ k ∧ t ≤ s.term n ∧ s.chosen t k ∧ s.acked n (s.term n) upto then
      { s with commit := fun m => if m = n then upto else s.commit m }
    else s

def safe (s : State) : Prop :=
  (∀ a b, s.role a = .leader → s.role b = .leader → s.term a = s.term b → a = b) ∧
    ∀ a b i, i ≤ s.commit a → i ≤ s.commit b → s.log a i = s.log b i

end EtcdRaft
