namespace SailfishSmall

abbrev Node := Fin 4

def index (p : Node) : Nat := p.val

def node (i : Nat) : Node := ⟨i % 4, Nat.mod_lt _ (by decide)⟩

abbrev Vertex := Option (Node × Nat)

abbrev genesis : Vertex := none

structure State where
  n : Nat
  rounds : Nat
  gst : Nat
  byzantine : Node → Bool
  quorum : (Node → Bool) → Bool
  leader : Nat → Node
  vs : Vertex → Bool
  es : Vertex → Vertex → Bool
  round : Node → Nat
  log : Node → List Vertex

structure Setup where
  n : Nat
  rounds : Nat
  gst : Nat
  byzantine : Node → Bool
  quorum : (Node → Bool) → Bool
  blocking : (Node → Bool) → Bool
  leader : Nat → Node

def Setup.fits (c : Setup) : Prop :=
  0 < c.n ∧ 0 < c.rounds ∧
    (∀ p, c.byzantine p = true → index p < c.n) ∧
    (∀ r, index (c.leader r) < c.n) ∧
    c.quorum (fun p => decide (index p < c.n) && !c.byzantine p) = true ∧
    (∀ a b : Node → Bool, (∀ p, b p = true → index p < c.n) → (∀ p, a p = true → b p = true) →
      c.quorum a = true → c.quorum b = true) ∧
    (∀ q, c.quorum q = true → c.blocking (fun p => q p && !c.byzantine p) = true) ∧
    (∀ b q, c.blocking b = true → c.quorum q = true → ∃ p, b p = true ∧ q p = true)

inductive Action where
  | start (c : Setup)
  | correct (p : Node) (r : Nat) (delivered : Node → Bool)
  | byzantine (p : Node) (r : Nat) (delivered : Node → Bool)

def init : State :=
  ⟨4, 3, 2, fun p => decide (p = 3),
    fun q => decide (3 ≤ ((List.finRange 4).filter fun p => q p).length),
    fun r => ⟨(r - 1) % 4, Nat.mod_lt _ (by decide)⟩, fun v => decide (v = genesis),
    fun _ _ => false, fun _ => 0, fun _ => []⟩

def leaderVertex (s : State) (r : Nat) : Vertex := if r = 0 then genesis else some (s.leader r, r)

def noLeaderVoteQuorum (s : State) (r : Nat) (at' : Nat) (nodes add : Node → Bool) : Bool :=
  s.quorum fun p => add p ||
    (nodes p && !(s.vs (leaderVertex s (r - 1)) && s.es (some (p, at')) (leaderVertex s (r - 1))))

def vertices (s : State) : List Vertex :=
  genesis :: (List.range s.rounds).flatMap fun r => (List.range s.n).map fun p =>
    some (node p, r + 1)

def descendants (s : State) : Nat → List Vertex → List Vertex
  | 0, _ => []
  | fuel + 1, from' =>
    let children := (vertices s).filter fun c => s.vs c && from'.any fun v => s.es v c
    let deeper := descendants s fuel children
    (vertices s).filter fun c => children.contains c || deeper.contains c

def history (s : State) (v : Vertex) : List Vertex :=
  let below := descendants s (s.rounds + 1) [v]
  (vertices s).filter fun c => c == v || below.contains c

def previousLeader (s : State) (v : Vertex) : Nat → Nat
  | 0 => 0
  | r + 1 => if (history s v).contains (leaderVertex s r) then r else previousLeader s v r

def linearize (s : State) : Nat → Nat → List Vertex
  | 0, _ => []
  | _, 0 => []
  | fuel + 1, r =>
    let v := leaderVertex s r
    let prev := previousLeader s v r
    let old := history s (leaderVertex s prev)
    linearize s fuel prev ++ ((history s v).filter fun c => !old.contains c && c != v) ++ [v]

def add (s : State) (p : Node) (r : Nat) (delivered : Node → Bool) : State :=
  { s with
    vs := fun v => decide (v = some (p, r)) || s.vs v
    es := fun a b => s.es a b || (decide (a = some (p, r)) &&
      (if r = 1 then decide (b = genesis) else
        match b with
        | none => false
        | some (q, k) => decide (k + 1 = r) && delivered q)) }

def leaderMay (s : State) (p : Node) (r : Nat) (delivered : Node → Bool) : Bool :=
  decide (s.leader r ≠ p) || delivered (s.leader (r - 1)) ||
    noLeaderVoteQuorum s r r (fun q => s.vs (some (q, r))) (fun q => decide (q = p))

def step (s : State) : Action → State
  | .start c =>
    if s.n = 0 then
      { s with
        n := c.n, rounds := c.rounds, gst := c.gst, byzantine := c.byzantine, quorum := c.quorum
        leader := c.leader }
    else s
  | .correct p r delivered =>
    if index p < s.n ∧ s.byzantine p = false ∧ s.round p < r ∧ r ≤ s.rounds then
      if s.round p = 0 then
        if r = 1 then { add s p 1 delivered with round := fun q => if q = p then 1 else s.round q }
        else s
      else if (∀ q, delivered q = true → s.vs (some (q, r - 1)) = true) ∧
          s.quorum delivered = true ∧
          (s.gst ≤ r → ∀ q, index q < s.n → s.byzantine q = false → delivered q = true) ∧
          (delivered (s.leader (r - 1)) = true →
            (s.vs (leaderVertex s (r - 2)) = true ∧
              s.es (leaderVertex s (r - 1)) (leaderVertex s (r - 2)) = true) ∨
              noLeaderVoteQuorum s (r - 1) (r - 1) delivered (fun _ => false) = true) ∧
          leaderMay s p r delivered = true then
        { add s p r delivered with
          round := fun q => if q = p then r else s.round q
          log := fun q =>
            if q = p ∧ 2 < r ∧ s.quorum (fun v => delivered v &&
                s.es (some (v, r - 1)) (leaderVertex s (r - 2))) = true then
              linearize s (s.rounds + 1) (r - 2)
            else s.log q }
      else s
    else s
  | .byzantine p r delivered =>
    if s.byzantine p = true ∧ 0 < r ∧ r ≤ s.rounds ∧ s.vs (some (p, r)) = false then
      if r = 1 then add s p 1 delivered
      else if (∀ q, delivered q = true → s.vs (some (q, r - 1)) = true) ∧
          s.quorum delivered = true ∧ leaderMay s p r delivered = true then
        add s p r delivered
      else s
    else s

def Action.samples : List Action :=
  (List.range 16).flatMap fun k => [1, 2, 3].flatMap fun r =>
    let delivered : Node → Bool := fun p => k / 2 ^ p.val % 2 == 1
    [.correct 0 r delivered, .correct 1 r delivered, .correct 2 r delivered,
      .byzantine 3 r delivered]

def depth : Nat := 60

def edges_descend (s : State) : Prop :=
  ∀ p r c, s.vs (some (p, r)) = true → s.es (some (p, r)) c = true →
    s.vs c = true ∧ (match c with | none => r = 1 | some (_, k) => k + 1 = r)

def agreement (s : State) : Prop :=
  ∀ p q i, index p < s.n → index q < s.n → s.byzantine p = false → s.byzantine q = false →
    i < (s.log p).length → i < (s.log q).length → (s.log p)[i]? = (s.log q)[i]?

def commits (s : State) : Prop :=
  ∀ r p, 0 < r → r ≤ s.rounds → s.gst ≤ r → s.byzantine (s.leader r) = false → index p < s.n →
    s.byzantine p = false → r + 2 ≤ s.round p → leaderVertex s r ∈ s.log p

end SailfishSmall
