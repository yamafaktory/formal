namespace BoscoSmall

abbrev Proc := Fin 4

def index (p : Proc) : Nat := p.val

def proc (i : Nat) : Proc := ⟨i % 4, Nat.mod_lt _ (by decide)⟩

inductive Loc where
  | v0
  | v1
  | s0
  | s1
  | d0
  | d1
  | u0
  | u1
  deriving DecidableEq

structure State where
  n : Nat
  t : Nat
  f : Nat
  pc : Proc → Loc
  rcvd : Proc → Proc → Bool → Bool
  sent : Proc → Bool → Bool

inductive Move where
  | none
  | v0
  | v1
  | oneStep0
  | oneStep1
  | underlying0
  | underlying1
  | undecided
  deriving DecidableEq

inductive Action where
  | start (n t f : Nat) (proposes : Proc → Bool)
  | move (self : Proc) (r : Proc → Bool → Bool) (what : Move)

def init : State := ⟨0, 0, 0, fun _ => .v0, fun _ _ _ => false, fun _ _ => false⟩

def count (n : Nat) (p : Proc → Bool) : Nat := ((List.range n).filter fun i => p (proc i)).length

def correct (s : State) (p : Proc) : Prop := index p < s.n - s.f

instance (s : State) (p : Proc) : Decidable (correct s p) := by
  unfold correct
  infer_instance

def strong (s : State) : Nat := (s.n + 3 * s.t) / 2 + 1

def weak (s : State) : Nat := (s.n - s.t) / 2 + 1

def step (s : State) : Action → State
  | .start n t f proposes =>
    if s.n = 0 ∧ 3 * t < n ∧ f ≤ t then
      { s with n := n, t := t, f := f, pc := fun p => if proposes p = true then .v1 else .v0 }
    else s
  | .move self r what =>
    let zeros := count s.n fun p => r p false
    let ones := count s.n fun p => r p true
    let heard := count s.n fun p => r p false || r p true
    let sending := s.pc self = .s0 ∨ s.pc self = .s1
    if 0 < s.n ∧ correct s self ∧
        (∀ p m, r p m = true → index p < s.n ∧ (s.sent p m = true ∨ ¬ correct s p)) ∧
        (∀ p m, s.rcvd self p m = true → r p m = true) then
      let s' := { s with rcvd := fun p => if p = self then r else s.rcvd p }
      let goto := fun (l : Loc) => { s' with pc := fun p => if p = self then l else s.pc p }
      match what with
      | .none => s'
      | .v0 =>
        if s.pc self = .v0 then
          { goto .s0 with sent := fun p m => if p = self ∧ m = false then true else s.sent p m }
        else s
      | .v1 =>
        if s.pc self = .v1 then
          { goto .s1 with sent := fun p m => if p = self ∧ m = true then true else s.sent p m }
        else s
      | .oneStep0 =>
        if sending ∧ s.n - s.t ≤ heard ∧ strong s ≤ zeros then goto .d0 else s
      | .oneStep1 =>
        if sending ∧ s.n - s.t ≤ heard ∧ strong s ≤ ones then goto .d1 else s
      | .underlying0 =>
        if sending ∧ s.n - s.t ≤ heard ∧ weak s ≤ zeros ∧ ones < weak s ∧ zeros < strong s ∧
            ones < strong s then goto .u0 else s
      | .underlying1 =>
        if sending ∧ s.n - s.t ≤ heard ∧ weak s ≤ ones ∧ zeros < weak s ∧ zeros < strong s ∧
            ones < strong s then goto .u1 else s
      | .undecided =>
        if sending ∧ s.n - s.t ≤ heard ∧ weak s ≤ zeros ∧ weak s ≤ ones ∧ zeros < strong s ∧
            ones < strong s then goto (if s.pc self = .s0 then .u0 else .u1) else s
    else s

def bit (k i : Nat) : Bool := k / 2 ^ i % 2 == 1

def Action.samples : List Action :=
  ((List.range 8).map fun k => .start 4 1 1 fun p => bit k p.val) ++
    (List.range 256).flatMap fun k => [0, 1, 2].flatMap fun self =>
      [.none, .v0, .v1, .oneStep0, .oneStep1, .underlying0, .underlying1, .undecided].map fun w =>
        .move self (fun p m => bit k (2 * p.val + m.toNat)) w

def depth : Nat := 4

def lemma3 (s : State) : Prop :=
  ∀ p q, correct s p → correct s q → s.pc p = .d0 → s.pc q ≠ .d1

def lemma4_0 (s : State) : Prop :=
  ∀ p q, correct s p → correct s q → s.pc p = .d0 → s.pc q ≠ .u1

def lemma4_1 (s : State) : Prop :=
  ∀ p q, correct s p → correct s q → s.pc p = .d1 → s.pc q ≠ .u0

end BoscoSmall
