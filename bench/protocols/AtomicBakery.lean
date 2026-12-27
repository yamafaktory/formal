namespace AtomicBakery

inductive Location where
  | p1
  | p2
  | p3
  | p4
  | p5
  | p6
  | cs
  | p7
  deriving DecidableEq

structure State where
  n : Nat
  num : Nat → Nat
  flag : Nat → Bool
  pc : Nat → Location
  unread : Nat → Nat → Bool
  max : Nat → Nat
  nxt : Nat → Nat

inductive Action where
  | start (n : Nat)
  | choose (p : Nat)
  | read (p i : Nat)
  | readAll (p : Nat)
  | number (p : Nat)
  | chosen (p : Nat)
  | pick (p i : Nat)
  | enter (p : Nat)
  | compare (p : Nat)
  | leave (p : Nat)
  | reset (p : Nat)

def init : State :=
  ⟨0, fun _ => 0, fun _ => false, fun _ => .p1, fun _ _ => false, fun _ => 0, fun _ => 0⟩

def goto (s : State) (p : Nat) (l : Location) : Nat → Location :=
  fun q => if q = p then l else s.pc q

def others (s : State) (p : Nat) : Nat → Nat → Bool :=
  fun q i => if q = p then decide (i < s.n ∧ i ≠ p) else s.unread q i

def before (s : State) (j i : Nat) : Prop :=
  s.num j < s.num i ∨ (s.num i = s.num j ∧ j ≤ i)

instance (s : State) (j i : Nat) : Decidable (before s j i) := by
  unfold before
  infer_instance

def step (s : State) : Action → State
  | .start n => if s.n = 0 then { s with n := n } else s
  | .choose p =>
    if p < s.n ∧ s.pc p = .p1 then
      { s with
        unread := others s p
        max := fun q => if q = p then 0 else s.max q
        flag := fun q => if q = p then true else s.flag q
        pc := goto s p .p2 }
    else s
  | .read p i =>
    if s.pc p = .p2 ∧ s.unread p i = true then
      { s with
        unread := fun q j => if q = p ∧ j = i then false else s.unread q j
        max := fun q => if q = p ∧ s.num i > s.max p then s.num i else s.max q }
    else s
  | .readAll p =>
    if s.pc p = .p2 ∧ ∀ i, i < s.n → s.unread p i = false then { s with pc := goto s p .p3 } else s
  | .number p =>
    if s.pc p = .p3 then
      { s with num := fun q => if q = p then s.max p + 1 else s.num q, pc := goto s p .p4 }
    else s
  | .chosen p =>
    if s.pc p = .p4 then
      { s with
        flag := fun q => if q = p then false else s.flag q
        unread := others s p
        pc := goto s p .p5 }
    else s
  | .pick p i =>
    if s.pc p = .p5 ∧ s.unread p i = true ∧ s.flag i = false then
      { s with nxt := fun q => if q = p then i else s.nxt q, pc := goto s p .p6 }
    else s
  | .enter p =>
    if s.pc p = .p5 ∧ ∀ i, i < s.n → s.unread p i = false then { s with pc := goto s p .cs } else s
  | .compare p =>
    if s.pc p = .p6 ∧ (s.num (s.nxt p) = 0 ∨ before s p (s.nxt p)) then
      { s with
        unread := fun q j => if q = p ∧ j = s.nxt p then false else s.unread q j
        pc := goto s p .p5 }
    else s
  | .leave p => if s.pc p = .cs then { s with pc := goto s p .p7 } else s
  | .reset p =>
    if s.pc p = .p7 then
      { s with num := fun q => if q = p then 0 else s.num q, pc := goto s p .p1 }
    else s

def mutual_exclusion (s : State) : Prop := ∀ i j, i ≠ j → ¬(s.pc i = .cs ∧ s.pc j = .cs)

end AtomicBakery
