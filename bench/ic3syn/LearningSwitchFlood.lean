namespace LearningSwitchFlood

structure State where
  started : Bool
  src : Nat → Nat
  dst : Nat → Nat
  link : Nat → Nat
  pending : Nat → Nat → Nat → Bool
  routeDom : Nat → Nat → Bool
  routeTc : Nat → Nat → Nat → Bool
inductive Action where
  | address (p a b : Nat)
  | connect (a b : Nat)
  | start
  | newPacket (p : Nat)
  | flood (p sw0 sw1 : Nat)
  | route (p sw0 sw1 sw2 : Nat)
def init : State :=
  ⟨false, fun _ => 0, fun _ => 0, fun _ => 0, fun _ _ _ => false, fun _ _ => false,
    fun _ x y => decide (x = y)⟩
def learn (s : State) (p sw0 sw1 : Nat) : State :=
  if s.routeDom (s.src p) sw1 = false ∧ s.src p ≠ sw1 then
    { s with
      routeDom := fun a b => if a = s.src p ∧ b = sw1 then true else s.routeDom a b,
      routeTc := fun a x y =>
        if a = s.src p ∧ s.routeTc a x sw1 = true ∧ s.routeTc a sw0 y = true then true
        else s.routeTc a x y }
  else s
open Classical in
noncomputable def step (s : State) : Action → State
  | .address p a b => if s.started = false then
      { s with src := fun q => if q = p then a else s.src q,
               dst := fun q => if q = p then b else s.dst q } else s
  | .connect a b => if s.started = false then
      { s with link := fun n => if n = a then b else s.link n } else s
  | .start => { s with started := true }
  | .newPacket p => if s.started = true then
      { s with pending := fun q x y =>
          if q = p ∧ x = s.src p ∧ y = s.src p then true else s.pending q x y } else s
  | .flood p sw0 sw1 => if s.pending p sw0 sw1 = true ∧ s.routeDom (s.dst p) sw1 = false then
      { learn s p sw0 sw1 with
        pending := fun q x y =>
          if s.dst p ≠ sw1 ∧ q = p ∧ x = sw1 then decide (s.link sw1 = y ∧ y ≠ sw0)
          else s.pending q x y } else s
  | .route p sw0 sw1 sw2 =>
      if s.pending p sw0 sw1 = true ∧ s.routeDom (s.dst p) sw1 = true ∧
        s.routeTc (s.dst p) sw1 sw2 = true ∧ sw1 ≠ sw2 ∧
        (∀ z, s.routeTc (s.dst p) sw1 z = true → sw1 ≠ z → s.routeTc (s.dst p) sw2 z = true)
      then
      { learn s p sw0 sw1 with
        pending := fun q x y =>
          if s.dst p ≠ sw1 ∧ q = p ∧ x = sw1 ∧ y = sw2 then true else s.pending q x y } else s
def reflexive (s : State) : Prop := ∀ n x, s.routeTc n x x = true
def transitive (s : State) : Prop :=
  ∀ n x y z, s.routeTc n x y = true → s.routeTc n y z = true → s.routeTc n x z = true
def antisymmetric (s : State) : Prop :=
  ∀ n x y, s.routeTc n x y = true → s.routeTc n y x = true → x = y
def linear (s : State) : Prop :=
  ∀ n x y z, s.routeTc n x y = true → s.routeTc n x z = true →
    s.routeTc n y z = true ∨ s.routeTc n z y = true

end LearningSwitchFlood
