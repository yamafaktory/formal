namespace MongoLoglessDynamicRaft

structure State where
  currentTerm : Nat → Nat
  primary : Nat → Bool
  configVersion : Nat → Nat
  configTerm : Nat → Nat
  config : Nat → List Nat
inductive Action where
  | reconfig (i : Nat) (new : List Nat) (q : List Nat)
  | sendConfig (i j : Nat)
  | becomeLeader (i : Nat) (q : List Nat)
  | updateTerms (i j : Nat)
def init : State :=
  ⟨fun _ => 0, fun _ => false, fun _ => 1, fun _ => 0, fun _ => [0, 1, 2]⟩
def quorum (config q : List Nat) : Prop :=
  q.Nodup ∧ (∀ v ∈ q, v ∈ config) ∧ 2 * q.length > config.length
def overlap (x y : List Nat) : Prop :=
  ∀ p q, quorum x p → quorum y q → ∃ v, v ∈ p ∧ v ∈ q
def newer (s : State) (i j : Nat) : Prop :=
  s.configTerm i > s.configTerm j ∨
    (s.configTerm i = s.configTerm j ∧ s.configVersion i > s.configVersion j)
def newerOrEqual (s : State) (i j : Nat) : Prop :=
  (s.configTerm i = s.configTerm j ∧ s.configVersion i = s.configVersion j) ∨ newer s i j
def committed (s : State) (i : Nat) (q : List Nat) : Prop :=
  s.configTerm i = s.currentTerm i ∧ quorum (s.config i) q ∧
    ∀ t ∈ q, s.configVersion i = s.configVersion t ∧ s.configTerm i = s.configTerm t ∧
      s.currentTerm t = s.currentTerm i
open Classical in
noncomputable def step (s : State) : Action → State
  | .reconfig i new q => if s.primary i = true ∧ committed s i q ∧ new.Nodup ∧
        overlap (s.config i) new ∧ i ∈ new then
      { s with configTerm := fun j => if j = i then s.currentTerm i else s.configTerm j,
               configVersion :=
                 fun j => if j = i then s.configVersion i + 1 else s.configVersion j,
               config := fun j => if j = i then new else s.config j } else s
  | .sendConfig i j => if s.primary j = false ∧ newer s i j then
      { s with configVersion := fun k => if k = j then s.configVersion i else s.configVersion k,
               configTerm := fun k => if k = j then s.configTerm i else s.configTerm k,
               config := fun k => if k = j then s.config i else s.config k } else s
  | .becomeLeader i q => if i ∈ s.config i ∧ quorum (s.config i) q ∧ i ∈ q ∧
        (∀ v ∈ q, s.currentTerm v < s.currentTerm i + 1 ∧ newerOrEqual s i v) then
      { s with currentTerm := fun j => if j ∈ q then s.currentTerm i + 1 else s.currentTerm j,
               primary :=
                 fun j => if j = i then true else if j ∈ q then false else s.primary j,
               configTerm :=
                 fun j => if j = i then s.currentTerm i + 1 else s.configTerm j } else s
  | .updateTerms i j => if s.currentTerm i > s.currentTerm j then
      { s with currentTerm := fun k => if k = j then s.currentTerm i else s.currentTerm k,
               primary := fun k => if k = j then false else s.primary k } else s
def safety (s : State) : Prop :=
  ∀ i j, s.primary i = true → s.primary j = true → s.currentTerm i = s.currentTerm j → i = j

end MongoLoglessDynamicRaft
