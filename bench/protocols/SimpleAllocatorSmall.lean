namespace SimpleAllocatorSmall

abbrev Client := Fin 3

abbrev Resource := Fin 2

structure State where
  unsat : Client → Resource → Bool
  alloc : Client → Resource → Bool

inductive Action where
  | request (c : Client) (wanted : Resource → Bool)
  | allocate (c : Client) (got : Resource → Bool)
  | giveBack (c : Client) (returned : Resource → Bool)

def init : State := ⟨fun _ _ => false, fun _ _ => false⟩

def step (s : State) : Action → State
  | .request c wanted =>
    if (∀ r, s.unsat c r = false) ∧ (∀ r, s.alloc c r = false) ∧ (∃ r, wanted r = true) then
      { s with unsat := fun d r => if d = c then wanted r else s.unsat d r }
    else s
  | .allocate c got =>
    if (∃ r, got r = true) ∧
        (∀ r, got r = true → s.unsat c r = true ∧ ∀ d, s.alloc d r = false) then
      { s with
        alloc := fun d r => if d = c then s.alloc d r || got r else s.alloc d r
        unsat := fun d r => if d = c then s.unsat d r && !got r else s.unsat d r }
    else s
  | .giveBack c returned =>
    if (∃ r, returned r = true) ∧ (∀ r, returned r = true → s.alloc c r = true) then
      { s with alloc := fun d r => if d = c then s.alloc d r && !returned r else s.alloc d r }
    else s

def Action.samples : List Action :=
  (List.finRange 3).flatMap fun c =>
    [(true, false), (false, true), (true, true)].flatMap fun (a, b) =>
      let set : Resource → Bool := fun r => if r = 0 then a else b
      [.request c set, .allocate c set, .giveBack c set]

def depth : Nat := 60

def mutex (s : State) : Prop :=
  ∀ c d r, s.alloc c r = true → s.alloc d r = true → c = d

end SimpleAllocatorSmall
