namespace ReadersWritersSmall

abbrev Actor := Fin 3

inductive Kind where
  | read
  | write
  deriving DecidableEq

structure State where
  readers : Actor → Bool
  writers : Actor → Bool
  waiting : List (Kind × Actor)

inductive Action where
  | tryRead (a : Actor)
  | tryWrite (a : Actor)
  | readOrWrite
  | stop (a : Actor)

def init : State := ⟨fun _ => false, fun _ => false, []⟩

def step (s : State) : Action → State
  | .tryRead a =>
    if (Kind.read, a) ∉ s.waiting then { s with waiting := s.waiting ++ [(Kind.read, a)] } else s
  | .tryWrite a =>
    if (Kind.write, a) ∉ s.waiting then { s with waiting := s.waiting ++ [(Kind.write, a)] } else s
  | .readOrWrite =>
    match s.waiting with
    | [] => s
    | (.read, a) :: rest =>
      if ∀ n, s.writers n = false then
        { s with readers := fun x => if x = a then true else s.readers x, waiting := rest }
      else s
    | (.write, a) :: rest =>
      if (∀ n, s.writers n = false) ∧ (∀ n, s.readers n = false) then
        { s with writers := fun x => if x = a then true else s.writers x, waiting := rest }
      else s
  | .stop a =>
    if s.readers a = true then { s with readers := fun x => if x = a then false else s.readers x }
    else if s.writers a = true then
      { s with writers := fun x => if x = a then false else s.writers x }
    else s

def Action.samples : List Action :=
  .readOrWrite :: (List.finRange 3).flatMap fun a => [.tryRead a, .tryWrite a, .stop a]

def depth : Nat := 60

def not_both (s : State) : Prop := ∀ a b, s.readers a = true → s.writers b = false

def one_writer (s : State) : Prop := ∀ a b, s.writers a = true → s.writers b = true → a = b

end ReadersWritersSmall
