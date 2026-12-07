import Formal.Temporal

namespace TokenRingAny

abbrev State (n m : Nat) := Fin (n + 2) → Fin (m + 2)

inductive Action (n : Nat) where
  | createToken
  | passToken (i : Fin (n + 2))

def first (n : Nat) : Fin (n + 2) := ⟨0, by omega⟩

def pred {n : Nat} (i : Fin (n + 2)) : Fin (n + 2) :=
  ⟨(i.val + n + 1) % (n + 2), Nat.mod_lt _ (by omega)⟩

def next {m : Nat} (x : Fin (m + 2)) : Fin (m + 2) :=
  ⟨(x.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩

def back {m : Nat} (x : Fin (m + 2)) : Fin (m + 2) :=
  ⟨(x.val + m + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩

def step {n m : Nat} (c : State n m) : Action n → State n m
  | .createToken =>
    if c (first n) = c (pred (first n)) then
      fun j => if j = first n then next (c (pred (first n))) else c j
    else c
  | .passToken i =>
    if i ≠ first n ∧ c i ≠ c (pred i) then fun j => if j = i then c (pred i) else c j else c

def unique {n m : Nat} (c : State n m) : Prop :=
  (∃ i : Fin (n + 2), (∀ j : Fin (n + 2), j < i → c j = c (first n)) ∧
      (∀ j : Fin (n + 2), i ≤ j → c j = back (c (first n)))) ∨
    ∀ j, c j = c (first n)

def stab_any : Prop :=
  ∀ n m, n ≤ m → Temporal.stable (fun _ => True) (@step n m) unique

end TokenRingAny
