import Formal.Temporal

namespace TokenRingFewValues

def N : Nat := 6

def M : Nat := 3

abbrev State := Fin N → Fin M

inductive Action where
  | createToken
  | passToken (i : Fin N)

def Action.samples : List Action := .createToken :: (List.finRange N).map .passToken

def first : Fin N := ⟨0, by decide⟩

def pred (i : Fin N) : Fin N := ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by decide)⟩

def next (x : Fin M) : Fin M := ⟨(x.val + 1) % M, Nat.mod_lt _ (by decide)⟩

def back (x : Fin M) : Fin M := ⟨(x.val + M - 1) % M, Nat.mod_lt _ (by decide)⟩

def step (c : State) : Action → State
  | .createToken =>
    if c first = c (pred first) then
      fun j => if j = first then next (c (pred first)) else c j
    else c
  | .passToken i =>
    if i ≠ first ∧ c i ≠ c (pred i) then fun j => if j = i then c (pred i) else c j else c

def unique (c : State) : Prop :=
  (∃ i : Fin N, (∀ j : Fin N, j < i → c j = c first) ∧
      (∀ j : Fin N, i ≤ j → c j = back (c first))) ∨
    ∀ j, c j = c first

def stab : Prop := Temporal.stable (fun _ => True) step unique

end TokenRingFewValues
