namespace TShout

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.emptyFor {α : Type} (_ : Int) : List α := []

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs T.shout -/
def T_shout (input : List Char) : Option (List Char) := do
  let self : List Char := input
  let text : (List Char) := self
  let v'1 ← (usize ((Int.ofNat (Lang.size text)) + 1))
  let mut held : (List Char) := (Lang.emptyFor v'1)
  held := (held ++ text)
  held := (held ++ ['!'])
  return held

def T_shout.inputs : List (List Char) := [[], ['a', '1']]

def T_shout_never_stops : Prop := ∀ input : List Char, (T_shout input).isSome = true

end TShout
