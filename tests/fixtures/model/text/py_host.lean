namespace Host

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.between {α : Type} (xs : List α) (a b : Int) : List α :=
  let from_end (n : Int) : Nat := (if n < 0 then n + Int.ofNat xs.length else n).toNat
  (xs.take (from_end b)).drop (from_end a)

def Lang.startsWith {α : Type} [BEq α] (xs part : List α) : Bool := part.isPrefixOf xs

def Lang.space (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (8192 ≤ n && n ≤ 8202) ||
    [32, 133, 160, 5760, 8232, 8233, 8239, 8287, 12288].contains n

def Lang.spaceOrMark (c : Char) : Bool := space c || (28 ≤ c.toNat && c.toNat ≤ 31)

def Lang.dropEnd {α : Type} (test : α → Bool) (xs : List α) : List α :=
  (xs.reverse.dropWhile test).reverse

def Lang.strip (text : List Char) : List Char := dropEnd spaceOrMark (text.dropWhile spaceOrMark)

/-- code: code.py host -/
def host (input : List Char) : Option (List Char) := do
  let url : List Char := input
  if (!(Lang.startsWith url ("http://".toList))) then
    return (Lang.between url (-3) (Int.ofNat (List.length url)))
  let rest : (List Char) := (Lang.strip (Lang.between url 7 (Int.ofNat (List.length url))))
  for v'1 in (Lang.numbered (rest.map fun c => [c])) do
    let i : Int := v'1.1
    let c : (List Char) := v'1.2
    if ((c == ("/".toList)) || (c == ("?".toList))) then
      return (Lang.between rest 0 i)
    pure ()
  return rest

def host.inputs : List (List Char) := [[], ['a', '1'], ("http://".toList), (("http://".toList) ++ ['a', '1']), ("/".toList), (("/".toList) ++ ['a', '1']), ("?".toList), (("?".toList) ++ ['a', '1'])]

def host_never_stops : Prop := ∀ input : List Char, (host input).isSome = true

end Host
