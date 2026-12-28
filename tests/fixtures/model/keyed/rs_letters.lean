namespace Letters

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.placed (text : List Char) : List (Int × Char) :=
  text.zipIdx.map fun (c, i) => (Int.ofNat (size (text.take i)), c)

def Lang.withItem {α : Type} [Ord α] : List α → α → List α
  | [], x => [x]
  | y :: rest, x => match compare x y with
    | .lt => x :: y :: rest
    | .eq => y :: rest
    | .gt => y :: withItem rest x

def Lang.withItems {α : Type} [Ord α] (xs ys : List α) : List α := ys.foldl withItem xs

def Lang.setOf {α : Type} [Ord α] (xs : List α) : List α := withItems [] xs

def Lang.withEntry {κ ν : Type} [Ord κ] : List (κ × ν) → κ → ν → List (κ × ν)
  | [], k, v => [(k, v)]
  | (l, w) :: rest, k, v => match compare k l with
    | .lt => (k, v) :: (l, w) :: rest
    | .eq => (l, v) :: rest
    | .gt => (l, w) :: withEntry rest k v

def Lang.lookupFor {κ ν : Type} [BEq κ] (xs : List (κ × ν)) (k : κ) (_ : ν) : Option ν :=
  xs.lookup k

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs letters -/
def letters (input : List Char) : Option (List Char) := do
  let text : List Char := input
  let held : (List Char) := (Lang.setOf text)
  let mut found : (List (Char × Int)) := []
  for v'1 in (Lang.placed text) do
    let «at» : Int := v'1.1
    let c : Char := v'1.2
    let v'2 : Int := «at»
    let v'3 : (List (Char × Int)) := found
    let v'4 : (Option Int) := (Lang.lookupFor v'3 c v'2)
    found := (Lang.withEntry v'3 c v'2)
    pure ()
  let mut out : (List Char) := []
  for v'5 in found do
    let c : Char := v'5.1
    let «at» : Int := v'5.2
    let v'7 ← if (List.contains held c) then
      let v'6 ← (usize (Int.tdiv «at» 2))
      pure ((Int.tmod «at» 2) == 0)
    else
      pure false
    if v'7 then
      out := (out ++ [c])
      pure ()
    pure ()
  return out

def letters.inputs : List (List Char) := [[], ['a', '1']]

def letters_never_stops : Prop := ∀ input : List Char, (letters input).isSome = true

end Letters
