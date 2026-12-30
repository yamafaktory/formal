namespace Renamed

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807]

def Lang.nothing {α : Type} (_ : List α) : List α := []

def Lang.inOrder {α : Type} [Ord α] (xs : List α) : Bool :=
  (xs.zip (xs.drop 1)).all fun (x, y) => compare x y == .lt

def Lang.withEntry {κ ν : Type} [Ord κ] : List (κ × ν) → κ → ν → List (κ × ν)
  | [], k, v => [(k, v)]
  | (l, w) :: rest, k, v => match compare k l with
    | .lt => (k, v) :: (l, w) :: rest
    | .eq => (l, v) :: rest
    | .gt => (l, w) :: withEntry rest k v

def Lang.mapOf {κ ν : Type} [Ord κ] (xs : List (κ × ν)) : List (κ × ν) :=
  xs.foldl (fun held (k, v) => withEntry held k v) []

def Lang.lookup {κ ν : Type} [BEq κ] (xs : List (κ × ν)) (k : κ) : Option ν := xs.lookup k

def Lang.lookupFor {κ ν : Type} [BEq κ] (xs : List (κ × ν)) (k : κ) (_ : ν) : Option ν :=
  xs.lookup k

def Lang.withoutEntry {κ ν : Type} [BEq κ] (xs : List (κ × ν)) (k : κ) : List (κ × ν) :=
  xs.filter fun (l, _) => !(l == k)

def Lang.hasKey {κ ν : Type} [BEq κ] (xs : List (κ × ν)) (k : κ) : Bool :=
  xs.any fun (l, _) => l == k

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs renamed -/
def renamed (input : (List ((List Char) × Int)) × (List Char) × Int) : Option (List ((List Char) × Int)) := do
  let names : List ((List Char) × Int) := input.1
  let name : List Char := input.2.1
  let n : Int := input.2.2
  let mut held : (List ((List Char) × Int)) := names
  let v'1 : (List ((List Char) × Int)) := held
  let v'2 : (List ((List Char) × Int)) := v'1
  let v'3 : (Option Int) := (Lang.lookupFor v'2 name n)
  held := (Lang.withEntry v'2 name n)
  let v'4 ← if (Option.isSome v'3) then
    let before : Int := (Option.getD v'3 default)
    pure (before == n)
  else
    pure false
  if v'4 then
    let before : Int := (Option.getD v'3 default)
    let v'5 : (List ((List Char) × Int)) := held
    let v'6 : (List ((List Char) × Int)) := v'5
    held := (Lang.nothing v'6)
    pure ()
  else
    if (Option.isSome v'3) then
      let before : Int := (Option.getD v'3 default)
      let v'7 : (List ((List Char) × Int)) := held
      let v'8 : (List Char) := ("before".toList)
      let v'9 : (List ((List Char) × Int)) := v'7
      let v'10 : (Option Int) := (Lang.lookupFor v'9 v'8 before)
      held := (Lang.withEntry v'9 v'8 before)
      pure ()
    else
      let v'11 ← if (Option.isNone v'3) then
        pure (Lang.hasKey names ("a".toList))
      else
        pure false
      if v'11 then
        let v'12 : (List ((List Char) × Int)) := held
        let v'13 : (List Char) := ("a".toList)
        let v'14 : (List ((List Char) × Int)) := v'12
        let v'15 : (Option Int) := (Lang.lookup v'14 v'13)
        held := (Lang.withoutEntry v'14 v'13)
        pure ()
      else
        pure ()
      pure ()
    pure ()
  return held

def renamed.valid (input : (List ((List Char) × Int)) × (List Char) × Int) : Bool := (Lang.inOrder (input.1.map (·.1))) && input.1.all (fun x0 => (i64 x0.2).isSome) && (i64 input.2.2).isSome

def renamed.inputs : List ((List ((List Char) × Int)) × (List Char) × Int) := [((Lang.mapOf [([], 0), ([], 0)]), [], 0), ((Lang.mapOf [([], 1), (['a', '1'], 1)]), ['a', '1'], 1), ((Lang.mapOf [([], 2), (['a', '1'], 2)]), ['a', '1'], 2), ((Lang.mapOf [([], 3), (['a', '1'], 3)]), ['a', '1'], 3), ((Lang.mapOf [([], 4), (['a', '1'], 4)]), ['a', '1'], 4), ((Lang.mapOf [(("before".toList), 1), (("before".toList), 1)]), ("before".toList), 1), ((Lang.mapOf [((("before".toList) ++ ['a', '1']), 1), ((("before".toList) ++ ['a', '1']), 1)]), (("before".toList) ++ ['a', '1']), 1), ((Lang.mapOf [(("a".toList), 1), (("a".toList), 1)]), ("a".toList), 1), ((Lang.mapOf [((("a".toList) ++ ['a', '1']), 1), ((("a".toList) ++ ['a', '1']), 1)]), (("a".toList) ++ ['a', '1']), 1)]

def renamed_never_stops : Prop := ∀ input : (List ((List Char) × Int)) × (List Char) × Int, renamed.valid input = true → (renamed input).isSome = true

end Renamed
