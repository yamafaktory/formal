namespace Priced

def Lang.withEntry {κ ν : Type} [Ord κ] : List (κ × ν) → κ → ν → List (κ × ν)
  | [], k, v => [(k, v)]
  | (l, w) :: rest, k, v => match compare k l with
    | .lt => (k, v) :: (l, w) :: rest
    | .eq => (l, v) :: rest
    | .gt => (l, w) :: withEntry rest k v

def Lang.mapOf {κ ν : Type} [Ord κ] (xs : List (κ × ν)) : List (κ × ν) :=
  xs.foldl (fun held (k, v) => withEntry held k v) []

def Lang.lookup {κ ν : Type} [BEq κ] (xs : List (κ × ν)) (k : κ) : Option ν := xs.lookup k

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs priced -/
def priced (input : List (List Char)) : Option Int := do
  let names : List (List Char) := input
  let prices : (List ((List Char) × Int)) := (Lang.mapOf [(("a".toList), 3), (("b".toList), 5), (("a".toList), 4)])
  let mut sum : Int := 0
  for v'1 in names do
    let name : (List Char) := v'1
    let v'2 ← (i64 (sum + (Option.getD (Lang.lookup prices name) 1)))
    sum := v'2
    pure ()
  let v'4 : Int := sum
  let v'3 ← (Lang.lookup prices ("a".toList))
  let v'5 ← (i64 (v'4 * v'3))
  return v'5

def priced.inputs : List (List (List Char)) := [[[]], [['a', '1']], [("a".toList)], [(("a".toList) ++ ['a', '1'])], [("b".toList)], [(("b".toList) ++ ['a', '1'])]]

def priced_never_stops : Prop := ∀ input : List (List Char), (priced input).isSome = true

end Priced
