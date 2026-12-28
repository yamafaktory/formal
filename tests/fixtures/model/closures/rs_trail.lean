namespace Trail

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 3]

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.eachHeldOf {α β : Type} (xs : List α) (f : α → Option β) : List β := xs.filterMap f

def Lang.eachOf {α β : Type} (xs : List α) (f : α → List β) : List β := xs.flatMap f

def Lang.skip {α : Type} (xs : List α) (n : Int) : List α := xs.drop n.toNat

def Lang.take {α : Type} (xs : List α) (n : Int) : List α := xs.take n.toNat

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs trail -/
def trail (input : (List Int) × Int) : Option (List Int) := do
  let xs : List Int := input.1
  let k : Int := input.2
  let v'4 : (List (Int × Int)) := (Lang.skip (Lang.numbered xs) 1)
  let v'3 := fun (v'1 : (Int × Int)) => Id.run do
    let v'2 : (Option Int) ← if (v'1.1 == 2) then
      pure none
    else
      pure (some v'1.2)
    return v'2
  let v'8 : (List (Int × Int)) := (List.zip (List.append (Lang.eachHeldOf v'4 v'3) (Lang.take (List.reverse xs) 2)) xs)
  let v'7 := fun (v'5 : (Int × Int)) => Id.run do
    let v'6 : (List Int) ← if (v'5.1 == v'5.2) then
      pure [v'5.1, v'5.1]
    else
      pure [v'5.1, k]
    return v'6
  return (Lang.eachOf v'8 v'7)

def trail.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2).isSome

def trail.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def trail_never_stops : Prop := ∀ input : (List Int) × Int, trail.valid input = true → (trail input).isSome = true

end Trail
