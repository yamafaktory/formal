namespace EndsChanged

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs ends_changed -/
def ends_changed (input : (List Int) × Int) : Option (List Int) := do
  let mut items : List Int := input.1
  let n : Int := input.2
  let mut items'1 : (List Int) := items
  let v'2 : (List Int) := items'1
  let v'3 : (Option Int) := (List.getLast? v'2)
  if (Option.isSome v'3) then
    let mut last : Int := (Option.getD v'3 default)
    let v'4 ← (u8 (last + n))
    last := v'4
    items'1 := (List.set items'1 (Int.toNat ((Int.ofNat (List.length v'2)) - 1)) last)
    pure ()
  let v'5 : (List Int) := items'1
  let v'6 : (Option Int) := (List.head? v'5)
  let v'7 ← v'6
  items'1 := (List.set items'1 (Int.toNat 0) n)
  let v'8 ← (Lang.item items'1 1)
  let v'9 : Int := v'8
  let mut second : Int := v'9
  let v'10 ← (u8 (second - 1))
  second := v'10
  items'1 := (List.set items'1 (Int.toNat 1) second)
  return items'1

def ends_changed.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def ends_changed.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def ends_changed_never_stops : Prop := ∀ input : (List Int) × Int, ends_changed.valid input = true → (ends_changed input).isSome = true

end EndsChanged
