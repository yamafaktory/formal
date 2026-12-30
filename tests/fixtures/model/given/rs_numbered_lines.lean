namespace NumberedLines

def Int.samples : List Int := [0, 1, -1, 2, 255]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.decimal (n : Int) : List Char := (toString n).toList

def Lang.each {α β : Type} (xs : List α) (f : α → β) : List β := xs.map f

def Lang.eachOrStop {α β : Type} (xs : List α) (f : α → Option β) : Option (List β) := xs.mapM f

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def each_line'1 (input : (List Int) × Int) : Option (List (List Char)) := do
  let parts : List Int := input.1
  let held'0'0 : Int := input.2
  let v'11 : (List (Int × Int)) := (Lang.numbered parts)
  let v'10 := fun (v'1 : (Int × Int)) => do
    let v'2 : Int := v'1.1
    let v'3 : Int := v'1.2
    let v'8 := fun (v'4 : Int) (v'5 : Int) => do
      let v'6 ← (Lang.nonzero held'0'0)
      let v'7 ← (u8 (Int.tdiv v'5 v'6))
      return ((Lang.decimal v'4) ++ (": ".toList) ++ (Lang.decimal v'7))
    let v'9 ← (v'8 v'2 v'3)
    return v'9
  let v'12 ← (Lang.eachOrStop v'11 v'10)
  return v'12

def each_line'2 (input : (List (List Char)) × Int) : Option (List (List Char)) := do
  let parts : List (List Char) := input.1
  let held'1'0 : Int := input.2
  let v'22 : (List (Int × (List Char))) := (Lang.numbered parts)
  let v'21 := fun (v'14 : (Int × (List Char))) => Id.run do
    let v'15 : Int := v'14.1
    let v'16 : (List Char) := v'14.2
    let v'20 := fun (v'17 : Int) (v'18 : (List Char)) => Id.run do
      let v'19 : (List Char) ← if (decide (v'17 > 0)) then
        pure v'18
      else
        pure ((Lang.decimal held'1'0) ++ v'18)
      return v'19
    return (v'20 v'15 v'16)
  return (Lang.each v'22 v'21)

/-- code: code.rs numbered_lines -/
def numbered_lines (input : (List Int) × (List (List Char)) × Int) : Option ((List (List Char)) × (List (List Char))) := do
  let items : List Int := input.1
  let names : List (List Char) := input.2.1
  let «at» : Int := input.2.2
  let v'13 ← each_line'1 (items, «at»)
  let v'23 ← each_line'2 (names, «at»)
  return (v'13, v'23)

def numbered_lines.valid (input : (List Int) × (List (List Char)) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2.2).isSome

def numbered_lines.inputs : List ((List Int) × (List (List Char)) × Int) := [([0], [[]], 0), ([1], [['a', '1']], 1)]

def numbered_lines_never_stops : Prop := ∀ input : (List Int) × (List (List Char)) × Int, numbered_lines.valid input = true → (numbered_lines input).isSome = true

end NumberedLines
