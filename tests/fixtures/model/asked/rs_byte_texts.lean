namespace ByteTexts

def Int.samples : List Int := [0, 1, -1, 2, 255, 18446744073709551615, 5, 4, 6, 3, 80, 79, 81, 78, 10, 9, 11, 100, 99, 101]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

def Lang.endsWith {α : Type} [BEq α] (xs part : List α) : Bool := part.isSuffixOf xs

def Lang.withoutStart {α : Type} [BEq α] (xs part : List α) : Option (List α) :=
  if part.isPrefixOf xs then some (xs.drop part.length) else none

def Lang.withoutEnd {α : Type} [BEq α] (xs part : List α) : Option (List α) :=
  if part.isSuffixOf xs then some (xs.take (xs.length - part.length)) else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

/-- code: code.rs byte_texts -/
def byte_texts (input : (List Int) × Int) : Option (Int × Int × Bool × (List Int)) := do
  let n : Int := input.2
  let input : List Int := input.1
  let v'1 ← (Lang.item [0, 255, 92, 34, 10] (Int.tmod n 5))
  let marked : Int := v'1
  let v'4 : Int ← if (input == [71, 69, 84]) then
    pure 1
  else
    let v'3 : Int ← if (input == []) then
      pure 2
    else
      let v'2 : Int ← if ((decide (input.length ≥ 2)) && ((input[0]!) == 80) && ((input[1]!) == 79)) then
        pure 3
      else
        pure 4
      pure v'2
    pure v'3
  let mut kind : Int := v'4
  let v'5 ← (Lang.item [[71, 69, 84, 32], [80, 79, 83, 84, 32], [92, 110, 32]] (Int.tmod n 3))
  let mut line : (List Int) := v'5
  let v'6 : (List Int) := line
  let v'7 : (List Int) := v'6
  line := (List.append v'7 input)
  line := (line ++ [marked])
  let v'8 : (Option (List Int)) := (Lang.withoutStart line [71, 69, 84, 32])
  if (Option.isSome v'8) then
    let rest : (List Int) := (Option.getD v'8 default)
    let v'9 ← (usize (10 * (Int.ofNat (List.length rest))))
    let v'10 ← (usize (kind + v'9))
    kind := v'10
    pure ()
  if (Option.isSome (Lang.withoutEnd line [255])) then
    let v'11 ← (usize (kind + 100))
    kind := v'11
    pure ()
  let v'13 : Int := kind
  let v'12 ← (Lang.item [120, 121, 122] (Int.tmod n 3))
  let v'14 : (List Int) := line
  let v'15 ← (Lang.cut v'14 0 2)
  return (v'13, v'12, ((v'15 == [80, 79]) || (Lang.endsWith line [10])), line)

def byte_texts.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (usize input.2).isSome

def byte_texts.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def byte_texts_never_stops : Prop := ∀ input : (List Int) × Int, byte_texts.valid input = true → (byte_texts input).isSome = true

end ByteTexts
