namespace StrictI64

def Int.samples : List Int := [0, 1, -1, 2, 255, -9223372036854775808, 9223372036854775807, 9, 8, 10, 3, 4, 5, 6, 7]

def Lang.squareRoot (n : Int) : Option Int :=
  if n < 0 then none
  else some ((List.range 65).reverse.foldl
    (fun root k => if (root + 2 ^ k) * (root + 2 ^ k) ≤ n then root + 2 ^ k else root) 0)

def Lang.logOf (base n : Int) : Option Int :=
  if n ≤ 0 then none
  else some (Int.ofNat ((List.range 128).countP fun k => decide (base ^ (k + 1) ≤ n)))

def Lang.logTwo (n : Int) : Option Int := logOf 2 n

def Lang.logTen (n : Int) : Option Int := logOf 10 n

def Lang.logIn (n base : Int) : Option Int := if base < 2 then none else logOf base n

def Lang.dividedTurned (low a b : Int) : Option Int :=
  if b = 0 then none else some (if low < 0 ∧ a = low ∧ b = -1 then low else Int.tdiv a b)

def Lang.leftTurned (a b : Int) : Option Int := if b = 0 then none else some (Int.tmod a b)

def Lang.euclid (low a b : Int) : Option Int :=
  if b = 0 ∨ low < 0 ∧ a = low ∧ b = -1 then none else some (Int.ediv a b)

def Lang.euclidLeft (low a b : Int) : Option Int :=
  if b = 0 ∨ low < 0 ∧ a = low ∧ b = -1 then none else some (Int.emod a b)

def Lang.clamped (n low high : Int) : Option Int :=
  if low ≤ high then some (max low (min high n)) else none

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def i64.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.rs strict_i64 -/
def strict_i64 (input : Int × Int × Int) : Option Int := do
  let kind : Int := input.1
  let a : Int := input.2.1
  let b : Int := input.2.2
  let v'1 : Int := (Int.tmod kind 9)
  let v'18 : Int ← if (v'1 == 0) then
    let v'2 ← (Lang.dividedTurned (-9223372036854775808) a b)
    pure v'2
  else
    let v'17 : Int ← if (v'1 == 1) then
      let v'3 ← (Lang.leftTurned a b)
      pure v'3
    else
      let v'16 : Int ← if (v'1 == 2) then
        let v'4 ← (Lang.euclid (-9223372036854775808) a b)
        pure v'4
      else
        let v'15 : Int ← if (v'1 == 3) then
          let v'5 ← (Lang.euclidLeft (-9223372036854775808) a b)
          pure v'5
        else
          let v'14 : Int ← if (v'1 == 4) then
            let v'6 ← (Lang.squareRoot a)
            pure v'6
          else
            let v'13 : Int ← if (v'1 == 5) then
              let v'7 ← (Lang.logTwo a)
              pure (i64.wrap v'7)
            else
              let v'12 : Int ← if (v'1 == 6) then
                let v'8 ← (Lang.logTen a)
                pure (i64.wrap v'8)
              else
                let v'11 : Int ← if (v'1 == 7) then
                  let v'9 ← (Lang.clamped a b 9)
                  pure v'9
                else
                  let v'10 ← (Lang.logIn a b)
                  pure (i64.wrap v'10)
                pure v'11
              pure v'12
            pure v'13
          pure v'14
        pure v'15
      pure v'16
    pure v'17
  return v'18

def strict_i64.valid (input : Int × Int × Int) : Bool := (u8 input.1).isSome && (i64 input.2.1).isSome && (i64 input.2.2).isSome

def strict_i64.inputs : List (Int × Int × Int) := [(0, 0, 0), (1, 1, 1)]

def strict_i64_never_stops : Prop := ∀ input : Int × Int × Int, strict_i64.valid input = true → (strict_i64 input).isSome = true

end StrictI64
