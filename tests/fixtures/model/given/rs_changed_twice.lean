namespace ChangedTwice

def Int.samples : List Int := [0, 1, -1, 2, 255, 3, 4]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

def usize (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 18446744073709551615 then some n else none

def count_by'2 (input : (List Int) × Int) : Option Int := do
  let items : List Int := input.1
  let held'1'0 : Int := input.2
  let mut n : Int := 0
  for v'1 in items do
    let item : Int := v'1
    let v'10 := fun (v'2 : Int) => do
      let v'8 := fun (v'3 : Int) => do
        let v'6 := fun (v'4 : Int) => do
          let v'5 ← (u8 ((Int.tdiv v'4 2) + held'1'0))
          return v'5
        let v'7 ← (v'6 v'3)
        return v'7
      let v'9 ← (v'8 v'2)
      return (decide (v'9 > 3))
    let v'11 ← (v'10 item)
    if v'11 then
      let v'12 ← (usize (n + 1))
      n := v'12
      pure ()
    pure ()
  return n

def run'_twice'1 (input : Int × Int) : Option Int := do
  let n : Int := input.1
  let held'1'0 : Int := input.2
  let v'13 ← count_by'2 ([n, 3], held'1'0)
  let held : Int := v'13
  let v'19 := fun (v'14 : Int) => do
    let v'17 := fun (v'15 : Int) => do
      let v'16 ← (u8 ((Int.tdiv v'15 2) + held'1'0))
      return v'16
    let v'18 ← (v'17 v'14)
    return v'18
  let v'20 ← (v'19 n)
  let v'26 := fun (v'21 : Int) => do
    let v'24 := fun (v'22 : Int) => do
      let v'23 ← (u8 ((Int.tdiv v'22 2) + held'1'0))
      return v'23
    let v'25 ← (v'24 v'21)
    return v'25
  let v'27 ← (v'26 v'20)
  let v'28 ← (u8 (v'27 + (u8.wrap held)))
  return v'28

def count_by'4 (input : (List Int) × Int) : Option Int := do
  let items : List Int := input.1
  let held'1'0 : Int := input.2
  let mut n : Int := 0
  for v'30 in items do
    let item : Int := v'30
    let v'36 := fun (v'31 : Int) => do
      let v'34 := fun (v'32 : Int) => do
        let v'33 ← (u8 ((Int.tdiv v'32 2) + held'1'0))
        return v'33
      let v'35 ← (v'34 v'31)
      return (decide (v'35 > 3))
    let v'37 ← (v'36 item)
    if v'37 then
      let v'38 ← (usize (n + 1))
      n := v'38
      pure ()
    pure ()
  return n

def run'_twice'3 (input : Int × Int) : Option Int := do
  let n : Int := input.1
  let held'1'0 : Int := input.2
  let v'39 ← count_by'4 ([n, 3], held'1'0)
  let held : Int := v'39
  let v'42 := fun (v'40 : Int) => do
    let v'41 ← (u8 ((Int.tdiv v'40 2) + held'1'0))
    return v'41
  let v'43 ← (v'42 n)
  let v'46 := fun (v'44 : Int) => do
    let v'45 ← (u8 ((Int.tdiv v'44 2) + held'1'0))
    return v'45
  let v'47 ← (v'46 v'43)
  let v'48 ← (u8 (v'47 + (u8.wrap held)))
  return v'48

/-- code: code.rs changed_twice -/
def changed_twice (input : Int × Int) : Option Int := do
  let n : Int := input.1
  let k : Int := input.2
  let v'29 ← run'_twice'1 (n, k)
  let v'49 ← run'_twice'3 (n, k)
  let v'50 ← (u8 (v'29 - v'49))
  return v'50

def changed_twice.valid (input : Int × Int) : Bool := (u8 input.1).isSome && (u8 input.2).isSome

def changed_twice.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def changed_twice_never_stops : Prop := ∀ input : Int × Int, changed_twice.valid input = true → (changed_twice input).isSome = true

end ChangedTwice
