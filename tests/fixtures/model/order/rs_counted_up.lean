namespace CountedUp

def Int.samples : List Int := [0, 1, -1, 2, 255, 9, 8, 10]

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

structure Tally where
  count : Int
  deriving DecidableEq, Repr, Inhabited

def Tally.fits (p : Tally) : Bool := (u8 p.count).isSome

def Tally_up (input : Tally) : Option ((Option Int) × Tally) := do
  let mut self : Tally := input
  self := { self with count := (u8.wrap (self.count + 1)) }
  return ((some self.count), self)

/-- code: code.rs counted_up -/
def counted_up (input : (List Int) × Int) : Option Int := do
  let items : List Int := input.1
  let count : Int := input.2
  let mut tally : Tally := ({ count := count } : Tally)
  let v'1 ← Tally_up (tally)
  tally := v'1.2
  let v'2 : (Option Int) := v'1.1
  let v'3 ← if (Option.isSome v'2) then
    let a : Int := (Option.getD v'2 default)
    let v'4 ← Tally_up (tally)
    tally := v'4.2
    let v'5 : (Option Int) := v'4.1
    let v'6 ← if (Option.isSome v'5) then
      let b : Int := (Option.getD v'5 default)
      pure (decide (b > 9))
    else
      pure false
    pure (v'6, v'5)
  else
    pure (false, default)
  if v'3.1 then
    let a : Int := (Option.getD v'2 default)
    let b : Int := (Option.getD v'3.2 default)
    return (u8.wrap (a + tally.count))
  return (u8.wrap (tally.count + (u8.wrap (Int.ofNat (List.length items)))))

def counted_up.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2).isSome

def counted_up.inputs : List ((List Int) × Int) := [([0], 0), ([1], 1)]

def counted_up_never_stops : Prop := ∀ input : (List Int) × Int, counted_up.valid input = true → (counted_up input).isSome = true

end CountedUp
