namespace ByMethod

def Int.samples : List Int := [0, 1, -1, 2, 4294967295, 255, 16, 15, 17, 254, 256, 3]

def Lang.within (bits n : Int) : Option Int := if 0 ≤ n ∧ n < bits then some n else none

def Lang.bothBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a &&& b)
  | .ofNat a, .negSucc b => .ofNat (a - (a &&& b))
  | .negSucc a, .ofNat b => .ofNat (b - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a ||| b)

def Lang.eitherBits : Int → Int → Int
  | .ofNat a, .ofNat b => .ofNat (a ||| b)
  | .ofNat a, .negSucc b => .negSucc (b - (a &&& b))
  | .negSucc a, .ofNat b => .negSucc (a - (a &&& b))
  | .negSucc a, .negSucc b => .negSucc (a &&& b)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

def u32 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 4294967295 then some n else none

def u32.wrap (n : Int) : Int := (n - 0) % 2 ^ 32 + 0

def u32.bits : Int := 32

/-- code: code.rs by_method -/
def by_method (input : Int × Int) : Option Int := do
  let n : Int := input.1
  let «by» : Int := input.2
  let v'1 ← (Lang.within u32.bits 16)
  let v'2 ← (Lang.within u32.bits «by»)
  let v'3 ← (u32 ((Lang.eitherBits (u32.wrap ((Lang.bothBits (n >>> (Int.toNat v'1)) 255) * 2 ^ (Int.toNat v'2))) 1) + (Int.tdiv n 2)))
  return (u8.wrap v'3)

def by_method.valid (input : Int × Int) : Bool := (u32 input.1).isSome && (u8 input.2).isSome

def by_method.inputs : List (Int × Int) := [(0, 0), (1, 1)]

def by_method_never_stops : Prop := ∀ input : Int × Int, by_method.valid input = true → (by_method input).isSome = true

end ByMethod
