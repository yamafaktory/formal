namespace Runes

def Int.samples : List Int := [0, 1, -1, 2, 255, 120, 119, 121, 31, 30, 32]

def Lang.rune : List Int → Int × Nat
  | [] => (65533, 1)
  | a :: rest =>
    let more (k : Nat) (low high : Int) : Bool :=
      (rest.take k).length == k && (rest.take k).all (fun b => 128 ≤ b && b < 192) &&
        rest.head?.any (fun b => low ≤ b && b ≤ high)
    let next (k : Nat) : Int := (rest.take k).foldl (fun n b => n * 64 + (b - 128)) 0
    if a < 128 then (a, 1)
    else if 194 ≤ a && a < 224 && more 1 128 191 then ((a - 192) * 64 + next 1, 2)
    else if 224 ≤ a && a < 240
        && more 2 (if a = 224 then 160 else 128) (if a = 237 then 159 else 191) then
      ((a - 224) * 4096 + next 2, 3)
    else if 240 ≤ a && a < 245
        && more 3 (if a = 240 then 144 else 128) (if a = 244 then 143 else 191) then
      ((a - 240) * 262144 + next 3, 4)
    else (65533, 1)

def Lang.runesFrom : Nat → Int → List Int → List (Int × Int)
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, at_, text =>
    let (r, n) := rune text
    (at_, r) :: runesFrom fuel (at_ + Int.ofNat n) (text.drop n)

def Lang.runes (text : List Int) : List (Int × Int) := runesFrom text.length 0 text

def i32.wrap (n : Int) : Int := (n - (-2147483648)) % 2 ^ 32 + (-2147483648)

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.go Runes -/
def Runes (input : List Int) : Option Int := do
  let s : List Int := input
  let mut last : Int := 120
  for v'1 in ((Lang.runes s).map (·.2)) do
    let c : Int := v'1
    last := (i32.wrap ((i32.wrap (last * 31)) + c))
    pure ()
  return last

def Runes.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def Runes.inputs : List (List Int) := [[], [97, 49]]

def Runes_never_stops : Prop := ∀ input : List Int, Runes.valid input = true → (Runes input).isSome = true

end Runes
