namespace Clip

def Int.samples : List Int := [0, 1, -1, 2, 255, -9223372036854775808, 9223372036854775807]

def Lang.ascii (text : String) : List Int := text.toList.map fun c => Int.ofNat c.toNat

def Lang.cut {α : Type} (xs : List α) (a b : Int) : Option (List α) :=
  if 0 ≤ a ∧ a ≤ b ∧ b ≤ Int.ofNat xs.length then some ((xs.take b.toNat).drop a.toNat) else none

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

def Lang.runeCount (text : List Int) : Int := Int.ofNat (runes text).length

def isize (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.go Clip -/
def Clip (input : (List Int) × Int) : Option (List Int) := do
  let s : List Int := input.1
  let n : Int := input.2
  if ((decide (n < (Int.ofNat (List.length s)))) && (decide ((Lang.runeCount s) > 1))) then
    let v'1 ← (Lang.cut s 0 n)
    return ((v'1 ++ (Lang.ascii "\\")) ++ ([226, 128, 166] : List Int))
  return s

def Clip.valid (input : (List Int) × Int) : Bool := input.1.all (fun x0 => (u8 x0).isSome) && (isize input.2).isSome

def Clip.inputs : List ((List Int) × Int) := [([], 0), ([97, 49], 1), ((Lang.ascii "\\"), 1), (((Lang.ascii "\\") ++ [97, 49]), 1), (([226, 128, 166] : List Int), 1), ((([226, 128, 166] : List Int) ++ [97, 49]), 1)]

def Clip_never_stops : Prop := ∀ input : (List Int) × Int, Clip.valid input = true → (Clip input).isSome = true

end Clip
