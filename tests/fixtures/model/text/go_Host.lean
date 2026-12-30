namespace Host

def Int.samples : List Int := [0, 1, -1, 2, 255, 47, 46, 48]

def Lang.item {α : Type} (xs : List α) (i : Int) : Option α :=
  if i < 0 then none else xs[i.toNat]?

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

def Lang.startsWith {α : Type} [BEq α] (xs part : List α) : Bool := part.isPrefixOf xs

def Lang.withoutEnd {α : Type} [BEq α] (xs part : List α) : Option (List α) :=
  if part.isSuffixOf xs then some (xs.take (xs.length - part.length)) else none

def Lang.trimEnd {α : Type} [BEq α] (xs part : List α) : List α := (withoutEnd xs part).getD xs

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

/-- code: code.go Host -/
def Host (input : List Int) : Option (List Int) := do
  let url : List Int := input
  if (!(Lang.startsWith url (Lang.ascii "http://"))) then
    return ([] : List Int)
  let v'1 ← (Lang.cut url (Int.ofNat (List.length (Lang.ascii "http://"))) (Int.ofNat (List.length url)))
  let rest : (List Int) := v'1
  for v'2 in (Lang.runes rest) do
    let i : Int := v'2.1
    let v'3 ← (Lang.item rest i)
    if (v'3 == 47) then
      let v'4 ← (Lang.cut rest 0 i)
      return v'4
    pure ()
  return (Lang.trimEnd rest ([195, 169, 10] : List Int))

def Host.valid (input : List Int) : Bool := input.all (fun x0 => (u8 x0).isSome)

def Host.inputs : List (List Int) := [[], [97, 49], (Lang.ascii "http://"), ((Lang.ascii "http://") ++ [97, 49]), ([195, 169, 10] : List Int), (([195, 169, 10] : List Int) ++ [97, 49])]

def Host_never_stops : Prop := ∀ input : List Int, Host.valid input = true → (Host input).isSome = true

end Host
