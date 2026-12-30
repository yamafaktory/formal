namespace Spanned

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 6, 5, 7, 3, 4]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.numbered {α : Type} (xs : List α) : List (Int × α) :=
  xs.zipIdx.map fun (x, i) => (Int.ofNat i, x)

def Lang.mapped {α β : Type} (x : Option α) (f : α → β) : Option β := x.map f

def Lang.count {α : Type} (xs : List α) : Int := Int.ofNat xs.length

def Lang.withItem {α : Type} [Ord α] : List α → α → List α
  | [], x => [x]
  | y :: rest, x => match compare x y with
    | .lt => x :: y :: rest
    | .eq => y :: rest
    | .gt => y :: withItem rest x

def Lang.withItems {α : Type} [Ord α] (xs ys : List α) : List α := ys.foldl withItem xs

def Lang.setOf {α : Type} [Ord α] (xs : List α) : List α := withItems [] xs

def Lang.withEntry {κ ν : Type} [Ord κ] : List (κ × ν) → κ → ν → List (κ × ν)
  | [], k, v => [(k, v)]
  | (l, w) :: rest, k, v => match compare k l with
    | .lt => (k, v) :: (l, w) :: rest
    | .eq => (l, v) :: rest
    | .gt => (l, w) :: withEntry rest k v

def Lang.mapOf {κ ν : Type} [Ord κ] (xs : List (κ × ν)) : List (κ × ν) :=
  xs.foldl (fun held (k, v) => withEntry held k v) []

def Lang.entriesWithin {κ α : Type} [Ord κ] (key : α → κ) (xs : List α) (low high : Option κ)
    (last : Bool) : Option (List α) :=
  let isAfter (a b : κ) : Bool := compare a b == .gt
  if low.any fun a => high.any (isAfter a) then none
  else some (xs.filter fun x =>
    low.all (fun a => !isAfter a (key x)) &&
      high.all (fun b => compare (key x) b == .lt || (last && compare (key x) b == .eq)))

def Lang.lookupFor {κ ν : Type} [BEq κ] (xs : List (κ × ν)) (k : κ) (_ : ν) : Option ν :=
  xs.lookup k

def Lang.heldKeys {κ ν : Type} (xs : List (κ × ν)) : List κ := xs.map (·.1)

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

def i64.wrap (n : Int) : Int := (n - (-9223372036854775808)) % 2 ^ 64 + (-9223372036854775808)

/-- code: code.rs spanned -/
def spanned (input : (List Int) × Int × Int) : Option ((List Int) × ((Option Int) × Int)) := do
  let xs : List Int := input.1
  let low : Int := input.2.1
  let high : Int := input.2.2
  let mut held : (List (Int × Int)) := (Lang.mapOf [(0, 0)])
  for v'1 in (Lang.numbered xs) do
    let «at» : Int := v'1.1
    let x : Int := v'1.2
    let v'2 : (List (Int × Int)) := held
    let v'3 : Int := (i64.wrap «at»)
    let v'4 : (List (Int × Int)) := v'2
    let v'5 : (Option Int) := (Lang.lookupFor v'4 x v'3)
    held := (Lang.withEntry v'4 x v'3)
    pure ()
  let keys : (List Int) := (Lang.setOf (Lang.heldKeys held))
  let v'6 ← (Lang.entriesWithin (·.1) held none (some high) false)
  let last : (Option Int) := (Lang.mapped (List.getLast? v'6) (fun (v'7 : (Int × Int)) => v'7.1))
  let mut places : (List Int) := []
  let v'8 ← (Lang.entriesWithin (·.1) held (some low) (some high) true)
  for v'9 in v'8 do
    let formal_item : (Int × Int) := v'9
    let «at» : Int := formal_item.2
    let v'10 ← (i64 («at» - 3))
    let v'11 ← (Lang.nonzero v'10)
    let v'12 ← (i64 (Int.tdiv 6 v'11))
    let place : Int := v'12
    if (place == (-6)) then
      break
    places := (places ++ [place])
    pure ()
  let v'15 : (List Int) := places
  let v'14 : (Option Int) := last
  let v'13 ← (Lang.entriesWithin id keys (some low) none false)
  return (v'15, (v'14, (Lang.count v'13)))

def spanned.valid (input : (List Int) × Int × Int) : Bool := input.1.all (fun x0 => (i64 x0).isSome) && (i64 input.2.1).isSome && (i64 input.2.2).isSome

def spanned.inputs : List ((List Int) × Int × Int) := [([0], 0, 0), ([1], 1, 1)]

def spanned_never_stops : Prop := ∀ input : (List Int) × Int × Int, spanned.valid input = true → (spanned input).isSome = true

end Spanned
