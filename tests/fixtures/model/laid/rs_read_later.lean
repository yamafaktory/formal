namespace ReadLater

def Int.samples : List Int := [0, 1, -1, 2, -9223372036854775808, 9223372036854775807, 3, 4]

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.good {α ε : Type} : Result α ε → Option α
  | .ok x => some x
  | .error _ => none

def Lang.goodOr {α ε : Type} (r : Result α ε) (x : α) : α := (good r).getD x

def Lang.digitsOf (s : List Char) : Option Int :=
  if s.isEmpty || s.any (fun c => c < '0' || '9' < c) then none
  else some (Int.ofNat (s.foldl (fun n c => n * 10 + (c.toNat - 48)) 0))

def Lang.parsed (low high : Int) (s : List Char) : Lang.Result Int Unit :=
  let read := match s with
    | '+' :: rest => digitsOf rest
    | '-' :: rest => if low < 0 then (digitsOf rest).map (fun n => -n) else none
    | _ => digitsOf s
  match read with
  | some n => if low ≤ n ∧ n ≤ high then .ok n else .error ()
  | none => .error ()

def Lang.fitting (low high n : Int) : Lang.Result Int Unit :=
  if low ≤ n ∧ n ≤ high then .ok n else .error ()

def i64 (n : Int) : Option Int := if (-9223372036854775808) ≤ n ∧ n ≤ 9223372036854775807 then some n else none

/-- code: code.rs read_later -/
def read_later (input : (List Char) × Int) : Option ((Option Int) × Int) := do
  let text : List Char := input.1
  let n : Int := input.2
  let read : (Option Int) := (Lang.good (Lang.parsed 0 65535 text))
  let small : Int := (Lang.goodOr (Lang.fitting 0 255 n) 3)
  return (read, small)

def read_later.valid (input : (List Char) × Int) : Bool := (i64 input.2).isSome

def read_later.inputs : List ((List Char) × Int) := [([], 0), (['a', '1'], 1), (("7".toList), 1), ((("7".toList) ++ ['a', '1']), 1), (("+12".toList), 1), ((("+12".toList) ++ ['a', '1']), 1), (("-3".toList), 1), ((("-3".toList) ++ ['a', '1']), 1), (("300".toList), 1), ((("300".toList) ++ ['a', '1']), 1)]

def read_later_never_stops : Prop := ∀ input : (List Char) × Int, read_later.valid input = true → (read_later input).isSome = true

end ReadLater
