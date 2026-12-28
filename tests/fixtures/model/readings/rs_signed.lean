namespace Signed

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.good {α ε : Type} : Result α ε → Option α
  | .ok x => some x
  | .error _ => none

def Lang.firstHeld {α β : Type} (xs : List α) (f : α → Option β) : Option β := xs.findSome? f

def Lang.splitFrom (part : List Char) : Nat → List Char → List Char → List (List Char)
  | 0, held, rest => [held.reverse ++ rest]
  | _, held, [] => [held.reverse]
  | fuel + 1, held, c :: rest =>
    if part.isPrefixOf (c :: rest) then
      held.reverse :: splitFrom part fuel [] ((c :: rest).drop part.length)
    else splitFrom part fuel (c :: held) rest

def Lang.splitAt (text part : List Char) : List (List Char) :=
  if part.isEmpty then [] :: text.map ([·]) ++ [[]] else splitFrom part text.length [] text

def Lang.splitAtChar (text : List Char) (c : Char) : List (List Char) := splitAt text [c]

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

def signed.run (input : List Char) : Option (Option Int) := do
  let text : List Char := input
  return (Lang.firstHeld (Lang.splitAtChar text ',') (fun (v'1 : (List Char)) => (Lang.good (Lang.parsed (-128) 127 v'1))))

/-- code: code.rs signed -/
def signed (input : List Char) : List (Option Int) := (signed.run input).toList

def signed.inputs : List (List Char) := [[], ['a', '1'], ("7".toList), (("7".toList) ++ ['a', '1']), ("+12".toList), (("+12".toList) ++ ['a', '1']), ("-3".toList), (("-3".toList) ++ ['a', '1']), ("300".toList), (("300".toList) ++ ['a', '1'])]

def signed_never_stops : Prop := ∀ input : List Char, (signed.run input).isSome = true

end Signed
