namespace Port

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.good {α ε : Type} : Result α ε → Option α
  | .ok x => some x
  | .error _ => none

def Lang.bad {α ε : Type} : Result α ε → Option ε
  | .ok _ => none
  | .error x => some x

def Lang.isBad {α ε : Type} (r : Result α ε) : Bool := (bad r).isSome

def Lang.dropAroundWhere (s : List Char) (f : Char → Bool) : List Char :=
  ((s.dropWhile f).reverse.dropWhile f).reverse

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

/-- code: code.rs port -/
def port (input : List Char) : Option (Lang.Result Int Unit) := do
  let text : List Char := input
  let held : (List Char) := (Lang.dropAroundWhere text (fun (v'1 : Char) => ((v'1 == '<') || (v'1 == '>'))))
  let v'2 : (Lang.Result Int Unit) := (Lang.parsed 0 65535 held)
  if (Lang.isBad v'2) then
    return (Lang.Result.error (Option.getD (Lang.bad v'2) default))
  let found : Int := (Option.getD (Lang.good v'2) default)
  return (Lang.Result.ok found)

def port.inputs : List (List Char) := [[], ['a', '1'], ("7".toList), (("7".toList) ++ ['a', '1']), ("+12".toList), (("+12".toList) ++ ['a', '1']), ("-3".toList), (("-3".toList) ++ ['a', '1']), ("300".toList), (("300".toList) ++ ['a', '1'])]

def port_never_stops : Prop := ∀ input : List Char, (port input).isSome = true

end Port
