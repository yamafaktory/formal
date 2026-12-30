namespace LaidOn

def Int.samples : List Int := [0, 1, -1, 2, 255, 100, 99, 101]

def Lang.nonzero (n : Int) : Option Int := if n = 0 then none else some n

def Lang.decimal (n : Int) : List Char := (toString n).toList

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

def Lang.orBad {α ε : Type} (x : Option α) (e : ε) : Result α ε :=
  match x with
  | some x => .ok x
  | none => .error e

def Lang.orBadElse {α ε : Type} (x : Option α) (f : Unit → ε) : Result α ε :=
  match x with
  | some x => .ok x
  | none => .error (f ())

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

structure Bench where
  rows : List (List Int)
  top : Option Int
  deriving DecidableEq, Repr, Inhabited

def Bench.fits (p : Bench) : Bool := p.rows.all (fun x0 => x0.all (fun x1 => (u8 x1).isSome)) && p.top.all (fun x0 => (u8 x0).isSome)

def Bench_lay (input : Bench × Int) : Option ((Lang.Result Unit (List Char)) × Bench) := do
  let mut self : Bench := input.1
  let n : Int := input.2
  let v'1 : Int := n
  let v'2 : (List (List Int)) := self.rows
  let v'3 : (Option (List Int)) := (List.getLast? v'2)
  let v'4 : (Lang.Result (List Int) (List Char)) := (Lang.orBadElse v'3 (fun (_ : Unit) => (("no row for ".toList) ++ (Lang.decimal n))))
  if (Lang.isBad v'4) then
    return ((Lang.Result.error (Option.getD (Lang.bad v'4) default)), self)
  let v'5 : (List Int) := (Option.getD (Lang.good v'4) default)
  self := { self with rows := (List.set self.rows (Int.toNat ((Int.ofNat (List.length v'2)) - 1)) (v'5 ++ [v'1])) }
  let v'6 ← (Lang.nonzero n)
  let v'7 ← (u8 (Int.tdiv 100 v'6))
  let v'8 : (Option Int) := self.top
  let v'9 : (Lang.Result Int (List Char)) := (Lang.orBad v'8 ("no top".toList))
  if (Lang.isBad v'9) then
    return ((Lang.Result.error (Option.getD (Lang.bad v'9) default)), self)
  let v'10 : Int := (Option.getD (Lang.good v'9) default)
  self := { self with top := (some v'7) }
  return ((Lang.Result.ok ()), self)

/-- code: code.rs laid_on -/
def laid_on (input : (List (List Int)) × (Option Int) × Int) : Option ((Lang.Result Unit (List Char)) × (List (List Int)) × (Option Int)) := do
  let rows : List (List Int) := input.1
  let top : Option Int := input.2.1
  let n : Int := input.2.2
  let mut bench : Bench := ({ rows := rows, top := top } : Bench)
  let v'11 ← Bench_lay (bench, n)
  bench := v'11.2
  let done : (Lang.Result Unit (List Char)) := v'11.1
  return (done, bench.rows, bench.top)

def laid_on.valid (input : (List (List Int)) × (Option Int) × Int) : Bool := input.1.all (fun x0 => x0.all (fun x1 => (u8 x1).isSome)) && input.2.1.all (fun x0 => (u8 x0).isSome) && (u8 input.2.2).isSome

def laid_on.inputs : List ((List (List Int)) × (Option Int) × Int) := [([[0]], some 0, 0), ([[1]], some 1, 1)]

def laid_on_never_stops : Prop := ∀ input : (List (List Int)) × (Option Int) × Int, laid_on.valid input = true → (laid_on input).isSome = true

end LaidOn
