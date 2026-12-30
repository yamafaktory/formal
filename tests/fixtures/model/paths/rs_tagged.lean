namespace Tagged

def Int.samples : List Int := [0, 1, -1, 2, 255, 500, 499, 501, 3, 7, 6, 8]

def Lang.mappedOr {α β : Type} (x : Option α) (y : β) (f : α → β) : β := (x.map f).getD y

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

def u8.wrap (n : Int) : Int := (n - 0) % 2 ^ 8 + 0

structure Tagged (T : Type) (F : Type) where
  held : T
  more : Option F
  kind : Unit
  deriving DecidableEq, Repr, Inhabited

def Tagged.fits {T : Type} (fitsT : T → Bool) {F : Type} (fitsF : F → Bool) (p : Tagged T F) : Bool := (fitsT p.held) && p.more.all (fun x0 => (fitsF x0))

def read (input : Tagged Int Int) : Option Int := do
  let held : Tagged Int Int := input
  let v'2 ← (u8 ((Int.tdiv held.held 2) + (Lang.mappedOr held.more 1 (fun (v'1 : Int) => (u8.wrap (Int.tmod v'1 7))))))
  return v'2

/-- code: code.rs tagged -/
def tagged (input : Int) : Option Int := do
  let n : Int := input
  let v'3 ← read (({ held := n, more := (some 500), kind := () } : (Tagged Int Int)))
  return v'3

def tagged.valid (input : Int) : Bool := (u8 input).isSome

def tagged.inputs : List Int := [0, 1]

def tagged_never_stops : Prop := ∀ input : Int, tagged.valid input = true → (tagged input).isSome = true

end Tagged
