namespace ToneFmt

def Int.samples : List Int := [0, 1, -1, 2, 255, -2147483648, 2147483647, 9, 8, 10, 20, 19, 21]

def Lang.decimal (n : Int) : List Char := (toString n).toList

inductive Lang.Result (α ε : Type) where
  | ok (x0 : α)
  | error (x0 : ε)
  deriving DecidableEq, Repr, Inhabited

def Lang.pushed (text : List Char) (c : Char) : List Char := text ++ [c]

def i32 (n : Int) : Option Int := if (-2147483648) ≤ n ∧ n ≤ 2147483647 then some n else none

def u8 (n : Int) : Option Int := if 0 ≤ n ∧ n ≤ 255 then some n else none

inductive Tone where
  | Low (x0 : Int)
  | High («by» : Int)
  | Off
  deriving DecidableEq, Repr, Inhabited

def Tone.isLow : Tone → Bool
  | .Low _ => true
  | _ => false

def Tone.getLow : Tone → Int
  | .Low x0 => (x0)
  | _ => default

def Tone.isHigh : Tone → Bool
  | .High _ => true
  | _ => false

def Tone.getHigh : Tone → Int
  | .High x0 => (x0)
  | _ => default

def Tone.fits : Tone → Bool
  | .Low y0 => (u8 y0).isSome
  | .High y0 => (i32 y0).isSome
  | .Off  => true

/-- code: code.rs Tone.fmt -/
def Tone_fmt (input : Tone × (List Char)) : Option ((Lang.Result Unit Unit) × (List Char)) := do
  let self : Tone := input.1
  let mut f : List Char := input.2
  let v'1 ← if ((Tone.isLow self)) then
    let n : Int := (Tone.getLow self)
    let v'2 : Bool ← if (((decide (n ≥ 0)) && (decide (n ≤ 9))) || (n == 20)) then
      pure true
    else
      pure false
    pure v'2
  else
    pure false
  if v'1 then
    let n : Int := (Tone.getLow self)
    f := (f ++ (("low ".toList) ++ (Lang.decimal n)))
    pure ()
  else
    if ((Tone.isLow self)) then
      let n : Int := (Tone.getLow self)
      f := (f ++ ((Lang.decimal n) ++ ("!".toList)) ++ ("\n".toList))
      pure ()
    else
      if ((Tone.isHigh self)) then
        let «by» : Int := (Tone.getHigh self)
        let v'3 : (List Char) := f
        let v'4 : (List Char) := ("high".toList)
        let v'5 : (List Char) := v'3
        f := (List.append v'5 v'4)
        let v'6 : (List Char) := f
        let v'7 : Char := ' '
        let v'8 : (List Char) := v'6
        f := (Lang.pushed v'8 v'7)
        f := (f ++ (Lang.decimal «by»))
        pure ()
      else
        return ((Lang.Result.ok ()), f)
      pure ()
    pure ()
  let v'9 : (List Char) := f
  let v'10 : (List Char) := (".".toList)
  let v'11 : (List Char) := v'9
  f := (List.append v'11 v'10)
  return ((Lang.Result.ok () : Lang.Result Unit Unit), f)

def Tone_fmt.valid (input : Tone × (List Char)) : Bool := (Tone.fits input.1)

def Tone_fmt.inputs : List (Tone × (List Char)) := [((Tone.Low (0)), []), ((Tone.High (1)), ['a', '1']), ((Tone.High (1)), ("high".toList)), ((Tone.High (1)), (("high".toList) ++ ['a', '1'])), ((Tone.High (1)), (".".toList)), ((Tone.High (1)), ((".".toList) ++ ['a', '1']))]

def Tone_fmt_never_stops : Prop := ∀ input : Tone × (List Char), Tone_fmt.valid input = true → (Tone_fmt input).isSome = true

end ToneFmt
