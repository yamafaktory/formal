import Formal.Unicode

namespace Snaked

def Lang.size (text : List Char) : Nat := (text.map Char.utf8Size).sum

def Lang.afterBytes : List Char → Int → Option (List Char)
  | rest, 0 => some rest
  | [], _ => none
  | c :: rest, n =>
    if n < Int.ofNat c.utf8Size then none else afterBytes rest (n - Int.ofNat c.utf8Size)

def Lang.cutText (text : List Char) (a b : Int) : Option (List Char) := do
  if b < a then none
  let from_a ← afterBytes text a
  let from_b ← afterBytes text b
  some (from_a.take (from_a.length - from_b.length))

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

def Lang.isGood {α ε : Type} (r : Result α ε) : Bool := (good r).isSome

def Lang.isBad {α ε : Type} (r : Result α ε) : Bool := (bad r).isSome

def Lang.splitWhere (text : List Char) (f : Char → Bool) : List (List Char) :=
  text.foldr (init := [[]]) fun c parts =>
    if f c then [] :: parts else (c :: parts.headD []) :: parts.tail

def Lang.placed (text : List Char) : List (Int × Char) :=
  text.zipIdx.map fun (c, i) => (Int.ofNat (size (text.take i)), c)

def Lang.loopFrom {β : Type} (f : β → Option (ForInStep β)) (b : β) : Option β := do
  match ← f b with
  | .done b => some b
  | .yield b => loopFrom f b
partial_fixpoint

inductive Lang.Forever where
  | forever
instance : ForIn Option Lang.Forever Unit where
  forIn _ b f := Lang.loopFrom (f ()) b

def Lang.wroteAll : List (Unit → Option (Result Unit Unit × List Char)) →
    Option (Result Unit Unit × List Char)
  | [] => some (.ok (), [])
  | f :: fs => do
    let one ← f ()
    if isBad one.1 then
      return one
    let rest ← wroteAll fs
    return (rest.1, one.2 ++ rest.2)

def Lang.fullyWritten (held : Result Unit Unit × List Char) : Option (List Char) :=
  if isGood held.1 then some held.2 else none

structure AsSnaked (T : Type) where
  x0 : T
  deriving DecidableEq, Repr, Inhabited

def AsSnaked.fits {T : Type} (fitsT : T → Bool) (p : AsSnaked T) : Bool := (fitsT p.x0)

inductive Mode where
  | Boundary
  | Lower
  | Upper
  deriving DecidableEq, Repr, Inhabited

def lowered (input : (List Char) × (List Char)) : Option ((Lang.Result Unit Unit) × (List Char)) := do
  let text : List Char := input.1
  let mut f : List Char := input.2
  let mut letters : (List Char) := text
  for _ in Lang.Forever.forever do
    let v'11 : (List Char) := letters
    let v'12 : (Option Char) := (List.head? v'11)
    letters := (List.tail v'11)
    if (Option.isSome v'12) then
      let letter : Char := (Option.getD v'12 default)
      if ((letter == 'Σ') && (Option.isNone (List.head? letters))) then
        f := (f ++ ("ς".toList))
        pure ()
      else
        f := (f ++ (Formal.Unicode.toLower letter))
        pure ()
      pure ()
    else
      break
    pure ()
  return ((Lang.Result.ok ()), f)

def parted'1 (input : (List Char) × (List Char)) : Option ((Lang.Result Unit Unit) × (List Char)) := do
  let text : List Char := input.1
  let mut f : List Char := input.2
  let mut first : Bool := true
  for v'2 in (Lang.splitWhere text (fun (v'1 : Char) => (!(Formal.Unicode.isAlphanumeric v'1)))) do
    let word : (List Char) := v'2
    let mut letters : (List (Int × Char)) := (Lang.placed word)
    let mut start : Int := 0
    let mut mode : Mode := Mode.Boundary
    for _ in Lang.Forever.forever do
      let v'3 : (List (Int × Char)) := letters
      let v'4 : (Option (Int × Char)) := (List.head? v'3)
      letters := (List.tail v'3)
      if (Option.isSome v'4) then
        let «at» : Int := (Option.getD v'4 default).1
        let letter : Char := (Option.getD v'4 default).2
        let v'5 : (Option (Int × Char)) := (List.head? letters)
        if (Option.isSome v'5) then
          let next_at : Int := (Option.getD v'5 default).1
          let next : Char := (Option.getD v'5 default).2
          let v'7 : Mode ← if (Formal.Unicode.isLowercase letter) then
            pure Mode.Lower
          else
            let v'6 : Mode ← if (Formal.Unicode.isUppercase letter) then
              pure Mode.Upper
            else
              pure mode
            pure v'6
          let next_mode : Mode := v'7
          if ((next_mode == Mode.Lower) && (Formal.Unicode.isUppercase next)) then
            if (!first) then
              f := (f ++ ("_".toList))
              let v'8 : (Lang.Result Unit Unit) := (Lang.Result.ok () : Lang.Result Unit Unit)
              let v'9 : (Lang.Result Unit Unit) := v'8
              if (Lang.isBad v'9) then
                return ((Lang.Result.error (Option.getD (Lang.bad v'9) default)), f)
              pure ()
            let v'10 ← (Lang.cutText word start next_at)
            let v'13 ← lowered (v'10, f)
            f := v'13.2
            let v'14 : (Lang.Result Unit Unit) := v'13.1
            if (Lang.isBad v'14) then
              return ((Lang.Result.error (Option.getD (Lang.bad v'14) default)), f)
            first := false
            start := next_at
            mode := Mode.Boundary
            pure ()
          else
            if (((mode == Mode.Upper) && (Formal.Unicode.isUppercase letter)) && (Formal.Unicode.isLowercase next)) then
              if (!first) then
                f := (f ++ ("_".toList))
                let v'15 : (Lang.Result Unit Unit) := (Lang.Result.ok () : Lang.Result Unit Unit)
                let v'16 : (Lang.Result Unit Unit) := v'15
                if (Lang.isBad v'16) then
                  return ((Lang.Result.error (Option.getD (Lang.bad v'16) default)), f)
                pure ()
              else
                first := false
                pure ()
              let v'17 ← (Lang.cutText word start «at»)
              let v'18 ← lowered (v'17, f)
              f := v'18.2
              let v'19 : (Lang.Result Unit Unit) := v'18.1
              if (Lang.isBad v'19) then
                return ((Lang.Result.error (Option.getD (Lang.bad v'19) default)), f)
              start := «at»
              mode := Mode.Boundary
              pure ()
            else
              mode := next_mode
              pure ()
            pure ()
          pure ()
        else
          if (!first) then
            f := (f ++ ("_".toList))
            let v'20 : (Lang.Result Unit Unit) := (Lang.Result.ok () : Lang.Result Unit Unit)
            let v'21 : (Lang.Result Unit Unit) := v'20
            if (Lang.isBad v'21) then
              return ((Lang.Result.error (Option.getD (Lang.bad v'21) default)), f)
            pure ()
          else
            first := false
            pure ()
          let v'22 ← (Lang.cutText word start (Int.ofNat (Lang.size word)))
          let v'23 ← lowered (v'22, f)
          f := v'23.2
          let v'24 : (Lang.Result Unit Unit) := v'23.1
          if (Lang.isBad v'24) then
            return ((Lang.Result.error (Option.getD (Lang.bad v'24) default)), f)
          break
        pure ()
      else
        break
      pure ()
    pure ()
  return ((Lang.Result.ok ()), f)

def AsSnaked_fmt (input : (AsSnaked (List Char)) × (List Char)) : Option ((Lang.Result Unit Unit) × (List Char)) := do
  let self : AsSnaked (List Char) := input.1
  let mut f : List Char := input.2
  let v'25 ← parted'1 (self.x0, f)
  f := v'25.2
  return (v'25.1, f)

def str_to_snaked (input : List Char) : Option (List Char) := do
  let self : List Char := input
  let v'26 ← (Lang.wroteAll [(fun _ => AsSnaked_fmt (({ x0 := self } : (AsSnaked (List Char))), []))])
  let v'27 ← (Lang.fullyWritten v'26)
  return v'27

/-- code: code.rs snaked -/
def snaked (input : List Char) : Option (List Char) := do
  let text : List Char := input
  let v'28 ← str_to_snaked (text)
  let mut held : (List Char) := v'28
  let v'29 ← str_to_snaked (("XMLHttp ÉtéΣ".toList))
  held := (held ++ v'29)
  return held

def snaked.inputs : List (List Char) := [[], ['a', '1'], ("XMLHttp ÉtéΣ".toList), (("XMLHttp ÉtéΣ".toList) ++ ['a', '1'])]

def snaked_never_stops : Prop := ∀ input : List Char, (snaked input).isSome = true

end Snaked
