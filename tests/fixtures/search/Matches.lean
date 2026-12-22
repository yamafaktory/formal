namespace Matches

inductive Rose where
  | leaf
  | mk (n : Nat) (kids : List Rose)

def Rose.flip : Rose → Rose
  | .leaf => .leaf
  | .mk n kids => .mk n kids.reverse

inductive Shape where
  | dot
  | line (n : Nat)

def right : Prop := ∀ r : Rose, r.flip.flip = r
def flip_wrong : Prop := ∀ r : Rose, r.flip = r
def two_wrong : Prop := ∀ (a : Shape) (b : Option Nat), match a, b with
  | .line n, some m => n + m < 4
  | .line n, none => n < 90
  | _, _ => True
def fine : Prop := ∀ a : Shape, match a with | .line n => 0 ≤ n | .dot => True
def list_wrong : Prop := ∀ l : List Nat, match l with | a :: b :: _ => a ≤ b | _ => True

end Matches
