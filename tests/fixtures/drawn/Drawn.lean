namespace Drawn

structure Point where
  x : Int
  y : Int
  z : Nat

inductive Color where
  | red
  | green
  | blue
  | black
  | white

inductive Shape where
  | none
  | circle (center : Point) (radius : Nat)
  | line (color : Color) (a b : Int)

structure Config where
  size : Int := 8
  low : Option Int
  high : Option Int
  names : List String
  color : Color

inductive Expr where
  | var (name : String)
  | num (n : Int)
  | neg (e : Expr)
  | add (l r : Expr)

inductive Stmt where
  | skip
  | set (name : String) (e : Expr)
  | seq (a b : Stmt)

inductive Scope (α : Type) where
  | empty
  | bind (key : Int) (value : α) (rest : Scope α)

mutual
inductive Node where
  | leaf (n : Int)
  | more (items : Items)
inductive Items where
  | done
  | next (head : Node) (weight : Int)
end

inductive Tree where
  | tip
  | branch (n : Int) (children : List Tree)

structure Vec (n : Nat) where
  first : Int
  last : Int

/-- code: drawn.rs int -/
def int (_ : Int) : Int := 0

def int.inputs : List Int := []

/-- code: drawn.rs text -/
def text (_ : String × Char) : Int := 0

def text.inputs : List (String × Char) := []

/-- code: drawn.rs flags -/
def flags (_ : Bool × Option Int) : Int := 0

def flags.inputs : List (Bool × Option Int) := []

/-- code: drawn.rs nested -/
def nested (_ : List (List Int)) : Int := 0

def nested.inputs : List (List (List Int)) := []

/-- code: drawn.rs point -/
def point (_ : Point) : Int := 0

def point.inputs : List (Point) := []

/-- code: drawn.rs shape -/
def shape (_ : Shape) : Int := 0

def shape.inputs : List (Shape) := []

/-- code: drawn.rs config -/
def config (_ : Config) : Int := 0

def config.inputs : List (Config) := []

/-- code: drawn.rs expr -/
def expr (_ : Expr) : Int := 0

def expr.inputs : List (Expr) := []

/-- code: drawn.rs stmt -/
def stmt (_ : Stmt) : Int := 0

def stmt.inputs : List (Stmt) := []

/-- code: drawn.rs scope -/
def scope (_ : Scope Int) : Int := 0

def scope.inputs : List (Scope Int) := []

/-- code: drawn.rs node -/
def node (_ : Node) : Int := 0

def node.inputs : List (Node) := []

/-- code: drawn.rs tree -/
def tree (_ : Tree) : Int := 0

def tree.inputs : List (Tree) := []

/-- code: drawn.rs vec -/
def vec (_ : Vec 2) : Int := 0

def vec.inputs : List (Vec 2) := []

/-- code: drawn.rs real -/
def real (_ : Float) : Int := 0

def real.inputs : List (Float) := []

/-- code: drawn.rs small -/
def small (_ : Int × Int) : Int := 0

def small.valid (pair : Int × Int) : Bool := 0 ≤ pair.1 && pair.1 < 40 && pair.2 ≠ 0

def small.inputs : List (Int × Int) := []

def one : Prop := (0 : Nat) = 0

end Drawn
