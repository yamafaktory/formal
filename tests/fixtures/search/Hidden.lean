namespace Hidden

structure Rows (α : Type) where
  items : List α

structure Table where
  rows : Rows (Rows (Rows (List Nat)))

structure Sheet where
  rows : Rows (List (List Nat))

structure Entry (α : Type) where
  name : String
  items : List α

inductive Node where
  | file (size : Nat)
  | dir (es : List (Entry Node)) (more : Option (Entry Node))
  | both (a b : Entry Node)

def Node.wide : Node → Nat
  | .file _ => 0
  | .dir es _ => es.length
  | .both .. => 2

inductive Chain where
  | stop
  | go (x : Nat ⊕ Chain)

def Chain.under (b : Nat) : Chain → Bool
  | .go (.inl n) => n < b
  | _ => true

structure Turn (α : Type) where
  next : α
  turn : Nat

inductive Game (α : Type) where
  | start (a : α)
  | play (t : Turn (Game α))

def Game.turn {α : Type} : Game α → Nat
  | .start _ => 0
  | .play t => t.turn

structure Config where
  limit : Nat

def Config.samples : List Nat := [1, 2, 3]

structure Box (α : Type) where
  val : α

structure Req where
  path : Nat
  body : Nat

structure Server where
  box : Box Req

def Box.samples : List (Box Req) := [⟨⟨7123, 8456⟩⟩]

def table_right : Prop := ∀ t : Table, t.rows.items.length < 1000
def sheet_wrong : Prop := ∀ s : Sheet, s.rows.items.length < 6
def node_right : Prop := ∀ n : Node, n.wide < 100000
def node_wrong : Prop := ∀ n : Node, n.wide < 2
def chain_wrong : Prop := ∀ c : Chain, c.under 30 = true
def turn_wrong : Prop := ∀ g : Game Nat, g.turn < 15
def list_wrong : Prop := ∀ l : List Nat, l.length < 12 ∨ ∃ a ∈ l, a ≤ 3
def box_wrong : Prop := ∀ b : Box Req, b.val.path + b.val.body ≠ 15000 + 579
def server_wrong : Prop := ∀ s : Server, s.box.val.path + s.box.val.body ≠ 15000 + 579

end Hidden
