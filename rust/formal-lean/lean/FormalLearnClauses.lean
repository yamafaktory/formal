import FormalLearnLang

namespace FormalLearn
open FormalFinite

def pack {σ : Type} (states : Array σ) (f : σ → Bool) : Nat := Id.run do
  let mut out := 0
  let mut part := 0
  let mut shift := 0
  let mut n := 0
  for s in states do
    if f s then part := part ||| (1 <<< n)
    n := n + 1
    if n == 256 then
      out := out ||| (part <<< shift)
      shift := shift + 256
      part := 0
      n := 0
  return out ||| (part <<< shift)

def count (bits width : Nat) : Nat := Id.run do
  let mut total := 0
  let mut rest := bits
  for _ in [0 : width / 64 + 1] do
    let mut x : UInt64 := UInt64.ofNat (rest % 18446744073709551616)
    let m1 : UInt64 := 0x5555555555555555
    let m2 : UInt64 := 0x3333333333333333
    let m4 : UInt64 := 0x0f0f0f0f0f0f0f0f
    let h : UInt64 := 0x0101010101010101
    x := x - ((x >>> 1) &&& m1)
    x := (x &&& m2) + ((x >>> 2) &&& m2)
    x := (x + (x >>> 4)) &&& m4
    total := total + ((x * h) >>> 56).toNat
    rest := rest >>> 64
  return total

def sample {σ : Type} (all : Array σ) (most : Nat) : Array σ :=
  let n := all.size
  if n ≤ most then all else (Array.range most).filterMap fun i => all[(i * 7919 + 13) % n]?

abbrev Clause := List (Nat × Bool)

def table [Bound] {σ : Type} (lang : Lang σ) (states : Array σ) : Array (Array Nat) := Id.run do
  let tuples := lang.shapes.map (·.tuples bound)
  let mut memo : Std.HashMap String Nat := ∅
  let mut out := #[]
  for a in lang.atoms do
    let mut row := #[]
    for t in tuples[a.shape]! do
      let key := a.ground t
      match memo.get? key with
      | some b => row := row.push b
      | none =>
        let b := pack states fun s => a.eval s t
        memo := memo.insert key b
        row := row.push b
    out := out.push row
  return out

def truth (full : Nat) (tab : Array (Array Nat)) (c : Clause) : Nat :=
  let width := match c with | (i, _) :: _ => (tab.getD i #[]).size | [] => 0
  (List.range width).foldl (fun acc t =>
    if acc == 0 then 0 else
    acc &&& c.foldl (fun o (i, p) =>
      let b := (tab.getD i #[]).getD t 0
      o ||| (if p then b else full ^^^ b)) 0) full

abbrev Names := Std.HashMap (Nat × String) Nat

def Lang.names {σ : Type} (lang : Lang σ) : Names :=
  lang.atoms.zipIdx.foldl (fun m (a, i) =>
    m.insert (a.shape, a.ground (Array.range ((lang.shapes[a.shape]!).vars))) i) ∅

def Lang.renamed {σ : Type} (lang : Lang σ) (names : Names) (atoms : Array (Atom σ)) (to : Nat)
    (image : Array Nat) (c : Clause) : Option Clause :=
  let moved := c.filterMap fun (i, p) =>
    (names.get? (to, atoms[i]!.ground image)).map fun j => (j, p)
  if moved.length == c.length then some moved else none

def same (c d : Clause) : Bool := c.length == d.length && c.all d.contains

def Lang.mirrors {σ : Type} (lang : Lang σ) (cs : Array Clause) (chosen : List Nat) : List Nat :=
  let names := lang.names
  let atoms := lang.atoms.toArray
  chosen.foldl (fun out i =>
    match cs.getD i [] with
    | [] => out
    | (a, p) :: rest =>
      let at_ := atoms[a]!.shape
      let images := (lang.shapes[at_]!).blocks.foldl (fun acc (start, n, _) =>
        acc.flatMap fun t => (pick n n false).map fun u => t ++ u.map (start + ·)) [#[]]
      images.foldl (fun out image =>
        match lang.renamed names atoms at_ image ((a, p) :: rest) with
        | none => out
        | some c => match cs.findIdx? (same c) with
          | some j => if out.contains j then out else out ++ [j]
          | none => out) out) chosen

/-- The clauses of `cs` that say what clause `i` says when two of its variables are equal. -/
def Lang.merged {σ : Type} (lang : Lang σ) (names : Names) (atoms : Array (Atom σ))
    (cs : Array Clause) (i : Nat) : List Nat :=
  match cs.getD i [] with
  | [] => []
  | (a, p) :: rest =>
    let own := lang.shapes[atoms[a]!.shape]!
    lang.shapes.toList.zipIdx.flatMap fun (small, to) =>
      let pairs := own.counts.toList.zip small.counts.toList
      if own.vars != small.vars + 1 || pairs.any (fun (n, k) => n < k) then [] else
      let images := (own.blocks.zip small.blocks).foldl (fun acc ((_, n, _), (start, k, _)) =>
        let onto := (FormalLearn.tuples k n).filter fun t => (List.range k).all t.contains
        acc.flatMap fun t => onto.map fun u => t ++ u.map (start + ·)) [#[]]
      images.filterMap fun image => do
        let moved ← lang.renamed names atoms to image ((a, p) :: rest)
        guard (!moved.any fun (a, p) => moved.contains (a, !p))
        cs.findIdx? fun d => !d.isEmpty && d.all moved.contains

/-- How many pairs of a partial clause and a literal the learner tries for one length. -/
def pairs : Nat := 300000

def clauses [Bound] {σ : Type} (lang : Lang σ) (reached : Array σ) (longest : Nat)
    (most : Nat := pairs) : Array Clause := Id.run do
  let atoms := lang.atoms.toArray
  let tab := table lang reached
  let wide := reached.size
  let names := lang.names
  let mut found : Array Clause := #[]
  let mut known : Array (Array Clause) := lang.shapes.map fun _ => #[]
  for (h, at_) in lang.shapes.toList.zipIdx do
    let width := (h.tuples bound).size
    if width == 0 then continue
    let full := 2 ^ (wide * width) - 1
    let own := (Array.range atoms.size).filter fun i => atoms[i]!.shape == at_
    let lits : Array (Nat × Bool × Nat) := own.flatMap fun i =>
      let b := (tab.getD i #[]).foldr (fun part acc => (acc <<< wide) ||| part) 0
      #[(i, true, b), (i, false, full ^^^ b)]
    let mut level : Array (Clause × Nat × Nat) := #[([], 0, 0)]
    for _ in [0:longest] do
      let mut next : Array (Clause × Nat × Nat) := #[]
      for (c, from_, b) in level do
        for x in [from_:lits.size] do
          let (i, p, bx) := lits[x]!
          if c.any (·.1 == i) then continue
          let u := b ||| bx
          if u == b then continue
          let c' := c ++ [(i, p)]
          if u != full then
            if next.size * lits.size ≤ most then next := next.push (c', x + 1, u)
          else
            let used := (c'.flatMap fun (i, _) => atoms[i]!.args.toList).eraseDups
            if used.length == h.vars && !known[at_]!.any (fun d => d.all c'.contains) then
              found := found.push c'
              for (big, to) in lang.shapes.toList.zipIdx do
                if to < at_ then continue
                for image in h.images big do
                  if let some moved := lang.renamed names atoms to image c' then
                    known := known.modify to (·.push moved)
      level := next
      if level.size * lits.size > most then break
  return found

def blocking [Bound] {σ : Type} (lang : Lang σ) (states : Array σ) (cs : Array Clause) :
    Array Clause :=
  let full := 2 ^ states.size - 1
  let tab := table lang states
  cs.filter fun c => truth full tab c != full

end FormalLearn
