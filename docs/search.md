# How formal searches for a counterexample

`LeanSpec::search` builds one file that searches each property for a counterexample
with Plausible, one property per line, and reads Lean's answer on that line. The file
defines a `Testable` instance for `∀ x ∈ l`, and draws half of the values of each type
the spec lists `<Type>.samples` for from that list. formal runs it when the session
opens and caches each answer Lean gave. A refuted property stays work. `#formal_searchable`, in
`formal-core/lean/FormalSearch.lean`, gives the search what lets Lean test a property. It runs in
each search file, whose two imports a warm Lean holds.
- It makes a generator for each type the specs define, and keeps a generator the spec writes. For a
  type with parameters, `binders` takes the class of each parameter that is a type, so one
  definition draws `Tree Nat` and `Tree Bool`. `grow` bounds the depth of a type that recurses, also through a list, an
  option, a mutual type or a function. It allows fewer levels when a function multiplies the values.
  A type with three or more lists inside each other draws from a smaller size, because the lengths
  multiply.
- `FormalRefute.Keys` lists the arguments at which a drawn function differs: 0 to 3 and the first 8
  larger numerals of the spec. Each other argument gets one shared answer, so the search misses a
  property that fails only between two of those. A printed function shows its value at those
  arguments and ends in `…`, because a generator of the spec may draw another kind of function.
- It decides each condition the specs define by its body, and keeps an instance the spec writes. A
  condition may take a predicate, when Lean can decide that one (`withHeld`), and may compare values
  of a type parameter (`withEach`). `decideByCalls`
  decides a condition that calls itself: `<name>.formal_calls` unfolds one call at a
  time, so it ends where the definition ends. It is `unsafe`, because Lean does not see that it ends.
  It serves the search alone, where nothing it says becomes a proof.
  `counted` stops a search after 2,000,000 calls or at a depth of 2,000. The calls add up over all
  the decisions of one search, because a condition can loop over another one. Then `#formal_counted`, on the
  line above each search, drops what that search printed and says why.
- An instance that the spec writes wins, also when it needs a class that formal does not assume
  (`lacks`).
- `nesting` counts the lists that sit in each other, also behind the parameters of a type
  (`Lists.above`). A recursive type draws a field from a smaller size only when a generator formal
  made hides a list there (`hidesList`), because the numbers in that field shrink with it.
- `decideMatch` decides a `match` that a property or a condition holds. `compare` gives `DecidableEq`
  to a type that holds a list of itself, which Lean does not derive.
- `tests/fixtures/search/` holds a false property, named `_wrong`, and a true one for each kind.

It declares `<Type>.samples` as a generator right after the type's own, so that a type that holds
the sampled one draws them too. All searches share one Lean run, and Lean prints nothing when it
dies or when its time ends. So `searched` then runs each search in a file of its own on the lanes.
Those runs share the time of one check: each gets its part of what is left, and at least a sixth of
the limit. More than six slow properties for each lane still cost the later ones their answer. A
property alone in its file gets no such run. Beside them, on one more lane, `searched` runs the
whole file on `LeanSpec::bare`, without this command, because the command itself can take the time.
Each property keeps the reason of its own run. `#formal_direct` skips the weak search of a property
that also reaches the function through another definition, because the mutant replaces it only in
the property itself. `SEARCH_HELPERS` decides `∃ z, s = a ++ z ∧ …`, `∃ x z, s = x ++ a ++ z ∧ …`
and `∀ t, b ≠ a :: t`, with proofs. `formal-core/lean/Bounds.lean` decides a quantifier over a range of
`Int` or `Nat`, such as `∃ i, low ≤ i ∧ i ≤ high ∧ …` and `∀ i, low ≤ i → i < high → …`, also inside
another one. The bounds can stand anywhere in the conjunction or among the conditions, and nothing caps
the numbers between them. A walk gets the same file when a property holds a quantifier and a
comparison (`Machine::ranged`). It walks those properties last, because a wide range can take all the
time, and the others then keep their answers. `formal-lean/tests/spec.rs`
requires a search of each property in `spec/`. `read_search` counts only Plausible's own wording as "nothing found". Any other text on
the line is `Answer::Untested`. That, a run at its time limit and a Lean that died reach
`Session::unsearched` with a `NoAnswer`. Such a run is not tried again for an hour under the same
`LEAN_TIMEOUT`. That holds for the goals a failed proof leaves too, but nothing says that their
search was lost.

`formal check` also searches the goals a failed proof leaves. Lean's text of a goal drops the types
of its coercions and numerals, so `LeanSpec::typed_goals` runs the proof again with both printed.
`formal_core::goals` reads the goals from that `unsolved goals` error and binds each hypothesis in
front of the goal. `LeanSpec::goal_search` searches them all in one file, with `autoImplicit` off,
so a name the proof defines makes the line fail rather than become a variable. A goal that Plausible refutes becomes a
`DeadEnd` on `Session::dead_ends`, and `formal check` prints it in place of the hint. A goal whose
text the screen flags is not searched.
