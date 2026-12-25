# Search

Specs that hold the counterexample search to each kind of type and condition a spec can define. The
search must refute each property whose name ends in `_wrong`, and must answer for each other one
without refuting it. `formal-lean/tests/lean/search.rs` checks that.

| File | What the search needs there |
|---|---|
| `Recursive.lean` | to decide a condition that calls itself |
| `Parameters.lean` | to draw a type at each of its parameters |
| `Matches.lean` | to decide a `match`, and equality on a type that lists itself |
| `Bounded.lean` | to try each number between two bounds, also inside the body of another quantifier |
| `Instances.lean` | to keep each instance the spec writes |
| `Hidden.lean` | to end when a type hides lists behind a parameter, and to draw large numbers there |
