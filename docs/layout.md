# How the source files are laid out

## Rules

- A large topic gets a folder with one file for each part of it, such as `formal-core/src/lean_spec/`.
- Its `mod.rs` holds the main type and names what other crates use.
- The first line of each new file says what the file is about.
- The unit tests of a file sit at its end. `testing.rs` holds what the tests of several files share.
- A large test suite in `tests/` is a folder too. Its `main.rs` holds what several files share, and each other file
  holds the tests of one topic.
- An item is visible only as far as another file needs it.

## Where they come from

The table counts the Rust files of three projects that many people maintain, and ours. The sizes are in KB. The commits are
from 2026-12-24.

| Project | Files | Half are below | 90% are below |
|---|---|---|---|
| [uv](https://github.com/astral-sh/uv/tree/26bb5c78b06c) | 791 | 7.7 | 56.9 |
| [rust-analyzer](https://github.com/rust-lang/rust-analyzer/tree/ccf1f4271bd2) | 1,521 | 3.2 | 31.0 |
| [ripgrep](https://github.com/BurntSushi/ripgrep/tree/496a9db8afad) | 105 | 6.5 | 46.6 |
| **formal** before the split (3.25.2) | 61 | 11.5 | 70.5 |
| **formal** after it | 169 | 8.1 | 26.2 |

- We take over the small files. Our largest file went from 403 KB to 47 KB.
- rust-analyzer writes the module declarations before the imports, as its
  [style guide](https://github.com/rust-lang/rust-analyzer/blob/ccf1f4271bd2/docs/book/src/contributing/style.md) asks. We do the same in new files.
- rust-analyzer mostly puts `name.rs` beside the folder `name/`. We use `name/mod.rs`, so that a topic sits in one place.
