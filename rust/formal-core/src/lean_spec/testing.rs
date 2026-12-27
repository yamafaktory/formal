//! What the tests of the specs share.

use std::{
    fs,
    path::PathBuf,
};

use tempfile::TempDir;

use super::{
    LeanSpec,
    compare::Compared,
};
use crate::specs::SpecError;

pub(super) const DEMO: &str = include_str!("../../../../tests/fixtures/lean_spec/Demo.lean");

pub(super) fn parse(text: &str) -> Result<LeanSpec, SpecError> {
    LeanSpec::parse(&PathBuf::from("/specs/Demo.lean"), text)
}

pub(super) fn with(extra: &str) -> Result<LeanSpec, SpecError> {
    parse(&DEMO.replace("end Demo", &format!("{extra}\n\nend Demo")))
}

pub(super) fn demo() -> LeanSpec {
    parse(DEMO).expect("the demo spec parses")
}

pub(super) fn ranged(text: &str, printed: &[&str]) -> LeanSpec {
    let mut spec = parse(text).expect("it parses");
    spec.add_ranges("", printed);
    spec
}

pub(super) const COMPARED: &str = "/-- Doubles.\n\n  code: src/double.rs double\n-/\ndef twice (n : Nat) : Nat := n + n\n\ndef twice.inputs : List Nat := [0, 1, 2]";

pub(super) fn in_directory(dir: &TempDir, spec: &str, files: &[(&str, &str)]) -> LeanSpec {
    for (name, text) in files {
        let path = dir.path().join(name);
        fs::create_dir_all(path.parent().expect("a file has a directory")).expect("created");
        fs::write(path, text).expect("written");
    }
    let path = dir.path().join("specs/Small.lean");
    fs::create_dir_all(path.parent().expect("a spec has a directory")).expect("created");
    fs::write(&path, spec).expect("written");
    LeanSpec::load(path.to_str().expect("the path is text")).expect("the spec loads")
}

pub(super) const SMALL: &str = "namespace Small\n\n/-- code: src/small.py small -/\ndef small (n : Int) : Bool := n < 60\n\ndef small.inputs : List Int := [3]\n\ndef below : Prop := ∀ n, small n = true → n < 60\n\nend Small\n";

pub(super) fn read(text: &str) -> Vec<serde_json::Value> {
    serde_json::from_str(text).expect("it is JSON")
}

pub(super) fn twice() -> Compared {
    Compared {
        function: "Demo.twice".to_string(),
        code: "src/double.rs double".to_string(),
        read: Err("no file src/double.rs next to the spec or above it".to_string()),
    }
}

pub(super) const FLIP: &str = "import Formal.Temporal\n\nnamespace Flip\n\nabbrev State := Fin 2 → Bool\n\ninductive Action where\n  | fix (i : Fin 2)\n\ndef Action.samples : List Action := (List.finRange 2).map .fix\n\ndef step (s : State) : Action → State\n  | .fix i => fun j => if j = i then true else s j\n\ndef done (s : State) : Prop := ∀ i, s i = true\n\ndef settles : Prop := Temporal.stable (fun _ => True) step done\n\nend Flip\n";

pub(super) const COUNTER: &str = "namespace Counter\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨s.count + 1⟩\n  | .reset => ⟨0⟩\n\ndef count_below_three : State → Prop := fun s => s.count < 3\n\ndef init_is_zero : Prop := init.count = 0\n\nend Counter\n";

pub(super) const CYCLE: &str = "namespace Cycle\n\ninductive Action where\n  | inc\n  | reset\n\nstructure State where\n  count : Nat\n\ndef init : State := ⟨0⟩\n\ndef step (s : State) : Action → State\n  | .inc => ⟨if s.count = 2 then 0 else s.count + 1⟩\n  | .reset => ⟨0⟩\n\ndef count_at_most_two : State → Prop := fun s => s.count ≤ 2\n\ndef count_is_not_five : State → Prop := fun s => s.count ≠ 5\n\nend Cycle\n";

pub(super) const LIVE: &str = include_str!("../../../../tests/fixtures/lean_spec/Live.lean");

pub(super) fn liveness_alone() -> String {
    LIVE.replace(
        "def positive : State → Prop := fun s => 0 < s.count\n\n",
        "",
    )
    .replace("positive (", "(fun s => 0 < s.count) (")
}

pub(super) const TEXT: &str = "import Mathlib\n\nnamespace Text\n\ndef blank (s : List Char) : Bool := s.all (· = ' ')\n\nend Text\n";

pub(super) const USES: &str = "import Spec.Text\n\nnamespace Uses\n\ndef blank_is_all_space : Prop := ∀ s, Text.blank s = true → ∀ c ∈ s, c = ' '\n\nend Uses\n";

pub(super) fn write(dir: &TempDir, name: &str, text: &str) -> String {
    let path = dir.path().join(name);
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("a directory");
    }
    fs::write(&path, text).expect("written");
    path.to_string_lossy().to_string()
}
