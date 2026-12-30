//! What a model says of each lock that a function writes is what the function leaves in it.

use std::{
    fs,
    panic::{
        AssertUnwindSafe,
        catch_unwind,
    },
    path::PathBuf,
    process::Command,
    sync::{
        Mutex,
        PoisonError,
        atomic::{
            AtomicUsize,
            Ordering,
        },
    },
    thread,
};

use formal_lean::paths::Paths;

#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/locks/code.rs"]
mod code;

const WORKERS: usize = 4;

/// A lock answers what the function left in it, or its first value. The lock 2 is poisoned.
const LOCKS: &str = "\
def first (at' : Nat) : Int := if at' = 1 then 20 else 10

def now (left : List Left') (at' : Nat) : Option Int :=
  left.foldl (fun held entry => match entry with
    | .unknown => none
    | .std_sync_Mutex_i64 lock _ after => if lock.id = at' then after else held) (some (first at'))

def std_sync_Mutex_i64_lock.any (n : Outside') (x0 : std_sync_Mutex_i64) :
    Option (Lang.Result Int std_sync_PoisonError) :=
  if x0.id = 2 then some (.error ⟨0⟩) else some (.ok ((now n.left x0.id).getD 0))
";

/// A poisoned lock still holds its first value.
const POISONED: &str = "\
def std_sync_PoisonError_into_inner.any (_ : Outside') (_ : std_sync_PoisonError) : Option Int :=
  some 10
";

struct Case {
    name: &'static str,
    run: fn(&Mutex<i64>, &Mutex<i64>),
    /// Whether the model says what the function leaves in each of the two locks.
    says: [bool; 2],
}

const CASES: [Case; 10] = [
    Case {
        name: "each",
        run: code::each,
        says: [true, true],
    },
    Case {
        name: "twice",
        run: code::twice,
        says: [true, true],
    },
    Case {
        name: "named_twice",
        run: code::named_twice,
        says: [true, true],
    },
    Case {
        name: "ignores_poison",
        run: code::ignores_poison,
        says: [true, true],
    },
    Case {
        name: "early",
        run: code::early,
        says: [true, true],
    },
    Case {
        name: "ended",
        run: code::ended,
        says: [true, true],
    },
    Case {
        name: "swapped",
        run: code::swapped,
        says: [true, true],
    },
    Case {
        name: "guards_swapped",
        run: code::guards_swapped,
        says: [false, false],
    },
    Case {
        name: "lent",
        run: code::lent,
        says: [true, true],
    },
    Case {
        name: "moved",
        run: code::moved,
        says: [false, true],
    },
];

fn formal(words: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_formal"))
        .args(words)
        .output()
        .expect("formal runs");
    String::from_utf8(output.stdout).expect("text")
}

/// What the function leaves in its two locks, or nothing when it stops.
fn left(case: &Case, is_poisoned: bool) -> Option<[i64; 2]> {
    let (a, b) = (Mutex::new(10), Mutex::new(20));
    if is_poisoned {
        let stops = catch_unwind(AssertUnwindSafe(|| {
            let _held = a.lock();
            panic!("poisons the lock");
        }));
        assert!(stops.is_err());
    }
    catch_unwind(AssertUnwindSafe(|| (case.run)(&a, &b))).ok()?;
    let held = |lock: Mutex<i64>| lock.into_inner().unwrap_or_else(PoisonError::into_inner);
    Some([held(a), held(b)])
}

/// What the model says of the same run, as a property. It says nothing of a poisoned lock.
fn property(case: &Case, is_poisoned: bool) -> String {
    let first = if is_poisoned { 2 } else { 0 };
    let run = format!(
        "({} (⟨{first}⟩, ⟨1⟩, 0)).map (fun state => (now state.left {first}, now state.left 1))",
        case.name
    );
    let Some(left) = left(case, is_poisoned) else {
        return format!("{run} = none");
    };
    let says = [case.says[0] && !is_poisoned, case.says[1]];
    let told = |at: usize| {
        if says[at] {
            format!("some {}", left[at])
        } else {
            "none".to_string()
        }
    };
    format!("{run} = some ({}, {})", told(0), told(1))
}

fn difference(case: &Case) -> Option<String> {
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/locks/code.rs");
    let model = formal(&["model", &file.display().to_string(), case.name]);
    let Some((spec, end)) = model.rsplit_once("\nend ") else {
        return Some(format!("{} has no model\n{model}", case.name));
    };
    let known = |line: &str| match line.strip_prefix("opaque std_sync_") {
        Some(rest) if rest.starts_with("Mutex_i64_lock.any ") => LOCKS.to_string(),
        Some(rest) if rest.starts_with("PoisonError_into_inner.any ") => POISONED.to_string(),
        _ => format!("{line}\n"),
    };
    let spec: String = spec.lines().map(known).collect();
    let spec = format!(
        "{spec}\ndef free : Prop := {}\n\ndef poisoned : Prop := {}\n\nend {end}",
        property(case, false),
        property(case, true)
    );
    let dir = tempfile::tempdir().expect("a folder");
    let file = dir.path().join("Locks.lean");
    fs::write(&file, &spec).expect("writable");
    let said = formal(&["check", &file.display().to_string()]);
    let holds = |name: &str| {
        said.lines()
            .any(|line| line.starts_with('✓') && line.contains(&format!(".{name}")))
    };
    (!holds("free") || !holds("poisoned")).then(|| format!("{}\n{said}", case.name))
}

#[test]
fn each_model_says_what_the_code_leaves_in_its_locks() {
    let project = Paths::from_env().lean_project_dir;
    if !project.join("lakefile.toml").is_file() || !project.join(".lake").is_dir() {
        return;
    }
    let next = AtomicUsize::new(0);
    let wrong: Vec<String> = thread::scope(|scope| {
        let worker = || {
            let case = || CASES.get(next.fetch_add(1, Ordering::Relaxed));
            std::iter::from_fn(case)
                .filter_map(difference)
                .collect::<Vec<_>>()
        };
        let workers: Vec<_> = (0..WORKERS).map(|_| scope.spawn(worker)).collect();
        let joined = workers.into_iter();
        joined
            .flat_map(|worker| worker.join().expect("no worker panics"))
            .collect()
    });
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
