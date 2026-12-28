//! Each model that formal writes gives the answers of the code, which this test compiles and runs.

use std::{
    fs,
    io::Write as _,
    panic::catch_unwind,
    path::{
        Path,
        PathBuf,
    },
    process::{
        Command,
        Stdio,
    },
    sync::{
        Mutex,
        atomic::{
            AtomicUsize,
            Ordering,
        },
    },
    thread,
};

const WORKERS: usize = 6;

use formal_lean::paths::Paths;
use serde_json::{
    Value,
    json,
};

#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/basics/code.rs"]
mod basics;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/bits/code.rs"]
mod bits;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/patterns/code.rs"]
mod patterns;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/structures/code.rs"]
mod structures;

use structures::{
    Point,
    Shape,
};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/model")
}

fn whole(value: &Value) -> i64 {
    value.as_i64().expect("a whole number of 64 bits")
}

fn small(value: &Value) -> i32 {
    i32::try_from(whole(value)).expect("a whole number of 32 bits")
}

fn point(value: &Value) -> Point {
    Point {
        x: whole(&value["x"]),
        y: small(&value["y"]),
    }
}

fn shape(value: &Value) -> Shape {
    let Some((name, held)) = value.as_object().and_then(|object| object.iter().next()) else {
        return Shape::Round;
    };
    match name.as_str() {
        "Box" => Shape::Box {
            w: whole(&held["w"]),
            h: whole(&held["h"]),
        },
        "Line" => Shape::Line(whole(&held["x0"]), point(&held["x1"])),
        _ => Shape::One(small(&held["x0"])),
    }
}

fn shown(shape: &Shape) -> Value {
    match shape {
        Shape::Round => json!("Round"),
        Shape::Box { w, h } => json!({"Box": {"w": w, "h": h}}),
        Shape::Line(a, p) => json!({"Line": {"x0": a, "x1": {"x": p.x, "y": p.y}}}),
        Shape::One(v) => json!({"One": {"x0": v}}),
    }
}

fn numbers(value: &Value) -> Vec<i64> {
    value
        .as_array()
        .expect("a list")
        .iter()
        .map(whole)
        .collect()
}

fn listed(answer: Result<Option<i64>, Box<dyn std::any::Any + Send>>) -> Value {
    answer.map_or_else(|_| json!([]), |answer| json!([answer]))
}

fn rust(function: &str, x: &Value) -> Value {
    let caught = |answer: Result<Value, _>| answer.unwrap_or(Value::Null);
    match function {
        "midpoint" => {
            let (low, high) = (small(&x[0]), small(&x[1]));
            caught(catch_unwind(|| json!(basics::midpoint(low, high))))
        }
        "sign" => json!(basics::sign(whole(x))),
        "capped" => {
            let (xs, most) = (numbers(&x[0]), whole(&x[1]));
            listed(catch_unwind(|| basics::capped(&xs, most)))
        }
        "grade" => {
            let (v, y) = (x[0].as_i64(), small(&x[1]));
            caught(catch_unwind(|| json!(patterns::grade(v, y))))
        }
        "pair" => {
            let p = (whole(&x[0][0]), x[0][1] == json!(true));
            json!(patterns::pair(p, x[1].as_i64()))
        }
        "attempt" => {
            let (v, y) = (x[0].as_i64(), whole(&x[1]));
            listed(catch_unwind(|| patterns::attempt(v, y)))
        }
        "mix" => {
            let part = |at: usize| u32::try_from(whole(&x[at])).expect("32 bits");
            json!(bits::mix(part(0), part(1)))
        }
        "shifts" => {
            let (a, by) = (small(&x[0]), whole(&x[1]));
            caught(catch_unwind(|| json!(bits::shifts(a, by))))
        }
        "masks" => {
            let a = i8::try_from(whole(&x[0])).expect("8 bits");
            let b = u8::try_from(whole(&x[1][0])).expect("8 bits");
            json!(bits::masks(a, b, x[1][1] == json!(true)))
        }
        "area" => {
            let (p, s) = (point(&x[0]), shape(&x[1]));
            caught(catch_unwind(|| json!(structures::area(p, &s))))
        }
        "turn" => shown(&structures::turn(shape(&x[0]), small(&x[1]))),
        "Point::norm" => json!(point(&x[0]).norm(whole(&x[1]))),
        _ => panic!("no answer for {function}"),
    }
}

fn piped(mut command: Command, inputs: &str) -> String {
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("{command:?}: {e}"));
    let mut stdin = child.stdin.take().expect("a pipe");
    stdin.write_all(inputs.as_bytes()).expect("the inputs");
    drop(stdin);
    let output = child.wait_with_output().expect("an answer");
    assert!(output.status.success(), "{command:?}: {}", output.status);
    String::from_utf8(output.stdout).expect("text")
}

fn answers(dir: &Path, file: &str, function: &str, inputs: &str) -> String {
    let root = root();
    match file.rsplit_once('.').map(|(_, end)| end) {
        Some("rs") => {
            let given: Value = serde_json::from_str(inputs).expect("the inputs");
            let (name, list) = given
                .as_object()
                .and_then(|held| held.iter().next())
                .expect("one");
            let list = list.as_array().expect("a list");
            let list: Vec<Value> = list.iter().map(|x| rust(function, x)).collect();
            json!({ name: list }).to_string()
        }
        Some("py") => {
            let mut command = Command::new("python3");
            command.arg("-B").arg(root.join("answers.py"));
            command.arg(root.join(file)).arg(function);
            piped(command, inputs)
        }
        _ => {
            let folder = root.join(file);
            let folder = folder.parent().expect("a folder");
            let built = dir.join("answers");
            let status = Command::new("go")
                .args(["build", "-o"])
                .arg(&built)
                .args(["code.go", "answers.go"])
                .current_dir(folder)
                .status()
                .expect("go runs");
            assert!(status.success(), "go build in {}", folder.display());
            let mut command = Command::new(built);
            command.arg(function);
            piped(command, inputs)
        }
    }
}

fn check(dir: &Path, spec: &str, more: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_formal"))
        .current_dir(dir)
        .args(["check", spec])
        .args(more)
        .env("PROOF_CACHE_DIR", dir.join("cache"))
        .env("FORMAL_RESULTS_DIR", dir.join("results"))
        .output()
        .expect("formal runs");
    String::from_utf8(output.stdout).expect("text") + &String::from_utf8_lossy(&output.stderr)
}

fn compared(file: &str, function: &str) -> Option<String> {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let dir = dir.path();
    let (folder, code) = file.split_once('/').expect("a folder");
    let end = code.trim_start_matches("code.");
    let spec = format!("{end}_{}.lean", function.replace("::", "_"));
    fs::copy(root().join(folder).join(&spec), dir.join(&spec)).expect("the spec");
    fs::copy(root().join(file), dir.join(code)).expect("the code");
    check(dir, &spec, &["--inputs", "inputs.json"]);
    let inputs = fs::read_to_string(dir.join("inputs.json")).expect("the inputs");
    let answers = answers(dir, file, function, &inputs);
    fs::write(dir.join("answers.json"), answers).expect("writable");
    let said = check(dir, &spec, &["--answers", "answers.json"]);
    let matched = format!("matches {code} {}", function.replace("::", "."));
    (!said.contains(&matched)).then(|| format!("{file} {function}\n{said}"))
}

#[test]
fn each_recorded_model_gives_the_answers_of_the_code() {
    let project = Paths::from_env().lean_project_dir;
    if !project.join("lakefile.toml").is_file() || !project.join(".lake").is_dir() {
        return;
    }
    let cases = fs::read_to_string(root().join("cases.toml")).expect("the cases");
    let cases: toml::Table = cases.parse().expect("a list of cases");
    let cases: Vec<(String, String)> = cases["case"]
        .as_array()
        .expect("a list")
        .iter()
        .map(|case| {
            let part = |name: &str| case[name].as_str().expect("text").to_string();
            (part("file"), part("function"))
        })
        .collect();
    let next = AtomicUsize::new(0);
    let wrong = Mutex::new(Vec::new());
    thread::scope(|scope| {
        for _ in 0..WORKERS {
            scope.spawn(|| {
                while let Some((file, function)) = cases.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let said = catch_unwind(|| compared(file, function))
                        .unwrap_or_else(|_| Some(format!("{file} {function} panicked")));
                    wrong.lock().expect("no worker panics").extend(said);
                }
            });
        }
    });
    let wrong = wrong.into_inner().expect("no worker panics");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}
