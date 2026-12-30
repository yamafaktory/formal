//! What formal writes a model from, what it refuses, and the version it reads a file as.

use std::{
    collections::HashSet,
    env,
    fs,
    path::{
        Path,
        PathBuf,
    },
    sync::atomic::{
        AtomicUsize,
        Ordering,
    },
    thread,
};

use formal_code::model::{
    Part,
    Refusal,
    any_model,
    declared,
    gap_in,
    model as model_of,
    model_in,
    open_model,
    project,
};

fn model(file: &str, source: &str, name: &str, version: Option<&str>) -> Result<String, Refusal> {
    model_with(file, source, &[], name, version)
}

fn together(file: &str, text: &str, other: &str, other_text: &str) -> bool {
    let folder = tempfile::tempdir().expect("a folder");
    let file = folder.path().join(file);
    std::fs::write(&file, text).expect("a file");
    std::fs::write(folder.path().join(other), other_text).expect("a file");
    project(&file, text).len() == 2
}

fn model_with(
    file: &str,
    source: &str,
    others: &[(String, String)],
    name: &str,
    version: Option<&str>,
) -> Result<String, Refusal> {
    let own = [(file.to_string(), source.to_string())];
    let parts: Vec<Part> = own
        .iter()
        .chain(others)
        .map(|(file, text)| Part {
            file: file.clone(),
            text: text.clone(),
            module: Vec::new(),
            features: None,
        })
        .collect();
    model_of(&parts, name, version)
}

fn refusal(file: &str, source: &str, name: &str) -> String {
    match model(file, source, name, None) {
        Ok(text) => panic!("formal wrote a model:\n{text}"),
        Err(refusal) => refusal.to_string(),
    }
}

#[test]
fn a_part_that_formal_does_not_know_is_never_left_out() {
    let cases = [
        (
            "a.rs",
            "async fn g(x: i64) -> i64 { x }\nfn f(x: i64) -> bool { let y = g(x); true }",
            "awaits it at once",
        ),
        (
            "a.rs",
            "unsafe fn f(x: i64) -> i64 { x }",
            "outside the rules",
        ),
        (
            "a.rs",
            "fn f(x: i64) -> i64 { unsafe { x } }",
            "outside the rules",
        ),
        (
            "a.py",
            "async def f(x: int) -> int:\n    return x\n",
            "same time or later",
        ),
        ("a.py", "def f(x: int = 3) -> int:\n    return x\n", "f"),
        ("a.py", "@cache\ndef f(x: int) -> int:\n    return x\n", "f"),
        (
            "a.py",
            "def f(x: int) -> int:\n    return (yield x)\n",
            "same time or later",
        ),
        (
            "a.go",
            "package p\nfunc f(n int) int { defer g(); return n }\n",
            "same time or later",
        ),
        (
            "a.go",
            "package p\nfunc f(n int, m ...int) int { return n }\n",
            "f",
        ),
    ];
    for (file, source, expected) in cases {
        let refused = refusal(file, source, "f");
        assert!(refused.contains(expected), "{source}\n{refused}");
    }
}

#[test]
fn a_syntax_error_is_refused() {
    for (file, source) in [
        ("a.rs", "fn f(x: i64) -> i64 { x + }"),
        (
            "a.py",
            "def f(x: int) -> int:\n    lazy import math\n    return x\n",
        ),
        (
            "a.go",
            "package p\nfunc f(n int) int { p := new(n + 1); return *p }\n",
        ),
    ] {
        assert!(
            refusal(file, source, "f").contains("cannot parse"),
            "{source}"
        );
    }
    let method = "package p\ntype R struct{}\nfunc (r R) f[T any](n int) int { return n }\n";
    assert!(refusal("a.go", method, "f").contains("cannot parse all of the file"));
}

#[test]
fn a_form_of_a_later_version_is_refused_in_an_earlier_one() {
    let source = "package p\nfunc f(n int) int {\n\tt := 0\n\tfor i := range 3 {\n\t\tt += i * n\n\t}\n\treturn t\n}\n";
    assert!(model("a.go", source, "f", Some("1.21")).is_err());
    assert!(model("a.go", source, "f", Some("1.22")).is_ok());
    let unknown = model("a.go", source, "f", Some("1.99")).expect_err("no such version");
    assert!(unknown.to_string().contains("and not 1.99"));
}

#[test]
fn the_nearest_file_that_names_a_version_decides() {
    let files = [
        ("/p/go.mod", "module p\n\ngo 1.21.3\n"),
        (
            "/p/pyproject.toml",
            "[project]\nrequires-python = \"<4.0, >=3.10\"\n",
        ),
        ("/p/old/.python-version", "3.9.2\n"),
        (
            "/p/poetry/pyproject.toml",
            "[tool.poetry.dependencies]\npython = \"^3.11\"\n",
        ),
        ("/p/Cargo.toml", "[workspace.package]\nedition = \"2021\"\n"),
        (
            "/p/crate/Cargo.toml",
            "[package]\nname = \"c\"\nedition.workspace = true\n",
        ),
        ("/p/new/Cargo.toml", "[package]\nedition = \"2024\"\n"),
    ];
    let read = |path: &Path| {
        files
            .iter()
            .find(|(name, _)| Path::new(name) == path)
            .map(|(_, text)| (*text).to_string())
    };
    for (file, manifest, version) in [
        ("/p/a/b.go", "/p/go.mod", "1.21"),
        ("/p/src/a.py", "/p/pyproject.toml", "3.10"),
        ("/p/old/a.py", "/p/old/.python-version", "3.9"),
        ("/p/poetry/a.py", "/p/poetry/pyproject.toml", "3.11"),
        ("/p/crate/src/lib.rs", "/p/Cargo.toml", "2021"),
        ("/p/new/src/lib.rs", "/p/new/Cargo.toml", "2024"),
    ] {
        assert_eq!(
            declared(Path::new(file), read),
            Some((Path::new(manifest).to_path_buf(), version.to_string())),
            "{file}"
        );
    }
    assert_eq!(declared(Path::new("/q/a.go"), read), None);
}

#[test]
fn a_name_that_other_code_can_change_is_refused() {
    let global = "N = 5\ndef f(x: int) -> int:\n    return x + N\ndef g() -> None:\n    global N\n    N = 9\n";
    let cases = [
        ("a.rs", "#[cfg(feature = \"x\")]\nfn f(x: i64) -> i64 { x }"),
        (
            "a.rs",
            "#[cfg(feature = \"x\")]\nconst K: i64 = 3;\nfn f(x: i64) -> i64 { x + K }",
        ),
        (
            "a.rs",
            "#[inline]\n#[tokio::main]\nfn f(x: i64) -> i64 { x }",
        ),
        ("a.py", global),
        ("a.py", "def f(x: int) -> int:\n    return x\nf = abs\n"),
        (
            "a.py",
            "def f(x: int) -> int:\n    return x\nfrom m import f\n",
        ),
        (
            "a.py",
            "def f(x: int) -> int:\n    return x\nfrom m import *\n",
        ),
        (
            "a.py",
            "N = 5\nfor N in range(3):\n    pass\ndef f(x: int) -> int:\n    return x + N\n",
        ),
        (
            "a.py",
            "abs = max\ndef f(x: int) -> int:\n    return abs(x)\n",
        ),
        (
            "a.py",
            "from m import *\ndef f(x: int) -> int:\n    return abs(x)\n",
        ),
        (
            "a.py",
            "XS = [1, 2]\ndef f(x: int) -> int:\n    return x + XS[0]\n",
        ),
        (
            "a.py",
            "def g(x: int) -> int:\n    def f(y: int) -> int:\n        return y\n    return x\n",
        ),
    ];
    let wrong: Vec<&str> = cases
        .iter()
        .filter(|(file, source)| model(file, source, "f", None).is_ok())
        .map(|(_, source)| *source)
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

#[test]
fn a_name_that_nothing_changes_keeps_its_value() {
    for (file, source) in [
        ("a.rs", "#[inline]\n#[must_use]\nfn f(x: i64) -> i64 { x }"),
        (
            "a.rs",
            "#[allow(dead_code)]\nconst K: i64 = 3;\nfn f(x: i64) -> i64 { x + K }",
        ),
        (
            "a.py",
            "from m import *\nN = 5\nM = N\ndef f(x: int) -> int:\n    return x + N\nprint(f(N))\n",
        ),
        (
            "a.py",
            "def g() -> int:\n    N = 3\n    return N\nN = 5\ndef f(x: int) -> int:\n    return x + N\n",
        ),
        ("a.py", "def f(x: int) -> int:\n    return abs(x)\n"),
    ] {
        if let Err(refusal) = model(file, source, "f", None) {
            panic!("{source}\n{refusal}");
        }
    }
}

#[test]
fn an_inner_name_does_not_replace_the_outer_one() {
    let text = model(
        "a.rs",
        "fn f(x: i64) -> i64 { { let x = 3; } x }",
        "f",
        None,
    )
    .expect("a model");
    assert!(text.contains("return x\n"), "{text}");
    assert!(!text.contains("let x : Int := 3"), "{text}");
    let text = model(
        "a.go",
        "package p\nfunc f(n int) int {\n\tif n := 3; n > 2 {\n\t}\n\treturn n\n}\n",
        "f",
        None,
    )
    .expect("a model");
    assert!(!text.contains("let n : Int := 3"), "{text}");
}

#[test]
fn a_pattern_is_translated_exactly_or_refused() {
    let refused = [
        (
            "a.rs",
            "fn f(x: i64) -> i64 { match x { LIMIT => 1, _ => 2 } }",
        ),
        (
            "a.rs",
            "fn f(x: Shape) -> i64 { match x { Shape::Round => 1, _ => 2 } }",
        ),
        (
            "a.rs",
            "fn f(x: &mut i64) -> i64 { match x { ref mut y => { *y = 3; 1 } } }",
        ),
        (
            "a.go",
            "package p\nfunc f(n int) int {\n\tswitch n {\n\tcase 1:\n\t\tfallthrough\n\tcase 2:\n\t\treturn 3\n\t}\n\treturn n\n}\n",
        ),
        (
            "a.go",
            "package p\nfunc f(n int) int {\n\tfor i := 0; i < 3; i++ {\n\t\tswitch n {\n\t\tcase 1:\n\t\t\tbreak\n\t\t}\n\t}\n\treturn n\n}\n",
        ),
        (
            "a.py",
            "def f(x: int) -> int:\n    y = 1\n    match x:\n        case y:\n            pass\n    return y\n",
        ),
        (
            "a.py",
            "def f(x: int) -> int:\n    match x:\n        case int(y):\n            return y\n    return 0\n",
        ),
        (
            "a.py",
            "N = 3\ndef f(x: int) -> int:\n    y = N\n    N = 4\n    return y\n",
        ),
        (
            "a.py",
            "def f(x: int) -> int:\n    return x if x is 3 else 0\n",
        ),
    ];
    let wrong: Vec<&str> = refused
        .iter()
        .filter(|(file, source)| model(file, source, "f", None).is_ok())
        .map(|(_, source)| *source)
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
    let negative = "def f(x: int) -> int:\n    match x:\n        case -3:\n            return 1\n    return 0\n";
    let text = model("a.py", negative, "f", None).expect("a model");
    assert!(text.contains("(-3)"), "{text}");
    assert!(model("a.py", negative, "f", Some("3.9")).is_err());
}

#[test]
fn a_structure_is_translated_exactly_or_refused() {
    let point = "@dataclass\nclass P:\n    x: int\n    y: int = 0\n";
    let python = |rest: &str| format!("{point}{rest}");
    let refused = [
        ("a.py", python("def f(p: P) -> int:\n    q = p\n    q.x = 3\n    return p.x\n")),
        ("a.py", python("    def __eq__(self, o) -> bool:\n        return True\ndef f(p: P, q: P) -> bool:\n    return p == q\n")),
        ("a.py", python("def f(p: P) -> int:\n    return p.z\n")),
        ("a.py", python("P.x = 3\ndef f(p: P) -> int:\n    return p.x\n")),
        ("a.py", "class P:\n    x: int\ndef f(p: P) -> int:\n    return p.x\n".to_string()),
        ("a.py", "@dataclass(eq=False)\nclass P:\n    x: int\ndef f(p: P, q: P) -> bool:\n    return p == q\n".to_string()),
        ("a.py", "@dataclass\nclass P(Q):\n    x: int\ndef f(p: P) -> int:\n    return p.x\n".to_string()),
        ("a.py", "class C(Enum):\n    A = 1\n    B = 1\ndef f(c: C) -> bool:\n    return c == C.B\n".to_string()),
        ("a.py", "class C(IntEnum):\n    A = 1\ndef f(c: C) -> bool:\n    return c == C.A\n".to_string()),
        ("a.rs", "struct P { x: i64 }\nfn f(p: P, q: P) -> bool { p == q }".to_string()),
        ("a.rs", "struct P<const N: usize> { x: i64 }\nfn f(p: P<3>) -> i64 { p.x }".to_string()),
        ("a.rs", "union P { x: i64 }\nfn f(p: P) -> i64 { p.x }".to_string()),
        ("a.rs", "struct P { x: i64 }\nimpl A for P { fn n(&self) -> i64 { 1 } }\nimpl B for P { fn n(&self) -> i64 { 2 } }\nfn f(p: P) -> i64 { p.n() }".to_string()),
        ("a.go", "package p\ntype P struct { X int }\nfunc f(p *P) int { p.X = 1; return p.X }\n".to_string()),
    ];
    let wrong: Vec<&String> = refused
        .iter()
        .filter(|(file, source)| model(file, source, "f", None).is_ok())
        .map(|(_, source)| source)
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
}

#[test]
fn a_method_is_found_by_its_type() {
    let source = "struct P { x: i64 }\nstruct Q { x: i64 }\nimpl P { fn n(&self) -> i64 { self.x } }\nimpl Q { fn n(&self) -> i64 { -self.x } }\n";
    assert!(refusal("a.rs", source, "n").contains("P.n, Q.n"));
    for name in ["P::n", "P.n"] {
        let text = model("a.rs", source, name, None).expect("a model");
        assert!(text.contains("structure P where"), "{text}");
        assert!(!text.contains("structure Q"), "{text}");
    }
}

#[derive(serde::Deserialize)]
struct Cases {
    case: Vec<Case>,
}

#[derive(serde::Deserialize)]
struct Case {
    file: String,
    function: String,
}

#[test]
fn an_impl_for_another_name_of_a_type_is_one_for_the_type() {
    let base = "trait T { fn g(&self) -> u8 { 1 } }\nstruct P(u8);\nfn f(p: &P) -> u8 { p.g() }";
    let filler = format!("// {}\npub fn alone() {{}}\n", "-".repeat(300_000));
    let part = |module: &[&str], text: &str| Part {
        file: format!("{}.rs", module.join("/")),
        text: text.to_string(),
        module: module.iter().map(ToString::to_string).collect(),
        features: None,
    };
    let exact = [
        "type Q = P; impl T for Q { fn g(&self) -> u8 { 2 } }",
        "type R = P; type Q = R; impl T for Q { fn g(&self) -> u8 { 2 } }",
        "type Q = P; impl T for P {} impl Q { fn g(&self) -> u8 { 2 } }",
        "mod m { pub type Q = super::P; } impl T for m::Q { fn g(&self) -> u8 { 2 } }",
        "mod m { use super::P; pub type Q = P; } use m::Q; impl T for Q { fn g(&self) -> u8 { 2 } }",
        "mod m { pub type Q = super::P; pub mod n { use super::*; impl crate::T for Q { fn g(&self) -> u8 { 2 } } } }",
    ];
    let open_ones = ["type Q<X> = P; impl T for Q<u8> { fn g(&self) -> u8 { 2 } }"];
    for held in exact.iter().chain(&open_ones) {
        let own = part(&["a"], &format!("{base}\n{held}"));
        let other = part(&["a", "large"], &filler);
        for parts in [vec![own.clone()], vec![own.clone(), other]] {
            let text = any_model(&parts, "f", None).unwrap_or_else(|why| panic!("{held}\n{why}"));
            let is_open = text.contains("gap: ");
            assert_eq!(is_open, open_ones.contains(held), "{held}\n{text}");
            assert!(is_open || text.contains("return 2"), "{held}\n{text}");
        }
    }
}

#[test]
fn a_drop_runs_under_each_name_of_its_type() {
    let names = [
        "mod z { use super::K as Q; IMPL Q BODY }",
        "mod z { pub use crate::K as Q; } mod y { use crate::z::Q as R; IMPL R BODY }",
        "type Id<X> = X; IMPL Id<K> BODY",
        "type Id<X, Y> = X; IMPL Id<K, u8> BODY",
        "IMPL (K) BODY",
        "use std::ops::Drop as Dtor; impl Dtor for K BODY",
        "fn g() { use crate::K as Q; IMPL Q BODY }",
        "fn g() { type Q = K; IMPL Q BODY }",
        "type A = K; type B = A; type C = B; type D = C; type E = D; type G = E; type H = G; type I = H; type J = I; IMPL J BODY",
    ];
    for name in names {
        let held = name
            .replace("IMPL", "impl Drop for")
            .replace("BODY", "{ fn drop(&mut self) { panic!() } }");
        let source = format!(
            "struct K {{ n: u32 }} fn f(n: u32) -> u32 {{ let k = K {{ n }}; k.n }} {held}"
        );
        assert!(model("a.rs", &source, "f", None).is_err(), "{name}");
        let text = open(&source, "f").unwrap_or_else(|why| panic!("{name}: {why}"));
        assert!(text.contains("gap: K::drop"), "{name}: {text}");
    }
}

#[test]
fn an_alias_inside_a_body_leaves_the_code_readable() {
    let source = "trait T { fn g(&self) -> u8 { 1 } } pub fn f(z: u8) -> u8 { struct L(u8); type Q = L; impl T for L {} impl Q { fn g(&self) -> u8 { 2 } } L(z).g() }";
    assert!(model("a.rs", source, "f", None).is_err());
    let why = open(source, "f").expect_err("a method in a body");
    assert!(why.what.contains("in an inner block"), "{why}");
}

#[test]
fn a_macro_that_writes_a_drop_counts_in_a_large_project() {
    let mk = "macro_rules! mk { ($t:ident) => { impl Drop for $t { fn drop(&mut self) { panic!() } } } } macro_rules! all { ($($i:tt)*) => { $($i)* } }";
    let calls = [
        "const _: () = { mk!(K); };",
        "pub fn setup() { mk!(K); }",
        "all! { mk!(K); pub fn other() {} }",
        "all!( impl Drop for K { fn drop(&mut self) { panic!() } } );",
        "macro_rules! two { ($(struct $t:ident;)*) => { $(pub struct $t;)* impl Drop for K { fn drop(&mut self) { panic!() } } } } two! { struct Other; }",
        "const _: () = { macro_rules! own { ($t:ident) => { impl Drop for $t { fn drop(&mut self) { panic!() } } } } own!(K); };",
        "fn g() { macro_rules! own { ($t:ident) => { impl Drop for $t { fn drop(&mut self) { panic!() } } } } own!(K); }",
        "type Q = K; const _: () = { impl Drop for Q { fn drop(&mut self) { panic!() } } };",
        "type Q = K; all! { impl Drop for Q { fn drop(&mut self) { panic!() } } }",
    ];
    for call in calls {
        let large = format!("\nconst LARGE: &str = \"{}\";", "a".repeat(200_000));
        let source = format!(
            "struct K {{ n: u32 }} fn f(n: u32) -> u32 {{ let k = K {{ n }}; k.n }} {mk} {call}{large}"
        );
        assert!(model("a.rs", &source, "f", None).is_err(), "{call}");
    }
}

#[test]
fn a_type_with_a_new_name_keeps_the_old_one_where_a_use_gives_it() {
    let types = "mod a { pub struct Q(pub u8); pub struct P(pub u8); impl P { pub fn v(&self) -> u8 { 1 } } }\nmod b { pub struct Q(pub u8); pub struct P(pub u8); impl P { pub fn v(&self) -> u8 { 2 } } }\nfn q(x: &a::Q, y: &b::Q) -> u8 { x.0 & y.0 }\nfn f(x: &a::Q, y: &b::Q, p: &b::P) -> u8 { q(x, y) & c::d::w(p) }";
    for held in [
        "mod c { use crate::b::P; pub mod d { pub fn w(p: &super::P) -> u8 { p.v() } } pub fn z(p: &P) -> u8 { p.v() } }",
        "mod c { use crate::b::P; pub mod d { use super::P; pub fn w(p: &P) -> u8 { p.v() } } }",
        "mod c { use crate::b::P; pub mod d { use super::*; pub fn w(p: &P) -> u8 { p.v() } } }",
        "mod c { use crate::b::*; pub mod d { use super::*; pub fn w(p: &P) -> u8 { p.v() } } }",
        "mod c { pub use crate::b::P; pub mod d { use crate::c::P; pub fn w(p: &P) -> u8 { p.v() } } }",
        "mod c { use crate::b::*; pub mod d { pub fn w(p: &super::P) -> u8 { p.v() } } }",
    ] {
        let source = format!("{types}\n{held}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{held}\n{why}"));
        assert!(!model.contains("gap: "), "{held}\n{model}");
        assert!(model.contains("return 2"), "{held}\n{model}");
    }
}

/// Runs `holds` for each of `cases`, on several threads.
fn for_each_case(cases: &[Case], holds: impl Fn(&Case) + Sync) {
    let next = AtomicUsize::new(0);
    thread::scope(|scope| {
        for _ in 0..thread::available_parallelism().map_or(1, |count| count.get().min(8)) {
            scope.spawn(|| {
                while let Some(case) = cases.get(next.fetch_add(1, Ordering::Relaxed)) {
                    holds(case);
                }
            });
        }
    });
}

fn recorded_cases() -> (PathBuf, Cases) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/model");
    let cases = fs::read_to_string(root.join("cases.toml")).expect("the cases");
    let cases = toml::from_str(&cases).expect("a list of cases");
    (root, cases)
}

/// The definitions of `alone` that `text` leaves out, by their names. The others must be the same.
fn left_out<'a>(alone: &'a str, text: &str) -> Vec<&'a str> {
    let kept: HashSet<&str> = text.split("\n\n").collect();
    let whole: HashSet<&str> = alone.split("\n\n").collect();
    let new: Vec<&&str> = kept.difference(&whole).collect();
    assert!(new.is_empty(), "{new:#?}");
    let out = alone.split("\n\n").filter(|block| !kept.contains(block));
    out.map(|block| {
        let line = block.lines().find(|line| !line.starts_with(['/', '@']));
        let mut words = line.unwrap_or_default().split([' ', '.']);
        words.nth(1).expect("a name")
    })
    .collect()
}

/// In a large project, formal reads only what a function reaches. The model holds the same
/// definitions then, without those that nothing uses.
#[test]
fn a_large_project_around_the_code_changes_no_model() {
    let (root, mut cases) = recorded_cases();
    cases.case.retain(|case| case.file.ends_with("code.rs"));
    assert!(cases.case.len() > 100);
    let part = |file: &str, text: String, module: &[&str]| Part {
        file: file.to_string(),
        text,
        module: module.iter().map(ToString::to_string).collect(),
        features: None,
    };
    let large = format!("// {}\npub fn alone() {{}}\n", "-".repeat(300_000));
    for_each_case(&cases.case, |Case { file, function }| {
        let source = fs::read_to_string(root.join(file)).expect("the code");
        let own = part("code.rs", source, &[]);
        let alone = any_model(std::slice::from_ref(&own), function, None).expect("a model");
        let beside = part("large.rs", large.clone(), &["large"]);
        let text = any_model(&[own, beside], function, None).expect("a model");
        let words: HashSet<&str> = text
            .split(|letter: char| !(letter.is_alphanumeric() || "_'".contains(letter)))
            .collect();
        let missed = left_out(&alone, &text);
        let missed: Vec<&&str> = missed
            .iter()
            .filter(|name| words.contains(**name))
            .collect();
        assert!(missed.is_empty(), "{file} {function}: {missed:?}");
    });
}

#[test]
fn a_constant_that_formal_left_out_starts_the_reading_again() {
    let filler = format!("// {}\npub fn alone() {{}}\n", "-".repeat(300_000));
    let part = |module: &[&str], text: &str| Part {
        file: format!("{}.rs", module.join("/")),
        text: text.to_string(),
        module: module.iter().map(ToString::to_string).collect(),
        features: None,
    };
    let parts = [
        part(
            &["a"],
            "mod consts;\nmod large;\nuse crate::consts::*;\npub fn f(n: u8) -> u8 { n / LIMIT }",
        ),
        part(&["a", "consts"], "pub const LIMIT: u8 = 5;"),
        part(&["a", "large"], &filler),
    ];
    let text = any_model(&parts, "f", None).expect("a model");
    assert!(
        !text.contains("gap: ") && text.contains("Int.tdiv n 5"),
        "{text}"
    );
}

#[test]
fn a_drop_that_a_macro_or_a_constant_holds_runs_in_a_large_project() {
    let filler = format!("// {}\npub fn alone() {{}}\n", "-".repeat(300_000));
    let given = "impl Drop for K { fn drop(&mut self) { panic!(\"no\"); } }";
    for held in [
        given.to_string(),
        format!("const _: () = {{ {given} }};"),
        format!("macro_rules! cfg_rt {{ ($($i:item)*) => {{ $($i)* }} }} cfg_rt! {{ {given} }}"),
        format!("mod other {{ pub trait Drop {{ fn look(&self); }} }} {given}"),
    ] {
        let source = format!("struct K;\n{held}\nfn f(n: u8) -> u8 {{ let _k = K; n }}");
        let part = |module: &[&str], text: &str| Part {
            file: format!("{}.rs", module.join("/")),
            text: text.to_string(),
            module: module.iter().map(ToString::to_string).collect(),
            features: None,
        };
        let own = part(&["a"], &source);
        let alone = any_model(std::slice::from_ref(&own), "f", None).map_err(|why| why.what);
        let parts = [own, part(&["a", "large"], &filler)];
        let beside = any_model(&parts, "f", None).map_err(|why| why.what);
        assert_eq!(alone, beside, "{held}");
        assert!(
            beside.is_err() || beside.is_ok_and(|text| text.contains("drop")),
            "{held}"
        );
    }
}

#[test]
fn a_function_that_is_many_calls_away_is_still_in_the_model() {
    let calls = (0..30).map(|at| format!("fn f{at}(n: u32) -> u32 {{ f{}(n) }}\n", at + 1));
    let mut own: String = calls.collect();
    own += "fn f30(n: u32) -> u32 { n / 7 }\n";
    let large = format!("// {}\npub fn alone() {{}}\n", "-".repeat(300_000));
    let parts = [("a", own.as_str()), ("a::large", large.as_str())];
    let parts = parts.map(|(module, text)| Part {
        file: format!("{module}.rs"),
        text: text.to_string(),
        module: module.split("::").map(str::to_string).collect(),
        features: None,
    });
    let text = any_model(&parts, "f0", None).expect("a model");
    assert!(text.contains("Int.tdiv n 7"), "{text}");
    assert!(!text.contains("gap: "), "{text}");
}

#[test]
fn each_recorded_model_is_what_formal_writes() {
    let (root, cases) = recorded_cases();
    let mut names = HashSet::new();
    for Case { file, function } in &cases.case {
        let alone = !file.ends_with("code.rs") || names.insert(function);
        assert!(alone, "two Rust samples are named {function}");
    }
    let holds = |Case { file, function }: &Case| {
        let source = fs::read_to_string(root.join(file)).expect("the code");
        let (folder, code) = file.split_once('/').expect("a folder");
        let text = model(code, &source, function, None).expect("a model");
        let name = format!(
            "{}_{}.lean",
            code.trim_start_matches("code."),
            function.replace("::", "_")
        );
        let recorded = root.join(folder).join(name);
        if env::var_os("FORMAL_RECORD_MODELS").is_some() {
            fs::write(&recorded, &text).expect("writable");
        }
        let held = fs::read_to_string(&recorded).unwrap_or_default();
        assert_eq!(held, text, "{file} {function}");
    };
    for_each_case(&cases.case, holds);
}

#[test]
fn each_constant_of_a_group_repeats_the_value_above_it() {
    let written = |body: &str| {
        let source = format!("package p\n\n{body}\n\nfunc f(n int) int {{ return n + C }}\n");
        model("a.go", &source, "f", None)
    };
    let text = written("const (\n\tA = 1 << iota\n\t// Two.\n\tB\n\tC\n)").expect("a model");
    assert!(text.contains("(n + (1 * 2 ^ 2))"), "{text}");
    let text = written("const (\n\tA = 7\n\tB\n\tC\n)").expect("a model");
    assert!(text.contains("(n + 7)"), "{text}");
    for refused in [
        "const (\n\tA, B = iota, 1\n\tC, D\n)",
        "const C = iota\nconst iota = 3",
        "const C = 1 << 2000",
        "const (\n\tA float64 = 1\n\tC\n)",
    ] {
        assert!(written(refused).is_err(), "{refused}");
    }
}

#[test]
fn a_go_constant_never_wraps() {
    let source =
        "package p\n\nconst huge = 1 << 70\n\nfunc f(n int) int { return n + huge/2>>66 + ^0 }\n";
    let text = model("a.go", source, "f", None).expect("a model");
    assert!(
        text.contains("((Int.tdiv (1 * 2 ^ 70) 2) >>> 66)") && text.contains("(-0 - 1)"),
        "{text}"
    );
}

#[test]
fn a_pointer_is_read_again_after_a_loop_changes_it() {
    let source = "package p\n\ntype S struct{ A int }\n\nfunc f(p, q *S, n int) int {\n\tr := p\n\tt := r.A\n\tfor i := 0; i < n; i++ {\n\t\tt += r.A\n\t\tr = q\n\t}\n\treturn t + p.A + p.A\n}\n";
    let text = model("a.go", source, "f", None).expect("a model");
    assert_eq!(text.matches("← r\n").count(), 2, "{text}");
    assert_eq!(text.matches("← p\n").count(), 1, "{text}");
}

#[test]
fn what_a_pointer_hides_is_refused() {
    let source = include_str!("../../../tests/fixtures/model/pointers/code.go");
    for (name, why) in [
        ("grow", "through a pointer"),
        ("Grown", "through a pointer"),
        ("last", "the type of the field `next`"),
        ("same", "does not compare two pointers"),
        ("copied", "the type of the field `Tag`"),
        ("with", "cannot model the field `mu`"),
    ] {
        let refusal = model("code.go", source, name, None).expect_err(name);
        assert!(refusal.what.contains(why), "{name}: {}", refusal.what);
    }
}

#[test]
fn a_text_that_formal_cannot_read_exactly_is_refused() {
    let refused = [
        (
            "a.go",
            "package p\nfunc f(xs []int) int {\n\tx := 0\n\tfor _, x = range xs {\n\t}\n\treturn x\n}\n",
        ),
        (
            "a.go",
            "package p\nfunc f(xs []int) int {\n\ti := 0\n\tfor i = range xs {\n\t}\n\treturn i\n}\n",
        ),
        (
            "a.go",
            "package p\nimport s \"strings\"\nfunc f(a string) bool { return s.HasPrefix(a, \"x\") }\n",
        ),
        (
            "a.go",
            "package p\nimport \"example.com/strings\"\nfunc f(a string) bool { return strings.HasPrefix(a, \"x\") }\n",
        ),
        (
            "a.go",
            "package p\nimport \"strings\"\ntype T struct { A int }\nfunc f(a string, strings T) bool { return strings.HasPrefix(a, \"x\") }\n",
        ),
        (
            "a.go",
            "package p\nfunc f(xs []int) []int { return xs[:2] }\n",
        ),
        (
            "a.go",
            "package p\nfunc f(s string) string { return string(len(s)) }\n",
        ),
        (
            "a.go",
            "package p\ntype string int\nfunc f(s string) string { return s }\n",
        ),
        (
            "a.go",
            "package p\nimport \"strings\"\nfunc f(s string) string { return strings.ToLower(s) }\n",
        ),
        ("a.py", "def f(s: str) -> str:\n    return s[::2]\n"),
        ("a.py", "def f(s: str) -> str:\n    return s[1:3:2]\n"),
        ("a.py", "def f(s: str) -> str:\n    return f'{s}'\n"),
        (
            "a.py",
            "def f(s: str) -> str:\n    return s + '\\N{DASH}'\n",
        ),
        ("a.py", "def f(s: str) -> str:\n    return s + '\\d'\n"),
        ("a.py", "def f(s: str) -> str:\n    return s + '\\ud800'\n"),
        ("a.py", "def f(s: str) -> str:\n    return s.strip('x')\n"),
        ("a.py", "def f(s: str) -> str:\n    return s.lower()\n"),
        (
            "a.py",
            "def ord(s): return 1\ndef f(s: str) -> int:\n    return ord(s)\n",
        ),
        (
            "a.py",
            "enumerate = 3\ndef f(s: str) -> int:\n    for i, c in enumerate(s):\n        return i\n    return 0\n",
        ),
        ("a.py", "def f(s: str, n: int) -> str:\n    return s * n\n"),
        ("a.rs", "fn f(s: &str) -> usize { c\"ab\".count_bytes() }"),
        (
            "a.rs",
            "struct String { x: i64 }\nfn f(s: String) -> i64 { 1 }",
        ),
    ];
    let accepted: Vec<&str> = refused
        .into_iter()
        .filter(|(file, source)| model(file, source, "f", None).is_ok())
        .map(|(_, source)| source)
        .collect();
    assert!(accepted.is_empty(), "{accepted:#?}");
}

#[test]
fn the_escapes_of_a_text_keep_their_meaning() {
    for (file, source, text) in [
        (
            "a.rs",
            "fn f() -> String { String::from(\"a\\\n   b\\0\\u{1F600}\") }",
            "\"ab\\u0000😀\".toList",
        ),
        (
            "a.rs",
            "fn f() -> String { String::from(r#\"a\\n\"b\"#) }",
            "\"a\\\\n\\\"b\".toList",
        ),
        (
            "a.py",
            "def f() -> str:\n    return '\\101\\x41\\u0041' '''B'''\n",
            "\"AAAB\".toList",
        ),
        (
            "a.py",
            "def f() -> str:\n    return ''\n",
            "([] : List Char)",
        ),
        (
            "a.go",
            "package p\nfunc f() string { return \"\\101\\x41\\377\" }\n",
            "([65, 65, 255] : List Int)",
        ),
        (
            "a.go",
            "package p\nfunc f() string { return `a\\n` }\n",
            "(Lang.ascii \"a\\\\n\")",
        ),
    ] {
        let written =
            model(file, source, "f", None).unwrap_or_else(|why| panic!("{source}: {why}"));
        assert!(written.contains(text), "{source}\n{written}");
    }
}

#[test]
fn an_error_that_formal_cannot_follow_is_refused() {
    let head = "package p\nimport \"errors\"\nvar ErrA = errors.New(\"a\")\n";
    let accepted: Vec<&str> = [
        "func f(err error) bool { return err == ErrA }",
        "func f(err error) string { return err.Error() }",
        "func f(err error) bool { return errors.Is(err, ErrA) }",
        "func g() { ErrA = nil }\nfunc f() error { return ErrA }",
        "func f() (n int, err error) {\n\tdefer func() { err = nil }()\n\treturn 1, ErrA\n}",
    ]
    .into_iter()
    .filter(|source| model("a.go", &format!("{head}{source}\n"), "f", None).is_ok())
    .collect();
    assert!(accepted.is_empty(), "{accepted:#?}");
}

#[test]
fn a_go_function_reads_the_other_files_of_its_package() {
    let own = "package p\n\nfunc f(s Span) int { return width(s) + Zero }\n";
    let other = "package p\n\ntype Span struct{ Low, High int }\n\nconst Zero = 7\n\nfunc width(s Span) int { return s.High - s.Low }\n\nfunc g(s Span) int { return other(s) }\n";
    let read = |others: &[&str], name: &str| {
        let others: Vec<(String, String)> = others
            .iter()
            .enumerate()
            .map(|(at, text)| (format!("{at}.go"), (*text).to_string()))
            .collect();
        model_with("a.go", own, &others, name, None)
    };
    let text = read(&["package p\n", other], "f").expect("a model");
    assert!(
        text.contains("def width (input : Span)") && text.contains("+ 7"),
        "{text}"
    );
    assert!(read(&[other], "g").is_err(), "g is not in the asked file");
    let changed = other.replace("s.High - s.Low", "s.High / len(s)");
    let why = read(&["package p\n", &changed], "f").expect_err("no model");
    assert_eq!(
        (why.file.as_deref(), why.line),
        (Some("1.go"), Some(7)),
        "{why}"
    );
    let own_min = "package p\n\nfunc min(a, b int) int { return a }\n";
    let small = "package p\n\nfunc f(a int) int { return min(a, 3) }\n";
    let others = [("b.go".to_string(), own_min.to_string())];
    let why = model_with("a.go", small, &others, "f", None).expect_err("no model");
    assert!(why.what.contains("`min` a meaning of its own"), "{why}");
    assert!(together("a.go", own, "b.go", other));
    assert!(!together("a.go", own, "b_test.go", other));
    assert!(!together("a.go", own, "b.go", "package p_test\n"));
    assert!(!together("a.rs", "", "b.rs", ""));
}

#[test]
fn a_go_import_counts_only_in_its_own_file() {
    let own = "package p\n\nimport \"example.com/strings\"\n\nfunc f(s string) bool { return strings.HasPrefix(s, \"a\") }\n";
    let others = [(
        "b.go".to_string(),
        "package p\n\nimport \"strings\"\n".to_string(),
    )];
    assert!(model_with("a.go", own, &others, "f", None).is_err());
}

#[test]
fn a_name_that_two_embedded_types_could_hold_is_refused() {
    let head = "package p\nimport \"sync\"\ntype A struct { N int }\ntype B struct { A }\n";
    let refused = [
        "type T struct { sync.Mutex; B }\nfunc f(t T) int { return t.N }",
        "type T struct { M map[int]int; B }\ntype U struct { T }\nfunc f(u U) int { return u.M }",
        "type C struct { N int }\ntype T struct { A; C }\nfunc f(t T) int { return t.N }",
        "type K int\ntype L K\nfunc (k K) up() K { return k + 1 }\nfunc f(l L) K { return l.up() }",
        "type T struct { *B }\nfunc f(t T) int { t.N = 3; return t.N }",
        "func f(b []byte) bool { return b == nil }",
        "func g() []byte { return nil }\nfunc f() bool { return g() == nil }",
        "func f(b []byte) bool { return nil != b }",
    ];
    let accepted: Vec<&str> = refused
        .into_iter()
        .filter(|source| model("a.go", &format!("{head}{source}\n"), "f", None).is_ok())
        .collect();
    assert!(accepted.is_empty(), "{accepted:#?}");
    for source in [
        "type T struct { sync.Mutex; A }\nfunc f(t T) int { return t.N }",
        "type T struct { B; N bool }\nfunc f(t T) bool { return t.N }",
    ] {
        let written = model("a.go", &format!("{head}{source}\n"), "f", None);
        assert!(written.is_ok(), "{source}: {written:?}");
    }
}

#[test]
fn a_go_file_of_another_platform_stays_out() {
    let own = "package p\n";
    assert!(together("a.go", own, "b_linux.go", own));
    assert!(!together("a.go", own, "b_windows.go", own));
    assert!(!together(
        "a.go",
        own,
        "b.go",
        "//go:build !linux\n\npackage p\n"
    ));
    assert!(!together("a_windows.go", own, "b.go", own));
}

#[test]
fn a_method_does_not_hide_a_builtin_function() {
    let head = "package p\ntype T struct { N int }\n";
    let method = format!(
        "{head}func (t T) len() int {{ return t.N }}\nfunc f(s string) int {{ return len(s) }}\n"
    );
    assert!(model("a.go", &method, "f", None).is_ok());
    let own = format!(
        "{head}func len(s string) int {{ return 7 }}\nfunc f(s string) int {{ return len(s) }}\n"
    );
    assert!(model("a.go", &own, "f", None).is_err());
}

#[test]
fn a_list_that_two_names_can_hold_is_never_changed() {
    let accepted: Vec<&str> = SHARED
        .iter()
        .filter(|(file, source)| model(file, source, "f", None).is_ok())
        .map(|(_, source)| *source)
        .collect();
    assert!(accepted.is_empty(), "{accepted:#?}");
    let reason = "another name can hold the list that this line changes";
    let others: Vec<String> = SHARED
        .iter()
        .filter_map(|(file, source)| model(file, source, "f", None).err())
        .filter(|refusal| refusal.what != reason)
        .map(|refusal| refusal.to_string())
        .collect();
    assert!(others.is_empty(), "{others:#?}");
}

#[test]
fn a_list_that_the_function_made_can_change() {
    for (file, source) in [
        (
            "a.py",
            "def f(n: int) -> list[int]:\n    xs = [n]\n    ys = xs + [2]\n    xs.append(3)\n    xs[-1] = 4\n    return xs + ys\n",
        ),
        (
            "a.go",
            "package p\nfunc f(xs []int) []int {\n\tvar out []int\n\tfor i, x := range xs {\n\t\tout = append(out, x, i)\n\t}\n\treturn out\n}\n",
        ),
        (
            "a.go",
            "package p\nfunc f(xs []int) []int {\n\tout := make([]int, len(xs))\n\tfor i := range xs {\n\t\tout[i] += xs[i]\n\t}\n\treturn out\n}\n",
        ),
        (
            "a.go",
            "package p\nfunc g(d []byte, x byte) []byte { return append(d, x) }\nfunc f(d []byte, s string) []byte {\n\td = append(d, s...)\n\td = g(d, 7)\n\treturn append(d, '.')\n}\n",
        ),
        (
            "a.rs",
            "fn f(v: Vec<i64>) -> Vec<i64> { let mut v = v; v[0] = 1; v[1] += 2; v }",
        ),
    ] {
        let written = model(file, source, "f", None);
        assert!(written.is_ok(), "{source}{written:?}");
    }
}

#[test]
fn a_list_whose_size_or_type_formal_cannot_read_is_refused() {
    for (file, source) in [
        (
            "a.py",
            "def f(n: int) -> int:\n    s = 'ab'\n    s[0] = 'c'\n    return n\n",
        ),
        (
            "a.go",
            "package p\nfunc f(ys []byte) int {\n\tb := []byte(ys)\n\tb[0] = 2\n\treturn int(ys[0])\n}\n",
        ),
        (
            "a.go",
            "package p\nfunc f(n int) int {\n\txs := make([]int, n)\n\treturn len(xs)\n}\n",
        ),
        (
            "a.go",
            "package p\nfunc f(n int) int {\n\txs := make([]int, 0, n)\n\treturn len(xs)\n}\n",
        ),
        (
            "a.go",
            "package p\nfunc f(ys []int) int {\n\txs := make([]int, len(ys)-1)\n\treturn len(xs)\n}\n",
        ),
        (
            "a.go",
            "package p\nfunc f(n int) int {\n\txs := []int{n}\n\treturn cap(xs)\n}\n",
        ),
    ] {
        assert!(model(file, source, "f", None).is_err(), "{source}");
    }
}

const SHARED: &[(&str, &str)] = &[
    (
        "a.py",
        "def f(xs: list[int]) -> list[int]:\n    ys = xs\n    xs += [1]\n    return ys\n",
    ),
    (
        "a.py",
        "def f(xs: list[int]) -> int:\n    xs += [1]\n    return len(xs)\n",
    ),
    (
        "a.py",
        "def f(n: int) -> int:\n    xs = [n]\n    ys = xs\n    ys += [1]\n    return len(xs)\n",
    ),
    (
        "a.py",
        "def f(n: int) -> int:\n    xs = [n]\n    for x in xs:\n        xs += [x]\n        if len(xs) > 5:\n            return 1\n    return 0\n",
    ),
    (
        "a.py",
        "def f(xs: list[int]) -> int:\n    xs[0] = 1\n    return 0\n",
    ),
    (
        "a.py",
        "def f(n: int) -> int:\n    xs = [n]\n    ys, m = xs, 1\n    xs[0] = 2\n    return ys[0]\n",
    ),
    (
        "a.py",
        "def f(n: int) -> int:\n    xs = [n]\n    ys = [xs]\n    xs.append(2)\n    return len(ys[0])\n",
    ),
    (
        "a.py",
        "def f(n: int) -> int:\n    xs = [n]\n    ys = [[0]]\n    ys.append(xs)\n    xs.append(2)\n    return len(ys[1])\n",
    ),
    (
        "a.py",
        "def f(n: int) -> int:\n    g = [[n]]\n    row = g[0]\n    row.append(2)\n    return len(g[0])\n",
    ),
    (
        "a.py",
        "def f(n: int) -> int:\n    g = [[n]]\n    row = g[0]\n    g[0] += [2]\n    return len(row)\n",
    ),
    (
        "a.py",
        "def f(n: int) -> int:\n    g = [[n]]\n    row = g[0]\n    g[0][0] = 2\n    return row[0]\n",
    ),
    (
        "a.py",
        "def f(n: int) -> int:\n    g = [[n], [n]]\n    for row in g:\n        row.append(2)\n    return len(g[0])\n",
    ),
    (
        "a.py",
        "def f(n: int) -> int:\n    xs = [n, 2]\n    for x in xs:\n        xs[1] = 5\n        n += x\n    return n\n",
    ),
    (
        "a.go",
        "package p\nfunc f(xs []int) int {\n\txs[0] = 1\n\treturn xs[0]\n}\n",
    ),
    (
        "a.go",
        "package p\nfunc f(xs []int) int {\n\ta := append(xs, 1)\n\tb := append(xs, 2)\n\treturn a[0] + b[0]\n}\n",
    ),
    (
        "a.go",
        "package p\nfunc f(n int) int {\n\txs := []int{n}\n\ta := append(xs, 1)\n\tb := append(xs, 2)\n\treturn a[1] + b[1]\n}\n",
    ),
    (
        "a.go",
        "package p\nfunc f(n int) int {\n\txs := []int{n}\n\tys := xs\n\txs = append(xs, 1)\n\tys = append(ys, 2)\n\treturn xs[1]\n}\n",
    ),
    (
        "a.go",
        "package p\nfunc f(n int) int {\n\txs := []int{n}\n\tys := xs\n\txs[0] = 1\n\treturn ys[0]\n}\n",
    ),
    (
        "a.go",
        "package p\nfunc f(n int) int {\n\txs := []int{n}\n\tys := xs[0:]\n\txs[0] = 1\n\treturn ys[0]\n}\n",
    ),
    (
        "a.go",
        "package p\nfunc f(n int) int {\n\txs := []int{n, 2}\n\tt := 0\n\tfor _, x := range xs {\n\t\txs[1] = 5\n\t\tt += x\n\t}\n\treturn t\n}\n",
    ),
    (
        "a.go",
        "package p\nfunc f(xs, ys []int) int {\n\txs = append(xs, 1)\n\treturn ys[0]\n}\n",
    ),
    (
        "a.go",
        "package p\ntype T struct { L []int }\nfunc f(xs []int, t T) int {\n\txs = append(xs, 1)\n\treturn t.L[0]\n}\n",
    ),
    (
        "a.go",
        "package p\ntype T struct { L []int }\nfunc f(n int) int {\n\txs := []int{n}\n\tt := T{xs}\n\txs[0] = 2\n\treturn t.L[0]\n}\n",
    ),
    (
        "a.go",
        "package p\ntype T struct { L []int }\nfunc f(n int) int {\n\tt := T{[]int{n}}\n\tu := t\n\tt.L[0] = 2\n\treturn u.L[0]\n}\n",
    ),
    (
        "a.go",
        "package p\nfunc g(d []int, x int) []int { return append(d, x) }\nfunc f(xs []int) int {\n\ta := g(xs, 1)\n\tb := g(xs, 2)\n\treturn a[0] + b[0]\n}\n",
    ),
    (
        "a.go",
        "package p\nfunc g(d []int, x int) []int { return append(d, x) }\nfunc f(n int) int {\n\txs := []int{n}\n\ta := g(xs, 1)\n\tb := g(xs, 2)\n\treturn a[1] + b[1]\n}\n",
    ),
    (
        "a.go",
        "package p\nfunc h(d []int) []int { return d }\nfunc f(ys []int) int {\n\txs := h(ys)\n\txs[0] = 2\n\treturn ys[0]\n}\n",
    ),
    (
        "a.go",
        "package p\ntype B []int\nfunc f(ys []int) int {\n\txs := B(ys)\n\txs[0] = 2\n\treturn ys[0]\n}\n",
    ),
];

fn in_crate(files: &[(&str, &str)], name: &str) -> Result<String, Refusal> {
    let parts: Vec<Part> = files
        .iter()
        .map(|(module, text)| Part {
            file: format!("{module}.rs"),
            text: (*text).to_string(),
            module: module.split("::").map(str::to_string).collect(),
            features: None,
        })
        .collect();
    model_of(&parts, name, None)
}

#[test]
fn a_rust_name_is_the_one_that_its_module_imports() {
    let root = ("k", "pub mod a;\npub mod b;\npub mod c;\n");
    let a = (
        "k::a",
        "pub struct T { pub x: i64 }\nimpl T { pub fn n(&self) -> i64 { self.x + STEP } }\nconst STEP: i64 = 3;\npub fn g(n: i64) -> i64 { n * STEP }\n",
    );
    let b = (
        "k::b",
        "pub struct T { pub y: bool }\nimpl T { pub fn n(&self) -> bool { self.y } }\npub fn g(n: i64) -> i64 { n - 1 }\nconst STEP: i64 = 4;\n",
    );
    let c = (
        "k::c",
        "pub use super::a::{T as U, g};\npub use crate::b::*;\n",
    );
    let own = |text: &'static str| [("k::own", text), root, a, b, c];
    for (text, wanted) in [
        ("use crate::a::T;\nfn f(t: T) -> i64 { t.n() }", "x : Int"),
        ("use crate::b::T;\nfn f(t: T) -> bool { t.n() }", "y : Bool"),
        ("use super::a;\nfn f(t: a::T) -> i64 { a::g(t.x) }", "* 3"),
        ("fn f(n: i64) -> i64 { crate::b::g(n) }", "- 1"),
        ("use crate::c::g;\nfn f(n: i64) -> i64 { g(n) }", "* 3"),
        ("use crate::c::*;\nfn f(t: T) -> bool { t.y }", "y : Bool"),
        ("use crate::a::g as h;\nfn f(n: i64) -> i64 { h(n) }", "* 3"),
        (
            "use crate::a::g;\nfn f(n: i64) -> i64 { g(crate::b::g(n)) }",
            "* 3",
        ),
        (
            "use crate::a::g;\nfn f(n: i64) -> i64 { g(crate::b::g(n)) }",
            "- 1",
        ),
        (
            "use crate::a::g;\nfn f(n: i64) -> i64 { g(crate::b::g(n)) }",
            "← g_2 (",
        ),
        (
            "mod inner { pub fn g(n: i64) -> i64 { n + 9 } }\nuse crate::a::g;\nfn f(n: i64) -> i64 { g(n) }",
            "* 3",
        ),
        (
            "use crate::a::T;\nuse crate::b;\nfn f(t: T, u: b::T) -> i64 { t.x }",
            "input : T × T_2",
        ),
    ] {
        let written = in_crate(&own(text), "f").unwrap_or_else(|why| panic!("{text}: {why}"));
        assert!(written.contains(wanted), "{text}\n{written}");
    }
    for text in [
        "fn f(t: T) -> i64 { t.x }",
        "use other::T;\nfn f(t: T) -> i64 { t.x }",
        "use other::a;\nfn f(n: i64) -> i64 { a::g(n) }",
        "use other::String;\nfn f(s: String) -> String { s }",
        "#[cfg(some_name)]\nuse crate::a::g;\n#[cfg(not(some_name))]\nuse crate::b::g;\nfn f(n: i64) -> i64 { g(n) }",
        "mod inner { pub fn h(n: i64) -> i64 { n + 9 } }\nfn f(n: i64) -> i64 { h(n) }",
        "#[cfg(some_name)]\nmod inner { pub fn h(n: i64) -> i64 { n + 9 } }\nfn f(n: i64) -> i64 { inner::h(n) }",
        "fn f(n: i64) -> i64 { n + STEP }",
    ] {
        let written = in_crate(&own(text), "f");
        assert!(written.is_err(), "{text}\n{written:?}");
    }
}

#[test]
fn a_change_that_the_caller_sees_is_given_back() {
    let head = "struct P { x: i64, l: Vec<i64> }\nimpl P {\n    fn up(&mut self) -> i64 { self.x += 1; self.x }\n    fn put(&mut self, n: i64) { self.l.push(n) }\n}\nfn set(n: &mut i64) { *n = 7; }\nfn peek(n: &i64) -> i64 { *n }\n";
    for (source, wanted) in [
        (
            "fn f(n: &mut i64) -> bool { *n += 1; *n > 3 }",
            "Option (Bool × Int)",
        ),
        (
            "fn f(n: &mut i64) { if *n > 3 { return; } *n = 0; }",
            "Option Int",
        ),
        (
            "fn f(p: &mut P) -> i64 { p.up() + p.up() }",
            "Option (Int × P)",
        ),
        (
            "fn f(mut p: P) -> P { p.put(4); set(&mut p.x); p }",
            "Option P",
        ),
        (
            "fn f(v: Vec<P>) -> i64 { let mut v = v; v[1].up() }",
            "List.set",
        ),
        (
            "fn f(p: &mut P) -> Option<i64> { let n = p.l.first()?; p.x = *n; Some(3) }",
            "return (none, p)",
        ),
        ("fn f(n: &mut i64) { set(n); }", "n := v'"),
        (
            "fn f(p: &mut P) { g(&mut p.l); }\nfn g(v: &mut [i64]) { v.swap(0, 1); }",
            "Lang.swapped",
        ),
        (
            "fn f(p: &mut P) { let (mut a, b) = (p.x, 3); a += b; p.x = a; }",
            "Option P",
        ),
        (
            "fn f(n: &mut i64) -> i64 { let mut old = *n; set(n); old += *n; old }",
            "Option (Int × Int)",
        ),
    ] {
        let written = model("a.rs", &format!("{head}{source}"), "f", None);
        let written = written.unwrap_or_else(|why| panic!("{source}: {why}"));
        assert!(written.contains(wanted), "{source}\n{written}");
    }
    let accepted: Vec<&str> = [
        "fn f(n: &mut i64, k: &mut i64) { let mut m = n; if *k > 1 { m = k; } *m = 1; }",
        "fn f(p: &mut P, k: &mut P) { let mut n = &mut p.x; *n = 1; n = &mut k.x; *n = 2; }",
        "fn f(p: &mut P, c: bool) { let n = if c { &mut p.x } else { &mut p.l[0] }; *n = 1; }",
        "fn f(n: &mut i64, c: bool) { let mut m = if c { n } else { n }; *m = 1; }",
    ]
    .into_iter()
    .filter(|source| model("a.rs", &format!("{head}{source}"), "f", None).is_ok())
    .collect();
    assert!(accepted.is_empty(), "{accepted:#?}");
}

#[test]
fn a_rust_lifetime_or_a_harmless_attribute_changes_no_model() {
    let plain = "struct P { x: i64, s: &str }\nimpl P { fn n(&self, k: &i64) -> i64 { self.x + *k } }\nenum E { A, B }\nfn f(p: &P, e: E) -> i64 { match e { E::A => p.n(&1), E::B => 2 } }";
    let full = "#[must_use = \"it, too\"]\n#[cfg_attr(not(docsrs), repr(C), doc(alias = \"q\"))]\nstruct P<'a> { #[serde(default)] x: i64, s: &'a str }\nimpl<'a> P<'a> { #[inline] fn n<'b>(&'b self, k: &'b i64) -> i64 where 'a: 'b { self.x + *k } }\nenum E { #[default] A, #[doc(hidden)] B }\nfn f(p: &P<'_>, e: E) -> i64 { #[allow(unused)] match e { E::A => p.n(&1), E::B => 2 } }";
    let model =
        |text: &str| model("a.rs", text, "f", None).unwrap_or_else(|why| panic!("{text}: {why}"));
    assert_eq!(model(full), model(plain));
}

#[test]
fn an_attribute_that_can_change_the_code_is_refused() {
    for text in [
        "#[cfg_attr(unix, path = \"b.rs\")]\nfn f(n: i64) -> i64 { n }",
        "#[cfg_attr(unix, cfg(test))]\nfn f(n: i64) -> i64 { n }",
        "#[cfg(some_name)]\nfn f(n: i64) -> i64 { n }",
        "struct P { #[cfg(some_name)] x: i64, y: i64 }\nfn f(p: P) -> i64 { p.y }",
        "fn f(n: i64) -> i64 { #[cfg(some_name)] return 3; n }",
        "fn f(n: i64) -> i64 { match n { #[cfg(some_name)] 3 => 1, _ => 2 } }",
        "#[instrument]\nfn f(n: i64) -> i64 { n }",
    ] {
        assert!(model("a.rs", text, "f", None).is_err(), "{text}");
    }
}

#[test]
fn a_rust_result_is_translated_exactly_or_refused() {
    let head = "#[derive(PartialEq)]\nenum E { Low, High(u8) }\nstruct W;\nfn g(n: u8) -> Result<u8, E> { if n > 9 { Err(E::High(n)) } else { Ok(n) } }\nfn h(n: u8) -> Result<u8, u16> { if n > 9 { Err(3) } else { Ok(n) } }\nimpl From<u16> for E { fn from(n: u16) -> E { E::Low } }\n";
    for (source, wanted) in [
        (
            "fn f(n: u8) -> Result<u8, E> { let m = g(n)?; Ok(m / 2) }",
            "Lang.isBad",
        ),
        (
            "fn f(n: u8) -> Result<(), E> { g(n)?; Ok(()) }",
            "Lang.Result.ok ()",
        ),
        (
            "fn f(n: u8) -> u8 { match g(n) { Ok(3) => 1, Ok(m) => m, Err(E::High(k)) => k, Err(_) => 0 } }",
            "Lang.isGood",
        ),
        ("fn f(n: u8) -> u8 { g(n).unwrap() }", "← Lang.good"),
        ("fn f(n: u8) -> bool { g(n) == Err(E::Low) }", "=="),
        (
            "fn f(n: Option<u8>) -> Result<u8, E> { n.ok_or(E::Low) }",
            "Lang.orBad",
        ),
        (
            "fn f(n: Result<u8, i16>) -> Option<u8> { let m = n.ok()?; Some(m) }",
            "f.valid",
        ),
        (
            "fn f(n: u8, k: &mut u8) -> Result<u8, E> { *k = 1; let m = g(n)?; *k = m; Ok(m) }",
            "default)), k)",
        ),
        (
            "fn f(n: u8) -> u8 { if let Err(E::High(k)) = g(n) { return k; } g(n).unwrap_or(4) }",
            "Lang.goodOr",
        ),
        (
            "fn f(n: u8) -> u8 { let r: Result<u8, E> = g(n); r.is_ok_and(|m| m > 1) as u8 }",
            "Lang.anyGood",
        ),
    ] {
        let written = model("a.rs", &format!("{head}{source}"), "f", None);
        let written = written.unwrap_or_else(|why| panic!("{source}: {why}"));
        assert!(written.contains(wanted), "{source}\n{written}");
    }
    let accepted: Vec<&str> = [
        "fn f(n: u8) -> Option<u8> { let m = g(n)?; Some(m) }",
        "fn f(n: Option<u8>) -> Result<u8, E> { let m = n?; Ok(m) }",
        "fn f(n: u8) -> Result<u8> { Ok(n) }",
        "fn f(n: u8) -> Result<u8, Box<dyn Error>> { let m = g(n)?; Ok(m) }",
        "type Result<T, X> = Option<T>;\nfn f(n: u8) -> Result<u8, E> { None }",
        "fn Ok(n: u8) -> Result<u8, E> { Err(E::Low) }\nfn f(n: u8) -> Result<u8, E> { Ok(n) }",
        "fn f(n: u8) -> u8 { let r: Result<u8, E> = g(n); r.inspect_err(|_| ()).is_ok() as u8 }",
    ]
    .into_iter()
    .filter(|source| model("a.rs", &format!("{head}{source}"), "f", None).is_ok())
    .collect();
    assert!(accepted.is_empty(), "{accepted:#?}");
}

#[test]
fn a_function_in_place_runs_for_the_items_that_the_code_runs_it_for() {
    let late = "cannot tell for which items it runs";
    let moved = "an iterator that a call moves forward";
    let around = "changes a variable of the function around it";
    for (source, why) in [
        (
            "fn f(v: &[i64]) -> bool { v.iter().map(|n| n / 2 + 1).rev().any(|n| n > 3) }",
            late,
        ),
        (
            "fn f(v: &[i64]) -> usize { v.iter().filter(|n| **n + 1 > 3).take(2).count() }",
            late,
        ),
        (
            "fn f(v: &[i64]) -> usize { let w = v.iter().map(|n| n + 1); w.count() }",
            late,
        ),
        (
            "fn f(v: &[i64]) -> bool { let mut w = v.iter(); w.any(|n| *n > 3); w.any(|n| *n > 3) }",
            moved,
        ),
        (
            "fn f(v: &[i64]) -> Option<&i64> { let mut w = v.iter(); w.next(); (w).next() }",
            moved,
        ),
        (
            "fn f(v: &[i64]) -> usize { let mut c = 0; v.iter().filter(|n| { c += 1; **n > c }).rev().count() }",
            around,
        ),
        (
            "fn f(v: &[i64]) -> Vec<(usize, i64)> { let mut c = 0; v.iter().map(|n| { c += 1; *n / c }).enumerate().rev().collect() }",
            around,
        ),
        (
            "fn f(v: &[Option<i64>]) -> usize { v.iter().filter(|Some(n)| *n > 1).count() }",
            "cannot translate",
        ),
        (
            "fn f(v: &[Option<i64>]) -> Option<i64> { v.iter().map(|n| *n).sum() }",
            "match the types",
        ),
        (
            "fn f(v: &[i64]) -> usize { v.iter().map(|n| *n).collect::<BinaryHeap<_>>().len() }",
            "cannot translate",
        ),
        (
            "fn f(v: &[i64]) -> usize { v.iter().map(async |n| *n).count() }",
            "cannot translate",
        ),
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    for (source, wanted) in [
        (
            "fn f(v: &[i64]) -> usize { v.iter().map(|mut n| { n = &3; n }).count() }",
            "let mut n'2 : Int := v'1\n    n'2 := 3\n    return n'2",
        ),
        (
            "fn f(v: &[i64]) -> i64 { for n in v.iter().map(|n| n + 1) { return n; } 3 }",
            "for v'1 in v do",
        ),
        (
            "fn f(v: &[i64]) -> Vec<i64> { v.iter().map(|n| n + 1).rev().collect() }",
            "Lang.eachOrStop",
        ),
        (
            "fn f(v: &[i64]) -> bool { v.iter().any(|n| n + 1 > 3) }",
            "Lang.anyOfOrStop",
        ),
        (
            "fn f(v: &[i64]) -> bool { let t = |n: &i64| *n > 3; v.iter().any(t) }",
            "=> (decide (v'1 > 3))",
        ),
        (
            "fn f(v: &[i64], n: i64) -> usize { v.iter().filter(|n| **n > 1).count() }",
            "fun (v'1 : Int) => (decide (v'1 > 1))",
        ),
        (
            "fn f(v: &[i64]) -> Vec<bool> { v.iter().map(|n| { return *n > 1; }).collect() }",
            "=> (decide (v'1 > 1))",
        ),
    ] {
        let written = model("a.rs", source, "f", None);
        let written = written.unwrap_or_else(|why| panic!("{source}: {why}"));
        assert!(written.contains(wanted), "{source}\n{written}");
    }
}

#[test]
fn a_call_that_changes_a_value_and_an_open_loop_are_followed_or_refused() {
    for (source, why) in [
        (
            "fn f(v: Vec<i64>) -> i64 { 'a: while v.len() > 1 { 'a: loop { break 'a; } } 3 }",
            "cannot translate",
        ),
        (
            "fn f(v: &Vec<i64>) -> i64 { let w = v; w.clear(); 3 }",
            "reference",
        ),
        (
            "fn f(v: Vec<i64>) -> usize { let mut v = v; v.iter().filter(|n| v.pop() == Some(**n)).count() }",
            "around it",
        ),
        (
            "struct S { n: i64 }\nfn f(v: Vec<S>) -> i64 { let mut v = v; v.sort(); 3 }",
            "match the types",
        ),
        (
            "fn f(v: &[i64], n: usize) -> Vec<i64> { vec![1; n] }",
            "needs a size",
        ),
        (
            "fn f(n: i64) -> String { format!(\"{n:>w$}\") }",
            "write a value",
        ),
        (
            "fn f(n: Option<i64>) -> String { format!(\"{n:?}\") }",
            "write a value",
        ),
        (
            "struct S { n: i64 }\nfn f(s: S) -> String { format!(\"{s}\") }",
            "writes a value of this type",
        ),
        (
            "use other::format;\nfn f(n: i64) -> String { format!(\"{n}\") }",
            "format!(",
        ),
        (
            "fn format_(n: &str) -> String { String::new() }\nfn f(n: i64) -> String { format!(\"{n}\") }",
            "format!(",
        ),
        (
            "fn format_args_(n: &str) -> String { String::new() }\nfn f(n: i64) -> String { format_args!(\"{n}\").to_string() }",
            "format_args!(",
        ),
        (
            "struct str { n: i64 }\nfn f(v: Vec<String>) -> usize { v.iter().map(str::len).count() }",
            "cannot translate",
        ),
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    for (source, wanted) in [
        (
            "fn f(n: i64) -> i64 { let mut n = n; while n > 3 { n -= 2; } n }",
            "break",
        ),
        (
            "fn f(n: i64) -> i64 { let mut n = n; loop { if n > 3 { return n; } n += 1; } }",
            "\n  none\n",
        ),
        (
            "fn f(v: &mut Vec<i64>) -> Option<i64> { v.pop() }",
            "return (v'",
        ),
        (
            "fn f(v: &[i64]) -> bool { v.iter().any(|n| { let mut n = *n; while n > 3 { n -= 1; } n == 3 }) }",
            "Lang.anyOfOrStop",
        ),
        (
            "fn f(v: Vec<String>) -> String { v.iter().map(|s| format!(\"<{}>\", format!(\"{s}\"))).collect() }",
            "Lang.flat",
        ),
    ] {
        let written = model("a.rs", source, "f", None);
        let written = written.unwrap_or_else(|why| panic!("{source}: {why}"));
        assert!(written.contains(wanted), "{source}\n{written}");
    }
}

#[test]
fn a_generic_type_an_array_and_a_macro_mean_only_what_the_code_says() {
    let bound = "only when its bound allows one use";
    for (source, why) in [
        (
            "fn f<T: AsRef<str> + Ord>(x: T, y: T) -> bool { x > y }",
            bound,
        ),
        (
            "fn f<T: AsRef<str>, const N: usize>(x: T) -> usize { N }",
            "",
        ),
        ("fn f(x: impl Fn(i64) -> i64) -> i64 { x(1) }", bound),
        (
            "struct S { a: T }\nfn f<T: AsRef<str>>(x: T, s: S) -> usize { s.a.len() }",
            "type of the field `a`",
        ),
        (
            "trait AsRef<T> { fn as_ref(&self) -> &str; }\nfn f<T: AsRef<str>>(x: T) -> usize { x.as_ref().len() }",
            "",
        ),
        (
            "fn f<T: AsRef<str>>(x: T) -> usize where i64: Into<T> { 1 }",
            "",
        ),
        (
            "type R<T> = Result<R<T>, i64>;\nfn f(x: R<i64>) -> i64 { 1 }",
            "",
        ),
        (
            "type R<T, U> = Result<T, U>;\nfn f(x: R<i64>) -> i64 { 1 }",
            "",
        ),
        ("fn f(n: usize) -> [i64; n] { [0; 3] }", ""),
        (
            "fn assert_(b: bool) {}\nfn f(n: i64) -> Vec<i64> { assert!(n > 3); vec![n] }",
            "assert!(",
        ),
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    for (source, wanted) in [
        ("fn f(v: [u8; 4]) -> u8 { v[0] }", "input.length == 4"),
        (
            "struct S { a: [bool; 2] }\nfn f(s: S) -> bool { s.a[0] }",
            ".length == 2",
        ),
        (
            "type R<T> = Result<T, i64>;\nfn f(x: R<bool>) -> R<bool> { x }",
            "Lang.Result Bool Int",
        ),
        ("fn f(n: i64) -> i64 { assert_ne!(n, 3); n }", "none"),
    ] {
        let written = model("a.rs", source, "f", None);
        let written = written.unwrap_or_else(|why| panic!("{source}: {why}"));
        assert!(written.contains(wanted), "{source}\n{written}");
    }
}

#[test]
fn a_read_number_a_linked_type_and_a_choice_of_patterns_are_followed_or_refused() {
    for (source, why) in [
        (
            "fn f(s: &str) -> bool { s.parse::<u8>() == s.parse::<u8>() }",
            "are equal",
        ),
        (
            "fn f(s: &str) -> String { match s.parse::<u8>() { Ok(_) => String::new(), Err(e) => format!(\"{e}\") } }",
            "writes a value of this type",
        ),
        ("fn f(s: &str) -> bool { s.parse::<f64>().is_ok() }", ""),
        (
            "struct S { n: i64 }\nfn f(s: &str) -> bool { s.parse::<S>().is_ok() }",
            "",
        ),
        (
            "struct S { n: i64 }\nimpl S { fn f(&self) -> Self::Item { 3 } }",
            "",
        ),
        (
            "trait T { type A; }\nstruct S { n: i64 }\nimpl T for S { type A = Self::A; fn f(&self) -> Self::A { 3 } }",
            "",
        ),
        ("struct Box<T> { n: T }\nfn f(b: Box<i64>) -> i64 { 3 }", ""),
        (
            "fn f(o: Option<i64>) -> i64 { let v = 1..3; let mut v = v; if v.any(|n| n == 1) { 1 } else { 2 } }",
            "moves forward",
        ),
    ] {
        let name = if source.contains("impl") { "S::f" } else { "f" };
        let refused = refusal("a.rs", source, name);
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    let source = "fn f(o: Option<i64>, p: Option<i64>) -> i64 { match (o, p) { (Some(n), _) | (_, Some(n)) => n, _ => 0 } }";
    let written = model("a.rs", source, "f", None).unwrap_or_else(|why| panic!("{why}"));
    assert_eq!(written.matches("let n : Int").count(), 2, "{written}");
}

#[test]
fn a_name_means_what_the_nearest_function_declares() {
    let outer = "fn g(n: i64) -> i64 { n + 100 }\n";
    for (source, why) in [
        (
            "fn f(n: i64) -> i64 { if n > 1 { use other::g; return g(n); } g(n) }",
            "cannot translate `g_0_",
        ),
        (
            "fn f(n: i64) -> i64 { use other::g; g(n) }",
            "cannot translate `g(n)`",
        ),
        (
            "fn f(n: i64) -> i64 { use other::*; g(n) }",
            "one plain function `g`",
        ),
        (
            "fn f(n: i64) -> i64 { fn h(n: i64) -> i64 { g(n) } fn g(n: i64) -> i64 { f(n) } h(n) }",
            "calls itself",
        ),
        (
            "fn f(s: &str) -> i64 { struct String { n: i64 } let t: String = String { n: 1 }; t.n }",
            "",
        ),
    ] {
        let refused = refusal("a.rs", &format!("{outer}{source}"), "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    for (source, wanted) in [
        (
            "fn f(n: i64) -> i64 { fn g(n: i64) -> i64 { n * 2 } g(n) }",
            "n * 2",
        ),
        (
            "fn f(n: i64) -> i64 { fn h(n: i64) -> i64 { g(n) } h(n) }",
            "n + 100",
        ),
        (
            "fn f(n: i64) -> i64 { fn h(n: i64) -> i64 { fn g(n: i64) -> i64 { n * 2 } g(n) } h(n) }",
            "n * 2",
        ),
    ] {
        let source = format!("{outer}{source}");
        let written = model("a.rs", &source, "f", None);
        let written = written.unwrap_or_else(|why| panic!("{source}: {why}"));
        assert!(written.contains(wanted), "{source}\n{written}");
    }
}

#[test]
fn a_macro_that_formal_rewrites_keeps_its_meaning_and_its_lines() {
    for (source, why) in [
        (
            "fn f(s: &[&str]) -> bool { matches!(s.first(), Some(\"a,b\")) && g(1) }",
            "one plain function `g`",
        ),
        (
            "fn f(n: i64) -> bool { matches!(\n    n,\n    1 | 2\n) &&\n g(n) }",
            "line 5",
        ),
        (
            "struct S { n: i64 }\nfn f(s: S, o: &mut S) { write!(o, \"{}\", s.n); }",
            "",
        ),
        (
            "fn f(o: &mut String, n: Option<i64>) { write!(o, \"{:?}\", n).unwrap(); }",
            "write a value",
        ),
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    let source = "fn f(n: i64, m: i64) -> bool { matches!((n, m), (1, k) | (k, 2) if k > n) }";
    let written = model("a.rs", source, "f", None).unwrap_or_else(|why| panic!("{why}"));
    assert_eq!(written.matches("let k : Int").count(), 4, "{written}");
}

#[test]
fn a_closure_with_a_name_keeps_what_it_held_when_it_was_written() {
    for (source, why) in [
        (
            "fn f(n: i64) -> i64 { let g = |m| m + n; let h = g; h(1) }",
            "cannot translate",
        ),
        (
            "fn g(n: i64) -> i64 { n }\nfn f(v: &[i64]) -> i64 { let w = v.iter().copied().map(g); 3 }",
            "for which items",
        ),
        (
            "fn g(n: &mut i64) { *n = 1; }\nfn f(v: &mut [i64]) { v.iter_mut().for_each(g) }",
            "",
        ),
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    for (source, wanted) in [
        (
            "fn f(v: &[(i64, i64)]) -> i64 { for (mut a, b) in v.iter().copied() { a += b; } 3 }",
            "let v'3 ← (i64 (a'2 + b))\n    a'2 := v'3",
        ),
        (
            "fn f(n: i64) -> i64 { let mut c = 0; let mut g = |m: i64| { c += m; c }; g(n) }",
            "  c := v'",
        ),
        (
            "fn f(n: i64) -> i64 { let mut c = 0; let mut g = |m: i64| { c += m; c }; let c = 3; g(n) / c }",
            "  c := v'",
        ),
        (
            "fn f(n: i64) -> bool { let k = n; let g = |m: i64| m > k; let k = 7; g(k) }",
            "> k))) k'",
        ),
        (
            "fn g(n: i64) -> i64 { n }\nfn f(n: i64) -> bool { { let g = |m: i64| m > n; g(1); } g(n) == 1 }",
            "g (n)",
        ),
        (
            "fn f(o: Option<i64>, v: &[i64]) -> Vec<i64> { o.into_iter().chain(v.iter().copied()).collect() }",
            "Option.toList o",
        ),
        (
            "fn f(o: Option<i64>) -> Option<i64> { o.iter().map(|n| *n).next() }",
            "List.head?",
        ),
    ] {
        let written = model("a.rs", source, "f", None);
        let written = written.unwrap_or_else(|why| panic!("{source}: {why}"));
        assert!(written.contains(wanted), "{source}\n{written}");
    }
}

#[test]
fn a_set_or_a_map_is_read_only_in_an_order_that_the_code_fixes() {
    let order = "changes from run to run";
    for (source, why) in [
        (
            "fn f(s: &HashSet<i64>) -> Vec<i64> { s.iter().copied().collect() }",
            order,
        ),
        (
            "fn f(s: &HashMap<i64, i64>) -> i64 { let mut a = 0; for (k, v) in s { a = k - v; } a }",
            order,
        ),
        (
            "fn f(s: &HashMap<i64, i64>) -> Vec<i64> { s.keys().copied().collect() }",
            order,
        ),
        (
            "fn f(s: &HashSet<i64>, t: &HashSet<i64>) -> Vec<i64> { s.union(t).copied().collect() }",
            order,
        ),
        (
            "#[derive(PartialEq, Eq)]\nstruct S { n: i64 }\nimpl PartialOrd for S { fn partial_cmp(&self, o: &S) -> Option<std::cmp::Ordering> { Some(self.cmp(o)) } }\nimpl Ord for S { fn cmp(&self, o: &S) -> std::cmp::Ordering { o.n.cmp(&self.n) } }\nfn f(s: &BTreeSet<S>) -> usize { s.len() }",
            "order of the keys",
        ),
        (
            "struct HashMap<K, V> { k: K, v: V }\nfn f(s: &HashMap<i64, i64>) -> usize { s.len() }",
            "meaning of its own",
        ),
        (
            "use other::HashMap;\nfn f(s: &HashMap<i64, i64>) -> usize { s.len() }",
            "meaning of its own",
        ),
        (
            "fn f(s: &BTreeSet<usize>) -> Option<&usize> { s.get(&3) }",
            "set.get",
        ),
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    for (source, wanted) in [
        (
            "fn f(v: &[i64]) -> usize { v.iter().map(|n| *n).collect::<HashSet<_>>().len() }",
            "Lang.setOf",
        ),
        (
            "fn f(s: &BTreeSet<i64>) -> usize { s.len() }",
            "(Lang.inOrder input)",
        ),
        (
            "fn f(s: &BTreeMap<i64, i64>) -> usize { s.range(1..=3).count() }",
            "← (Lang.entriesWithin (·.1) s (some 1) (some 3) true)",
        ),
        (
            "fn f(s: &BTreeSet<i64>) -> usize { s.range(..3).count() }",
            "← (Lang.entriesWithin id s none (some 3) false)",
        ),
        (
            "fn f(s: &BTreeMap<i64, i64>) -> i64 { s[&3] }",
            "← (Lang.lookup s 3)",
        ),
    ] {
        let written = model("a.rs", source, "f", None);
        let written = written.unwrap_or_else(|why| panic!("{source}: {why}"));
        assert!(written.contains(wanted), "{source}\n{written}");
    }
}

#[test]
fn a_function_that_calls_itself_is_followed_where_lean_can_define_it() {
    let endless = "calls itself";
    for (source, why) in [
        (
            "fn f(n: i64) -> i64 { g(n) }\nfn g(n: i64) -> i64 { f(n) }",
            endless,
        ),
        (
            "#[derive(PartialEq)]\nstruct S { n: i64 }\nfn f(a: S, b: S) -> bool { a < b }",
            "cannot translate",
        ),
        (
            "struct S { n: i64 }\nimpl PartialOrd for S { fn partial_cmp(&self, o: &S) -> Option<i64> { None } }\nfn f(a: S, b: S) -> bool { a < b }",
            "cannot match the types",
        ),
        (
            "struct S { n: i64 }\nimpl S { const N: i64 = 3; }\nfn f(n: i64) -> i64 { n + N }",
            "`N`",
        ),
        (
            "fn f(n: &str) -> String { format!(\"{n:05}\") }",
            "cannot translate",
        ),
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    for (source, wanted) in [
        (
            "fn f(v: &[i64]) -> i64 { v.iter().map(|_| f(&v[1..])).count(); 3 }",
            "theorem Lang.eachOrStop_monotone",
        ),
        (
            "fn f(n: i64) -> i64 { let mut n = n; while n > 3 { n = f(n - 1); } n }",
            "theorem Lang.Forever_monotone",
        ),
        (
            "fn f(n: i64) -> i64 { if n < 1 { return 0; } f(n - 1) }",
            "partial_fixpoint",
        ),
        (
            "fn f(n: i64) -> Option<i64> { if n < 1 { return None; } f(n - 1) }",
            "← f.run (",
        ),
        (
            "struct S { n: i64 }\nstruct T { n: i64 }\nimpl S { const N: i64 = 3; }\nimpl T { const N: i64 = 4; }\nfn f(n: i64) -> i64 { n + T::N }",
            "(n + 4)",
        ),
    ] {
        let written = model("a.rs", source, "f", None);
        let written = written.unwrap_or_else(|why| panic!("{source}: {why}"));
        assert!(written.contains(wanted), "{source}\n{written}");
    }
}

#[test]
fn a_generic_function_is_copied_for_the_types_of_each_call() {
    for (source, why) in [
        (
            "fn g<T>(x: T, n: u8) -> u8 { if n == 0 { 0 } else { g(Some(x), n - 1) } }\nfn f(n: u8) -> u8 { g(n, n) }",
            "calls itself",
        ),
        (
            "fn g<T>() -> u8 { 3 }\nfn f(n: u8) -> u8 { g() }",
            "the type `T` of this call",
        ),
        (
            "#[derive(Clone)]\nstruct S { n: u8 }\nimpl S { fn clone(&self) -> S { S { n: 0 } } }\nfn g<T: Clone>(x: T) -> T { x.clone() }\nfn f(n: u8) -> u8 { g(S { n }).n }",
            "a function `clone` of its own",
        ),
        (
            "struct S { n: u8 }\nfn g<T: PartialEq>(x: T, y: T) -> bool { x == y }\nfn f(n: u8) -> bool { g(S { n }, S { n }) }",
            "",
        ),
        (
            "trait Ord { fn cmp(&self) -> u8; }\nfn f<T: Ord>(x: T) -> T { x }",
            "a meaning of its own",
        ),
        ("struct T { n: u8 }\nfn f<T>(x: T) -> T { x }", ""),
        (
            "fn f<T>(x: T) -> T where u8: Copy { x }",
            "only when its bound",
        ),
        (
            "fn g<T>(x: T) -> T { x }\nfn f(v: Vec<i64>) -> Vec<i64> { v.into_iter().map(g).collect() }",
            "only when its bound",
        ),
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    for (source, wanted) in [
        (
            "#[derive(Default)]\nstruct P<V> { v: V }\nfn f(n: u8) -> u64 { let p = P::<u8>::default(); (p.v + 250 + n) as u64 }",
            "← (u8 (",
        ),
        (
            "fn g<T: std::ops::Not<Output = T>>(x: T) -> T { !x }\nfn f(n: u8) -> u8 { g(n) }",
            "def g'1 (input : Int)",
        ),
        (
            "fn f<T: Ord>(x: T, y: T) -> bool { x > y }",
            "f, with T = i64 -/",
        ),
        (
            "fn g<T: Ord>(x: T, y: T) -> bool { x > y }\nfn f(a: u8, b: char) -> bool { g(a, 3) && g(b, 'a') && g(a, 4) }",
            "def g'2 ",
        ),
        (
            "struct S { n: i64 }\nimpl S { fn push(self, x: i64) -> i64 { x } }\nfn f(s: S) -> i64 { s.push(1) }",
            "← S_push (s, 1)",
        ),
        (
            "fn g<T>(x: T) -> T { x }\nfn f(n: u8) -> bool { let a = g(3); a == n }",
            "def g'1 ",
        ),
        (
            "fn g<'a, T>(x: &'a T) -> &'a T { x }\nfn f(a: u8) -> u8 { *g(&a) }",
            "def g'1 ",
        ),
    ] {
        let written = model("a.rs", source, "f", None);
        let written = written.unwrap_or_else(|why| panic!("{source}: {why}"));
        assert!(written.contains(wanted), "{source}\n{written}");
        assert!(!written.contains("def g'3 "), "{source}\n{written}");
    }
}

#[test]
fn a_label_a_part_of_a_list_and_an_order_mean_only_what_the_code_says() {
    for (source, why) in [
        (
            "mod result { pub struct Result<T, E> { a: T, b: E } }\nfn f(x: result::Result<i64, i64>) -> i64 { 3 }",
            "",
        ),
        (
            "use std::sync::atomic::Ordering;\nfn f(x: Ordering) -> i64 { 3 }",
            "",
        ),
        (
            "enum Ordering { Less }\nfn f(a: u8, b: u8) -> bool { a.cmp(&b).is_lt() }",
            "",
        ),
        ("static mut N: i64 = 3;\nfn f() -> i64 { N }", ""),
        (
            "static N: std::cell::Cell<i64> = std::cell::Cell::new(3);\nfn f() -> i64 { N.get() }",
            "",
        ),
        (
            "struct S { n: u8 }\nimpl S { fn cmp(&self, o: &S) -> u8 { 3 } }\nfn f(a: u8) -> bool { S { n: a }.cmp(&S { n: 1 }).is_lt() }",
            "",
        ),
        (
            "fn f(x: std::collections::HashSet<i8>) -> i8 { x.into_iter().sum() }",
            "changes from run to run",
        ),
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
}

#[test]
fn a_function_of_a_trait_is_the_one_that_the_language_would_run() {
    let library = "the library of the language may have";
    for (source, why) in [
        (
            "trait B { fn trim_ascii(&self) -> usize { 3 } }\nimpl B for str {}\nfn f(s: &str) -> usize { s.trim_ascii() }",
            library,
        ),
        (
            "trait B { fn len(&self) -> usize; }\nimpl B for u8 { fn len(&self) -> usize { 3 } }\nfn f(n: u8) -> usize { n.len() }",
            "",
        ),
        (
            "trait B { fn count(&self) -> usize; }\nimpl B for [u8] { fn count(&self) -> usize { 3 } }\nfn f(n: &[u8]) -> usize { n.count() }",
            library,
        ),
        (
            "trait B { fn b(&self) -> usize { 3 } }\nfn f(s: &str) -> usize { s.b() }",
            "",
        ),
        (
            "trait B { fn b(&self) -> usize { 3 } }\ntrait C { fn b(&self) -> usize { 4 } }\nimpl B for u8 {}\nimpl C for u8 {}\nfn f(n: u8) -> usize { n.b() }",
            "one plain function",
        ),
        (
            "trait B { fn b(&self) -> usize { 3 } }\nimpl<T: Copy> B for T {}\nfn f(n: u8) -> usize { n.b() }",
            "",
        ),
        (
            "trait B { fn f(&self) -> usize { 3 } }",
            "no type in this code",
        ),
        (
            "trait AsRef<T> { fn a(&self) -> usize; }\nfn f<T: AsRef<str>>(x: T) -> usize { x.as_ref().len() }",
            "a meaning of its own",
        ),
        (
            "trait Ord { fn a(&self) -> usize; }\nfn f<T: Ord>(x: T) -> T { x }",
            "a meaning of its own",
        ),
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    let source = "trait B { fn b(&self) -> usize { 3 } }\nimpl B for u8 {}\nimpl B for str {}\n";
    let written = model("a.rs", source, "B::b", None).expect("a model");
    assert!(
        written.contains("B::b, with Self = u8 -/") || written.contains("B.b, with Self = u8 -/"),
        "{written}"
    );
}

#[test]
fn a_generic_structure_holds_only_the_types_that_the_code_gives_it() {
    for (source, why) in [
        (
            "struct P<T> { x: T }\nimpl P<u8> { fn g(&self) -> u8 { self.x } }\nfn f(n: u16) -> u8 { P { x: n }.g() }",
            "",
        ),
        (
            "struct P<T> { x: T }\nimpl P<u8> { fn g(&self) -> u8 { 1 } }\nimpl P<u16> { fn g(&self) -> u8 { 2 } }\nfn f(n: u16) -> u8 { P { x: n }.g() }",
            "one plain function",
        ),
        (
            "struct P<T> { x: T, y: T }\nfn f(n: u16, m: u8) -> u16 { P { x: n, y: m }.x }",
            "match the types",
        ),
        (
            "enum S<T> { A(T), B }\nfn f(n: u16) -> bool { let s = S::B; match s { S::A(_) => true, S::B => false } }",
            "",
        ),
        (
            "struct P<T> { x: T }\nimpl<T> P<T> { fn max(&mut self, n: T) -> u8 { self.x = n; 1 } }\nfn f(n: u16) -> u16 { let mut p = P { x: n }; p.max(3); p.x }",
            "",
        ),
        (
            "struct P<T> { x: Vec<P<T>>, y: T }\nfn f(p: P<u8>) -> usize { p.x.len() }",
            "field `x`",
        ),
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
}

#[test]
fn a_condition_on_the_build_is_the_one_of_the_default_build() {
    for (source, why) in [
        (
            "#[cfg(feature = \"x\")]\nfn g() -> u8 { 3 }\nfn f() -> u8 { g() }",
            "can change what `g` means",
        ),
        (
            "#[cfg(windows)]\nfn g() -> u8 { 3 }\nfn f() -> u8 { g() }",
            "",
        ),
        (
            "#[cfg(some_name)]\nfn g() -> u8 { 3 }\nfn f() -> u8 { g() }",
            "can change what `g` means",
        ),
        (
            "#[cfg_attr(unix, path = \"b.rs\")]\nfn g() -> u8 { 3 }\nfn f() -> u8 { g() }",
            "can change what `g` means",
        ),
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    let source = "#[cfg(target_os = \"macos\")]\nfn g() -> u8 { 3 }\n#[cfg(not(target_os = \"macos\"))]\nfn g() -> u8 { 4 }\nstruct S { #[cfg(windows)] a: u8, b: u8 }\nfn f(s: S) -> u8 { #[cfg(test)] { return 1; } match s.b { #[cfg(windows)] 1 => 5, #[cfg(unix)] 1 => g(), n => n } }";
    let written = model("a.rs", source, "f", None).expect("a model");
    assert!(
        written.contains("with the default features on Linux x86-64 -/"),
        "{written}"
    );
    assert!(written.contains("return 4"), "{written}");
    for gone in ["return 3", "return 1", "a : Int", "pure 5"] {
        assert!(!written.contains(gone), "{gone}\n{written}");
    }
}

#[test]
fn a_known_condition_picks_the_code_that_the_default_build_holds() {
    let files = |own: &'static str| {
        [
            ("k::own", own),
            ("k", "pub mod a;\npub mod b;\n"),
            ("k::a", "pub fn g(n: i64) -> i64 { n * 3 }\n"),
            ("k::b", "pub fn g(n: i64) -> i64 { n - 1 }\n"),
        ]
    };
    for (source, held, gone) in [
        (
            "#[cfg(unix)]\nuse crate::a::g;\n#[cfg(not(unix))]\nuse crate::b::g;\nfn f(n: i64) -> i64 { g(n) }",
            "n * 3",
            "n - 1",
        ),
        (
            "#[cfg(not(unix))]\nuse crate::a::g;\n#[cfg(unix)]\nuse crate::b::g;\nfn f(n: i64) -> i64 { g(n) }",
            "n - 1",
            "n * 3",
        ),
        (
            "#[cfg(unix)]\nmod inner { pub fn h(n: i64) -> i64 { n + 9 } }\nfn f(n: i64) -> i64 { inner::h(n) }",
            "n + 9",
            "n * 3",
        ),
        (
            "fn f(n: i64) -> i64 { #[cfg(windows)] return n - 5; n + 9 }",
            "n + 9",
            "n - 5",
        ),
        (
            "fn f(n: i64) -> i64 { match n { #[cfg(windows)] 3 => n - 5, _ => n + 9 } }",
            "n + 9",
            "n - 5",
        ),
    ] {
        let written = in_crate(&files(source), "f").expect("a model");
        assert!(written.contains(held), "{source}\n{written}");
        assert!(!written.contains(gone), "{source}\n{written}");
    }
    for source in [
        "#![cfg(windows)]\nfn f(n: i64) -> i64 { n }",
        "#![cfg(some_name)]\nstruct S { n: i64 }\nfn f(n: i64) -> i64 { n }",
        "#![no_implicit_prelude]\nfn f(n: i64) -> i64 { n }",
        "mod inner { #![cfg(windows)] pub fn h(n: i64) -> i64 { n + 9 } }\nfn f(n: i64) -> i64 { inner::h(n) }",
        "fn f(n: i64) -> i64 { #![cfg(windows)] n }",
        "fn f(n: i64) -> i64 { let m = { #![cfg(windows)] n }; m }",
        "#[cfg(windows)]\nfn f(n: i64) -> i64 { n }",
        "#[cfg(windows)]\nmod inner { pub fn h(n: i64) -> i64 { n + 9 } }\nfn f(n: i64) -> i64 { inner::h(n) }",
    ] {
        assert!(in_crate(&files(source), "f").is_err(), "{source}");
    }
}

#[test]
fn a_case_named_alone_is_the_one_the_file_imports() {
    let files = |own: &'static str| {
        [
            ("k::own", own),
            ("k", "pub mod a;\npub mod b;\n"),
            (
                "k::a",
                "#[derive(PartialEq)]\npub enum E { X, Y }\npub enum G { X, Z }\n",
            ),
            ("k::b", "pub use super::a::E::*;\n"),
        ]
    };
    for source in [
        "use crate::a::E;\nuse crate::a::E::*;\nfn f(e: E) -> i64 { match e { X => 1, Y => 2 } }",
        "use crate::a::E;\nuse crate::b::*;\nfn f(e: E) -> i64 { match e { X => 1, Y => 2 } }",
        "use crate::a::E;\nfn f(e: E) -> i64 { use crate::a::E::{X as A, Y as B}; match e { A => 1, B => 2 } }",
        "use crate::a::E;\nuse crate::b as held;\nfn f(e: E) -> i64 { match e { held::X => 1, _ => 2 } }",
        "use crate::a::E;\nfn f(e: E) -> i64 { if e == crate::b::X { return 1; } match e { E::X => 1, E::Y => 2 } }",
        "use crate::a::{E, G};\nuse G::*;\nfn f(e: E) -> i64 { use E::*; match e { X => 1, Y => 2 } }",
    ] {
        let written = in_crate(&files(source), "f").expect(source);
        assert!(written.contains("E.isX"), "{source}\n{written}");
        assert!(!written.contains("G.isX"), "{source}\n{written}");
    }
    for source in [
        "use crate::a::E;\nuse crate::a::G::*;\nuse crate::a::E::*;\nfn f(e: E) -> i64 { match e { X => 1, Y => 2 } }",
        "use crate::a::E;\nuse crate::a::E::*;\nconst X: E = E::Y;\nfn f(e: E) -> i64 { match e { X => 1, _ => 2 } }",
        "use crate::a::E;\nuse crate::a::G::*;\nfn f(e: E) -> i64 { match e { X => 1, _ => 2 } }",
        "use crate::a::G::*;\nfn f(n: i64) -> bool { use other::E::*; let x = X; x == X }",
        "use crate::a::G::*;\nfn f(n: i64) -> bool { use other::X; let x = X; x == X }",
    ] {
        assert!(in_crate(&files(source), "f").is_err(), "{source}");
    }
}

#[test]
fn a_kept_range_keeps_where_it_starts_and_ends() {
    for (source, why) in [
        (
            "struct Range { start: usize, end: usize }\nfn f(n: usize) -> usize { let r = 0..n; r.end }",
            "",
        ),
        (
            "use std::ops::Range;\nfn f(r: Range<bool>) -> bool { r.start }",
            "",
        ),
        ("fn f(n: u32) -> usize { let r = 0..n; r.len() }", ""),
        (
            "fn f(s: &[u8], n: u32) -> usize { let r = 0..n; s[r].len() }",
            "",
        ),
        (
            "fn f(n: usize) -> usize { let r = 0..n; r.step(); r.end }",
            "",
        ),
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    for (source, held) in [
        (
            "fn f(s: &[u8], n: usize) -> usize { let r = 4..n; s[r].len() }",
            "Lang.cut ",
        ),
        (
            "fn f(s: &str, n: usize) -> bool { let r = 4..n; s[r].is_empty() }",
            "Lang.cutText ",
        ),
        (
            "fn f(n: usize) -> usize { let r = 4..n; r.end }",
            "Range.mk 4 n",
        ),
        (
            "fn f(n: usize) -> usize { let mut total = 0; for i in 0..n { total += i; } total }",
            "for v'1 in (Lang.range 0 n)",
        ),
    ] {
        let written = model("a.rs", source, "f", None).expect(source);
        assert!(written.contains(held), "{source}\n{written}");
    }
}

#[test]
fn a_value_taken_out_of_its_place_leaves_the_right_one() {
    for (source, why) in [
        (
            "use std::mem;\nfn f(c: char) -> char { let mut c = c; mem::take(&mut c); c }",
            "default value",
        ),
        (
            "use std::mem;\nenum E { A, B }\nfn f(n: u8) -> u8 { let mut e = E::B; mem::take(&mut e); n }",
            "default value",
        ),
        (
            "struct S { n: u8 }\nfn f(n: u8) -> u8 { S::default().n }",
            "default value",
        ),
        (
            "struct S { n: u8 }\nimpl S { fn a(&mut self) -> &mut Self { self.n = 1; self } }\nfn f(n: u8) -> u8 { let mut s = S { n }; s.a().n = 3; s.n }",
            "",
        ),
        (
            "struct S { n: u8 }\nimpl S { fn a(&mut self) -> &mut Self { self.n = 1; self } }\nfn f(n: u8) -> u8 { let mut s = S { n }; let t = s.a(); t.n = 3; s.n }",
            "",
        ),
        (
            "struct S { n: u8 }\nimpl S { fn a(&mut self, t: &mut Self) -> &mut Self { if self.n > 1 { return self; } self } }\nfn f(n: u8) -> u8 { let mut s = S { n }; s.a(&mut S { n }); s.n }",
            "",
        ),
        (
            "mod cmp { pub fn min(a: u8, b: u8) -> u8 { 9 } pub fn min(a: u8) -> u8 { a } }\nfn f(n: u8) -> u8 { cmp::min(n, 3) }",
            "one plain function",
        ),
        (
            "use std::mem;\nmod a { pub mod mem { } }\nfn f(n: u8) -> u8 { let mut n = n; mem::take(&mut n) }",
            "",
        ),
        ("use other::min;\nfn f(n: u8) -> u8 { min(n, 3) }", ""),
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    let own = "struct S { n: u8 }\nimpl S { fn default() -> S { S { n: 7 } } }\nfn f(n: u8) -> u8 { S::default().n }";
    let written = model("a.rs", own, "f", None).expect("a model");
    assert!(
        written.contains("S.mk (7)") || written.contains("S_default"),
        "{written}"
    );
    for (own, held) in [
        (
            "mod mem { pub fn take(n: &mut u8) -> u8 { *n = 5; 6 } }\nfn f(n: u8) -> u8 { let mut n = n; mem::take(&mut n); n }",
            "take (",
        ),
        (
            "mod cmp { pub fn min(a: u8, b: u8) -> u8 { a } }\nfn f(n: u8) -> u8 { cmp::min(n, 3) }",
            "min' (",
        ),
    ] {
        let written = model("a.rs", own, "f", None).expect("a model");
        assert!(
            written.contains(held) && !written.contains("Lang.lesser"),
            "{written}"
        );
    }
}

#[test]
fn a_change_through_a_kept_reference_is_refused() {
    for (source, why) in [
        (
            "fn f(x: Option<u8>) -> Option<u8> { let mut x = x; let r = x.get_or_insert(3); *r = 5; x }",
            "",
        ),
        (
            "fn f(x: Option<u8>) -> Option<u8> { let mut x = x; *x.get_or_insert(3) += 1; x }",
            "",
        ),
        (
            "enum E { A, B }\nfn f(x: Option<u8>) -> E { x.map_or_default(|n| E::A) }",
            "default value",
        ),
        (
            "#[derive(Debug)]\nenum E { #[error(\"no\")] A(#[from] G), B }\nstruct G { n: u8 }\nfn g(n: u8) -> Result<u8, G> { Err(G { n }) }\nfn f(n: u8) -> Result<u8, E> { let m = g(n)?; Ok(m) }",
            "match the types",
        ),
        (
            "#[derive(Debug)]\nenum E { #[error(\"no\")] A, B }\nfn f(e: E) -> String { e.to_string() }",
            "",
        ),
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    let source = "#[derive(Debug)]\nenum E { #[error(\"no {0}\")] A(u8), B }\nfn f(n: u8) -> Result<u8, E> { if n > 3 { return Err(E::A(n)); } Ok(n) }";
    assert!(model("a.rs", source, "f", None).is_ok());
}

#[test]
fn a_name_can_say_which_function_it_means() {
    let source = "use std::fmt;\nmod a { pub fn g(n: u8) -> u8 { n } }\nmod b { pub fn g(n: u8) -> u8 { n / 2 } pub struct S { n: u8 } impl S { pub fn g(&self) -> u8 { 7 } } }\nfn h(n: u8) -> u8 { fn g(n: u8) -> u8 { n / 3 } g(n) }\nstruct T { n: u8 }\nimpl fmt::Display for T { fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { f.write_str(\"a\") } }\nimpl fmt::Debug for T { fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result { f.write_str(\"b\") } }\n";
    for (name, held) in [
        ("b::g", Some("2")),
        ("b::S", None),
        ("a::g", Some("return n\n")),
        ("b::S::g", Some("return 7")),
        ("S::g", Some("return 7")),
        ("h::g", Some("3")),
        ("T::Debug::fmt", Some("b")),
        ("Display::fmt", Some("a")),
    ] {
        let written = model("a.rs", source, name, None);
        let Some(held) = held else {
            assert!(written.is_err(), "{name}");
            continue;
        };
        let written = written.expect(name);
        assert!(written.contains(held), "{name}\n{written}");
    }
    let refused = refusal("a.rs", source, "g");
    assert!(
        refused.ends_with("4 functions named `g`: a.g, b.g, b.S.g, h.g"),
        "{refused}"
    );
    let refused = refusal("a.rs", source, "T::fmt");
    assert!(refused.ends_with("T.Display.fmt, T.Debug.fmt"), "{refused}");
}

#[test]
fn a_bound_of_the_crate_uses_the_functions_of_that_trait() {
    let both = "trait M { fn a(&self) -> u8; fn b(&self) -> u8 { 5 } }\ntrait O { fn b(&self) -> u8; }\nstruct S { n: u8 }\n";
    for (rest, why) in [
        (
            "impl M for S { fn a(&self) -> u8 { 1 } }\nimpl S { fn b(&self) -> u8 { 9 } }\nfn f<T: M>(t: T) -> u8 { t.b() }",
            "of its own",
        ),
        (
            "impl M for S { fn a(&self) -> u8 { 1 } }\nimpl O for S { fn b(&self) -> u8 { 9 } }\nfn f<T: M>(t: T) -> u8 { t.b() }",
            "of its own",
        ),
        (
            "impl M for S { fn a(&self) -> u8 { 1 } }\nimpl S { fn b(&self) -> u8 { 9 } }\nfn g<T: M>(t: T) -> u8 { t.b() }\nfn f(n: u8) -> u8 { g(S { n }) }",
            "of its own",
        ),
        ("fn f<T: M>(t: T) -> u8 { t.a() }", "no type in this code"),
        ("fn f<T: other::M>(t: T) -> u8 { t.a() }", ""),
        (
            "impl M for S { fn a(&self) -> u8 { 1 } }\nfn f<T: M + O>(t: T) -> u8 { t.a() }",
            "a meaning of its own",
        ),
        (
            "fn f<T: IntoIterator<Item = S>>(t: T) -> u8 { 3 }",
            "allows one use",
        ),
    ] {
        let refused = refusal("a.rs", &format!("{both}{rest}"), "f");
        assert!(refused.contains(why), "{rest}\n{refused}");
    }
    let source = format!(
        "{both}impl M for S {{ fn a(&self) -> u8 {{ self.n }} }}\nfn f<T: M>(t: T) -> u8 {{ t.a() / t.b() }}"
    );
    let written = model("a.rs", &source, "f", None).expect("a model");
    assert!(
        written.contains("/-- code: a.rs f, with T = S -/"),
        "{written}"
    );
}

#[test]
fn a_size_that_formal_cannot_work_out_is_refused() {
    for source in [
        "mod mem { pub fn size_of<T>() -> usize { 9 } }\nfn f() -> usize { mem::size_of::<u8>() }",
        "fn size_of<T>() -> usize { 9 }\nfn f() -> usize { size_of::<u8>() }",
        "struct S { n: u8 }\nfn f() -> usize { size_of::<S>() }",
        "fn f() -> usize { size_of::<&u8>() }",
        "type R = &'static u8;\nfn f() -> usize { size_of::<R>() }",
        "fn g<T>(x: T) -> usize { size_of::<T>() }\nfn f(n: u8) -> usize { g(&n) }",
        "use other::u8;\nfn f() -> usize { size_of::<u8>() }",
        "struct u8 { a: u16 }\nfn f() -> usize { size_of::<u8>() }",
        "fn f() -> usize { size_of::<Box<u8>>() }",
        "const N: usize = 3 - 4;\nfn f(x: [u8; N]) -> u8 { x[0] }",
        "const N: usize = 4 / 0;\nfn f(x: [u8; N]) -> u8 { x[0] }",
        "const N: usize = N;\nfn f(x: [u8; N]) -> u8 { x[0] }",
        "const fn n() -> usize { 3 }\nfn f(x: [u8; n()]) -> u8 { x[0] }",
        "#[cfg(some_name)]\nconst N: usize = 3;\n#[cfg(not(some_name))]\nconst N: usize = 4;\nfn f(x: [u8; N]) -> u8 { x[0] }",
        "fn f(n: u8) -> u8 { let mut n = n; let r; r = &mut n; *r = 3; n }",
        "fn f(n: u8) -> u8 { let g; g = |m: u8| m / 2; g(n) }",
    ] {
        refusal("a.rs", source, "f");
    }
}

#[test]
fn a_room_or_a_blanket_function_that_formal_cannot_follow_is_refused() {
    let blanket =
        "trait D { fn d(&self) -> u8; }\nimpl<T: AsRef<str>> D for T { fn d(&self) -> u8 { 3 } }\n";
    for (source, why) in [
        ("fn f(n: usize) -> Vec<u8> { Vec::with_capacity(n) }".to_string(), "comes from a length"),
        ("fn f(n: usize) -> String { String::with_capacity(n) }".to_string(), "comes from a length"),
        ("fn f(x: &[u8], n: usize) -> Vec<u8> { x.repeat(n) }".to_string(), "comes from a length"),
        (format!("{blanket}fn f(x: &str) -> u8 {{ x.d() }}"), "every type that a bound allows"),
        (format!("{blanket}struct T {{ n: u8 }}\nfn f(t: T) -> u8 {{ t.d() }}"), ""),
        ("struct String { n: u8 }\nimpl String { fn len(self) -> usize { 3 } }\nfn f(x: Option<String>) -> usize { x.map_or(0, String::len) }".to_string(), ""),
    ] {
        let refused = refusal("a.rs", &source, "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
}

#[test]
fn a_model_that_changes_the_case_of_letters_follows_the_tables_of_rust() {
    let source = "fn f(s: &str) -> String { s.to_uppercase() }";
    let written = model("a.rs", source, "f", None).expect("a model");
    assert!(
        written.starts_with("import Formal.Unicode\n\nnamespace F\n"),
        "{written}"
    );
    assert!(written.contains("(Formal.Unicode.upper s)"), "{written}");
    let plain = model("a.rs", "fn f(s: &str) -> bool { s.is_empty() }", "f", None);
    assert!(plain.expect("a model").starts_with("namespace F\n"));
}

#[test]
fn an_own_clone_or_deref_is_refused_only_where_the_code_uses_it() {
    let types = "#[derive(PartialEq)]\nstruct S { n: u8 }\nimpl Clone for S { fn clone(&self) -> S { S { n: 0 } } }\n#[derive(PartialEq)]\nstruct D { n: u8 }\nimpl std::ops::Deref for D { type Target = u8; fn deref(&self) -> &u8 { &7 } }\n#[derive(Clone)]\nstruct Two { s: S }\n";
    for (source, why) in [
        (
            "fn f(s: S) -> u8 { s.clone().n }",
            "`S` has a function `clone`",
        ),
        (
            "fn f(s: Two) -> u8 { s.clone().s.n }",
            "`S` has a function `clone`",
        ),
        (
            "fn f(s: Option<&S>) -> u8 { s.cloned().map_or(1, |s| s.n) }",
            "`S` has a function `clone`",
        ),
        (
            "fn f(s: &[S]) -> usize { s.to_vec().len() }",
            "`S` has a function `clone`",
        ),
        (
            "fn f(s: S) -> usize { vec![s; 3].len() }",
            "`S` has a function `clone`",
        ),
        (
            "fn g(s: &S) -> S { s.clone() }\nfn f(s: S) -> u8 { g(&s).n }",
            "`S` has a function `clone`",
        ),
        ("fn f(s: &S) -> u8 { let g = S::clone; g(s).n }", ""),
        ("fn f(d: D) -> u8 { *d }", ""),
        (
            "fn f(a: D, b: D) -> bool { *a == *b }",
            "`D` has a function `deref`",
        ),
        ("fn f(d: D) -> u8 { let x: &u8 = &d; x / 2 }", ""),
        ("fn f(d: D) -> u8 { d.count_ones() as u8 }", ""),
    ] {
        let refused = refusal("a.rs", &format!("{types}{source}"), "f");
        assert!(refused.contains(why), "{source}\n{refused}");
    }
    for source in [
        "fn f(s: S) -> u8 { s.n / 2 }",
        "fn f(d: &D) -> u8 { d.n / 2 }",
        "fn f(n: u8) -> bool { S { n } == S { n: 3 } }",
    ] {
        let written = model("a.rs", &format!("{types}{source}"), "f", None);
        assert!(written.is_ok(), "{source}\n{written:?}");
    }
    let own = model("a.rs", types, "S::clone", None).expect("a model");
    assert!(own.contains("n := 0"), "{own}");
}

#[test]
fn a_parameter_that_is_a_pattern_is_taken_apart_first() {
    let source = "#[derive(PartialEq, PartialOrd)]\nstruct S { n: u8 }\nimpl S { fn max(&self) -> u8 { 3 } }\nfn f((a, b): (u8, u8)) -> u8 { a }";
    let written = model("a.rs", source, "f", None).expect("a model");
    assert!(
        written.contains("let a : Int := first'.1") && written.contains("return a\n"),
        "{written}"
    );
    for source in [
        "fn f((a, b): &mut (u8, u8)) -> u8 { *a = 3; *b }",
        "fn f(&mut (ref mut a, b): &mut (u8, u8)) -> u8 { *a = 3; b }",
    ] {
        refusal("a.rs", source, "f");
    }
}

#[test]
fn a_lazy_chain_that_formal_cannot_follow_is_refused() {
    let source = "fn f(v: Option<i64>, k: i64) -> i64 { v.map_or_else(|| k, |n| n + 1) }";
    let written = model("a.rs", source, "f", None).expect("a model");
    assert!(written.contains("(fun (_ : Unit) => some ("), "{written}");
    let source = "fn f(v: &[i64]) -> Option<i64> { v.iter().map(|n| n + 1).find(|n| *n > 3) }";
    let written = model("a.rs", source, "f", None).expect("a model");
    assert!(written.contains("(Lang.after (fun"), "{written}");
    for source in [
        "fn f(x: &[u8]) -> Option<(usize, u8)> { x.iter().map(|i| 9 / i).enumerate().find(|(_, i)| *i > 2) }",
        "fn f(x: &[u8]) -> Option<usize> { x.iter().map(|i| 9 / i).position(|i| i > 2) }",
        "fn f(x: &[u8]) -> Option<usize> { let mut n = 0; x.iter().map(|i| { n += 1; i / n }).position(|i| i > 2) }",
        "fn f(x: Vec<u8>) -> usize { let mut x = x; x.iter().for_each(|i| x.push(*i)); x.len() }",
        "fn f(x: &[u8]) -> Option<u8> { let mut it = x.iter().map(|i| 9 / i); it.next(); it.next() }",
        "enum E { A, B }\nfn f(x: Option<E>) -> E { x.unwrap_or_default() }",
        "fn f(x: &[u8]) -> (Option<Vec<u8>>, u8) { let v = x.iter().map(|i| if *i == 0 { None } else { Some(9 + i) }).collect(); (v, 1) }",
        "fn f(x: &[u8]) -> Option<Vec<u8>> { x.iter().map(|i| if *i == 0 { None } else { Some(9 + i) }).rev().collect() }",
        "fn f(x: &[u8]) -> Option<Vec<(usize, u8)>> { x.iter().map(|i| 9 + i).enumerate().map(|(n, i)| if i == 9 { None } else { Some((n, i)) }).collect() }",
    ] {
        refusal("a.rs", source, "f");
    }
}

#[test]
fn a_function_that_a_call_receives_is_followed_or_refused() {
    let head = "fn g(n: u8, f: impl Fn(u8) -> u8) -> u8 { f(n) }\n";
    for source in [
        "struct S { h: fn(u8) -> u8 }\nfn f(n: u8, s: S) -> u8 { g(n, s.h) }",
        "fn f(n: u8, h: impl Fn(u8) -> u8) -> u8 { h(n) }",
        "fn f<F: Fn(u8) -> u8>(n: u8, h: F) -> u8 { g(n, h) }",
        "fn f(n: u8) -> u8 { g(n, |i| f(i)) }",
        "fn h(n: u8, f: impl Fn(u8) -> u8) -> u8 { if n > 3 { f(n) } else { h(n + 1, f) } }\nfn f(n: u8) -> u8 { h(n, |i| i / 2) }",
        "struct S;\nimpl std::fmt::Display for S { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.pad(\"a\") } }\nfn f() -> String { S.to_string() }",
        "struct S;\nimpl std::fmt::Debug for S { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, \"a\") } }\nfn f() -> String { S.to_string() }",
        "struct S;\nimpl std::fmt::Display for S { fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { write!(f, \"a\") } }\nfn f() -> String { format!(\"{S:>4}\", S = S) }",
    ] {
        refusal("a.rs", &format!("{head}{source}"), "f");
    }
    let source = "fn f(n: u8, k: u8) -> u8 { g(n, |i| i / 2 + k) }";
    let written = model("a.rs", &format!("{head}{source}"), "f", None).expect("a model");
    assert!(
        written.contains("(held'0'0 : Int)") || written.contains("held'0'0 : Int"),
        "{written}"
    );
}

#[test]
fn a_value_turns_into_another_type_only_through_what_the_code_writes() {
    let head = "enum E { Low, High(u8) }\nstruct W { n: u8 }\nfn g(n: u8) -> Result<u8, u16> { if n > 9 { Err(3) } else { Ok(n) } }\n";
    for source in [
        "fn f(n: u8) -> Result<u8, E> { let m = g(n)?; Ok(m) }",
        "impl W { fn from(n: u16) -> W { W { n: 1 } } }\nfn f(n: u8) -> Result<u8, W> { let m = g(n)?; Ok(m) }",
        "fn f(n: u8) -> u8 { let m = n.into(); m }",
        "fn f(n: u8) -> E { n.into() }",
        "impl From<String> for W { fn from(s: String) -> W { W { n: 3 } } }\nstruct V { w: W }\nfn f(s: String) -> V { V { w: s.into() } }",
        "trait Into { fn into(self) -> u64; }\nimpl Into for u8 { fn into(self) -> u64 { 7 } }\nfn f(n: u8) -> u64 { let m: u64 = n.into(); m }",
    ] {
        let source = format!("{head}{source}");
        let refused = refusal("a.rs", &source, "f");
        assert!(!refused.is_empty(), "{source}");
    }
    let source = "struct T { s: String }\nfn f(s: impl Into<String>) -> T { T { s: s.into() } }";
    assert!(model("a.rs", source, "f", None).is_ok());
    let source = "impl From<u16> for E { fn from(n: u16) -> E { E::Low } }\nimpl From<u8> for E { fn from(n: u8) -> E { E::High(n) } }\nfn f(n: u8) -> Result<u8, E> { let m = g(n)?; if m > 3 { return Err(m.into()); } Ok(m) }";
    let written = model("a.rs", &format!("{head}{source}"), "f", None).expect("a model");
    assert!(
        written.contains("E_from'u16") && written.contains("E_from'u8"),
        "{written}"
    );
}

#[test]
fn a_part_of_a_list_and_a_moving_closure_change_only_what_they_own() {
    for source in [
        "fn f(x: &[u8]) -> (Vec<u8>, u8) { let mut n = 0; let v = x.iter().map(move |i| { n += 1; *i / 2 + n }).collect(); (v, n) }",
        "fn f(x: &[u8]) -> Vec<u8> { let x = x.to_vec(); let y = &mut x[1..]; y[0] = 1; x }",
        "fn f(x: &mut [u8]) { let mut y = &mut x[1..]; y = &mut x[2..]; y[0] = 1; }",
        "fn f(s: String) -> String { let mut s = s; s[1..].make_ascii_uppercase(); s }",
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(!refused.is_empty(), "{source}");
    }
}

#[test]
fn a_place_found_by_a_changing_call_is_read_once_or_refused() {
    let head = "fn next(i: &mut usize) -> usize { *i += 1; *i }\nfn bump(n: &mut u8) { *n = 7; }\n";
    for source in [
        "fn f(x: Vec<u8>) -> Vec<u8> { let mut x = x; let mut i = 0; bump(&mut x[next(&mut i)]); x }",
        "fn f(x: Vec<u8>) -> Vec<u8> { let mut x = x; let mut i = 0; std::mem::swap(&mut x[next(&mut i)], &mut 3); x }",
        "fn f(x: Vec<u8>) -> u8 { let mut x = x; let mut i = 0; std::mem::replace(&mut x[next(&mut i)], 3) }",
    ] {
        let refused = refusal("a.rs", &format!("{head}{source}"), "f");
        assert!(refused.contains("found by a call"), "{source}\n{refused}");
    }
    for source in [
        "fn f(x: Vec<Vec<u8>>) -> Vec<Vec<u8>> { let mut x = x; let mut i = 0; x[next(&mut i)].push(1); x }",
        "fn f(x: Vec<Vec<u8>>) -> Vec<Vec<u8>> { let mut x = x; let mut i = 0; x[next(&mut i)].reverse(); x }",
        "fn f(x: Vec<u8>) -> Vec<u8> { let mut x = x; let mut i = 0; x[next(&mut i)] += 1; x }",
    ] {
        let written = model("a.rs", &format!("{head}{source}"), "f", None).expect("a model");
        assert_eq!(
            written.matches("← next (i)").count(),
            1,
            "{source}\n{written}"
        );
    }
}

#[test]
fn a_named_closure_reads_and_changes_the_right_variables() {
    for source in [
        "fn f(n: u8) -> u8 { let mut n = n; let mut g = move || { n += 1; n }; g(); g() }",
        "fn f(n: &str) -> Option<char> { n.parse().ok() }",
        "struct P { n: u8 }\nimpl std::str::FromStr for P { type Err = u8; fn from_str(s: &str) -> Result<P, u8> { Err(3) } }\nfn f(n: &str) -> Option<P> { n.parse().ok() }",
        "fn f(x: &[u8]) -> Option<[u16; 2]> { x.try_into().ok() }",
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(!refused.is_empty(), "{source}");
    }
}

#[test]
fn a_type_that_holds_itself_is_modelled_where_its_equality_can_be_written() {
    for source in [
        "struct A { b: Option<Box<B>> }\nstruct B { a: Vec<A> }\nfn f(a: &A) -> usize { a.b.as_ref().map_or(0, |b| b.a.len()) }",
        "struct A { m: Vec<Option<A>> }\nfn f(a: &A) -> usize { a.m.len() }",
        "struct A<T> { n: T, m: Vec<A<T>> }\nfn f(a: &A<u8>) -> usize { a.m.len() }",
        "enum A { N, M(Vec<(u8, A)>) }\nfn f(a: &A) -> bool { matches!(a, A::N) }",
    ] {
        let refused = refusal("a.rs", source, "f");
        assert!(!refused.is_empty(), "{source}");
    }
    for (source, wanted) in [
        (
            "struct L { next: Option<Box<L>> }\nfn f(b: L) -> bool { b.next.is_some() }",
            "instance : DecidableEq L",
        ),
        (
            "enum T { N, M(Box<T>, Box<T>) }\nfn f(b: T) -> bool { matches!(b, T::N) }",
            "deriving DecidableEq",
        ),
    ] {
        let written = model("a.rs", source, "f", None).expect("a model");
        assert!(written.contains(wanted), "{source}\n{written}");
    }
}

#[test]
fn a_macro_of_the_code_replaces_the_one_of_the_library() {
    for (source, wanted) in [
        (
            "macro_rules! assert { ($a:expr) => { }; }\nfn f(n: i64) -> Vec<i64> { assert!(n > 3); vec![n] }",
            "  let n : Int := input\n  return [n]",
        ),
        (
            "macro_rules! matches { ($a:expr, $b:pat) => { true }; }\nfn f(n: i64) -> bool { matches!(n, 1) }",
            "  let n : Int := input\n  return true",
        ),
        (
            "macro_rules! up { ($a:ident) => { $a += 1; }; }\nfn f(n: i64) -> (i64, i64) { let mut m = n; up! { m } (m, 1) }",
            "return (m, 1)",
        ),
        (
            "macro_rules! kept { ($a:expr) => {{ let n = 1; $a + n }}; }\nfn f(n: i64) -> i64 { kept!(n) }",
            "(n + n_m",
        ),
        (
            "macro_rules! format { ($a:tt) => { String::new() }; }\nfn f(n: i64) -> String { format!(\"{n}\") }",
            "  let n : Int := input\n  return []",
        ),
        ("fn f() -> i64 { loop { break 3; } }", ":= 3\n    break"),
    ] {
        let written = model("a.rs", source, "f", None);
        let written = written.unwrap_or_else(|why| panic!("{source}: {why}"));
        assert!(written.contains(wanted), "{source}\n{written}");
    }
    for source in [
        "macro_rules! g { ($a:literal) => { 1 }; }\nfn f(n: i64) -> i64 { g!(n) }",
        "macro_rules! g { ($a:expr) => { g!($a) }; }\nfn f(n: i64) -> i64 { g!(n) }",
        "macro_rules! g { ($a:expr) => { h!($a) }; }\nfn f(n: i64) -> i64 { g!(n) }",
        "fn f(n: i64) -> i64 { 'a: { loop { if n > 3 { break; } break 'a 1; } } }",
    ] {
        let written = model("a.rs", source, "f", None);
        assert!(
            written.is_err(),
            "{source}\n{}",
            written.unwrap_or_default()
        );
    }
}

#[test]
fn a_future_counts_only_where_the_code_waits_for_it() {
    let own = "async fn g(x: u8) -> u8 { x / 2 }\n";
    for source in [
        "async fn f(x: u8) -> u8 { g(x); x }",
        "async fn f(x: u8) -> u8 { let y = g(x); if x > 3 { return 0; } y.await }",
        "async fn f(x: u8) -> u8 { let y = g(x); if x > 3 { y.await } else { 1 } }",
        "async fn f(x: u8) -> bool { let y = g(x); x > 3 && y.await > 3 }",
        "async fn f(x: u8) -> u8 { let y = g(x); let y = 3; y }",
        "async fn f(x: u8) -> u8 { tokio::spawn(g(x)).await.unwrap() }",
        "async fn f(x: u8) -> u8 { tokio::select! { y = g(x) => y } }",
        "async fn f(x: u8) -> Vec<u8> { [x].iter().map(|y| g(*y)).collect() }",
        "async fn f(x: u8) -> u8 { let mut y = x; async move { y += 1; }.await; y }",
        "async fn f(x: u8) -> u8 { h(x).await }\nfn h(x: u8) -> impl Future<Output = u8> { g(x) }",
    ] {
        let written = model("a.rs", &format!("{own}{source}"), "f", None);
        assert!(
            written.is_err(),
            "{source}\n{}",
            written.unwrap_or_default()
        );
    }
}

fn open(source: &str, name: &str) -> Result<String, Refusal> {
    let part = Part {
        file: "a.rs".to_string(),
        text: source.to_string(),
        module: Vec::new(),
        features: None,
    };
    open_model(&[part], name, None)
}

#[test]
fn a_call_outside_the_file_is_one_that_lean_knows_nothing_about() {
    let cases = [
        (
            "fn f(s: &str) -> bool { regex::matches(s) }",
            "opaque regex_matches (n : Int) (x0 : (List Char)) : Option Bool",
        ),
        (
            "fn f(r: &regex::Regex, s: &str) -> bool { r.is_match(s) }",
            "structure regex_Regex where\n  id : Nat",
        ),
        (
            "fn f(s: &str) -> std::io::Result<usize> { let t = std::fs::read_to_string(s)?; Ok(t.len()) }",
            "Lang.Result.error",
        ),
        (
            "trait T { fn area(&self) -> u8; }\nfn f(v: &dyn T) -> u8 { v.area() }",
            "def dyn_T_area",
        ),
        (
            "fn f(g: impl Fn(u8) -> bool, n: u8) -> bool { g(n) && g(n) }",
            "Fn_u8_bool_call outside' g n",
        ),
        (
            "fn f(v: &[u8], g: impl Fn(&u8) -> bool) -> usize { v.iter().filter(g).count() }",
            "for v'2 in v do",
        ),
        (
            "fn f(o: Option<u8>) -> Option<bool> { o.map(|n| odd::is(n)) }",
            "Option.isSome",
        ),
    ];
    for (source, held) in cases {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
        assert!(
            model.contains("which no file here holds") || model.contains("Nothing here says how"),
            "{source}\n{model}"
        );
        assert!(!model.contains("/-- code: "), "{source}\n{model}");
        assert!(
            model.contains("outside' := (Lang.afterCall outside' \""),
            "{source}\n{model}"
        );
        assert!(
            strict(source).is_err(),
            "the strict reading takes it too: {source}"
        );
    }
}

fn strict(source: &str) -> Result<String, Refusal> {
    strict_of(source, "f")
}

fn strict_of(source: &str, name: &str) -> Result<String, Refusal> {
    model("a.rs", source, name, None)
}

#[test]
fn a_call_outside_the_file_that_could_change_a_value_of_the_code_never_leaves_it_as_it_was() {
    let sources = [
        "fn f(v: &mut Vec<u8>) { other::sort(v); }",
        "fn f() -> u8 { let mut n = 1u8; other::set(&mut n); n }",
        "fn f() -> u8 { let mut n = 1u8; other::run(|| n = 2); n }",
        "fn f(s: &str) -> usize { let mut t = s.to_string(); t.weird(); t.len() }",
        "struct S { n: u8 }\nfn f(s: &mut S) -> u8 { other::set(s); s.n }",
        "struct S { n: u8 }\nfn f(s: &mut S) -> u8 { other::set(&mut s.n); s.n }",
        "fn f(v: &mut [u8]) -> u8 { v.iter_mut().for_each(|x| other::set(x)); v[0] }",
        "fn f() -> u8 { let mut n = 1u8; let p = &mut n; other::set(p); n }",
        "fn f(o: Option<&mut u8>) -> bool { other::set(o) }",
        "struct H<'a> { n: &'a mut u8 }\nfn f() -> u8 { let mut k = 1u8; let h = H { n: &mut k }; other::set(h); k }",
        "struct S { n: u8 }\nfn f(s: &mut S) -> u8 { match s { S { n } => other::set(n) } s.n }",
        "fn f(o: &mut Option<u8>) -> Option<u8> { if let Some(n) = o { other::set(n) } *o }",
        "fn f(o: &mut Option<u8>) -> Option<u8> { o.as_mut().map(|n| other::set(n)); *o }",
        "fn f(v: &mut Vec<u8>) -> usize { for x in v.iter_mut() { other::set(x) } v.len() }",
        "fn f(v: &mut Vec<u8>) -> usize { other::set((1, v)); v.len() }",
        "fn f(v: &mut Vec<u8>) -> usize { other::set(if v.len() > 1 { v } else { v }); v.len() }",
        "fn f(o: &mut Option<u8>) -> Option<u8> { let p = o; other::set(p); *p }",
    ];
    let mut taken = Vec::new();
    for source in sources {
        if let Ok(model) = open(source, "f")
            && !overwrites(&model)
        {
            taken.push(format!("{source}\n{model}"));
        }
    }
    assert!(taken.is_empty(), "{}", taken.join("\n\n"));
}

fn overwrites(model: &str) -> bool {
    model.lines().any(|line| {
        let set = line.trim().split_once(" := ");
        set.is_some_and(|(name, from)| {
            let mut parts = from.split("v'").skip(1).map(|part| {
                let part = part.trim_start_matches(|letter: char| letter.is_ascii_digit());
                part.strip_prefix('.')
                    .is_some_and(|at| at.starts_with(|letter: char| letter.is_ascii_digit()))
            });
            !name.contains(' ') && name != "outside'" && parts.any(|part| part)
        })
    })
}

/// How often `model` gives `name` a value that nothing tells, because unknown code can still hold a
/// reference to it.
fn renewed(model: &str, name: &str) -> usize {
    let asked = format!("← (f_{name} outside' {name})");
    model.lines().filter(|line| line.contains(&asked)).count()
}

#[test]
fn an_open_model_is_the_strict_one_when_nothing_is_outside() {
    let sources = [
        "fn f(v: &[u8]) -> usize { v.iter().filter(|x| **x > 3).count() }",
        "fn f(o: Option<u8>) -> Option<u8> { let mut n = 1u8; let r = o.map(|x| { n = 2; x / 2 }); if n == 2 { r } else { None } }",
    ];
    for source in sources {
        let strict = model("a.rs", source, "f", None).expect(source);
        assert_eq!(strict, open(source, "f").expect(source), "{source}");
    }
}

#[test]
fn a_function_given_to_outside_code_shows_all_that_it_reads() {
    let cases = [
        (
            "fn f(n: u8, s: &str) -> u8 { let mut k = 1u8; k = n / 2; other::run(1, |x| x == k) }",
            "(other_run outside' 1 k)",
        ),
        (
            "fn f(n: u8, s: &str) -> u8 { other::run(|| format!(\"{n}\")) }",
            "← (other_run outside' n)",
        ),
        (
            "fn f(n: u8, s: &str) -> u8 { other::run(|| n + 1) }",
            "← (other_run outside' n)",
        ),
        (
            "fn f(n: u8) -> u8 { let g = |x: u8| x / n; other::run(|x| g(x)) }",
            "← (other_run outside' n)",
        ),
    ];
    for (source, held) in cases {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
    }
    let refused = [
        "fn f(n: u8) -> u8 { let mut k = n; other::run(|x| k = x); k }",
        "fn f(v: &mut Vec<u8>) -> u8 { other::run(|x| v.push(x)) }",
        "fn f(v: &mut Vec<u8>) -> u8 { other::run(|x| other::set(v)) }",
        "fn f(v: &mut Vec<u8>) -> usize { let g = || v.clear(); other::run(g); v.len() }",
    ];
    for source in refused {
        if let Ok(model) = open(source, "f")
            && !overwrites(&model)
        {
            panic!("{source}\n{model}");
        }
    }
}

#[test]
fn a_helper_that_formal_cannot_translate_is_one_that_it_knows_nothing_about() {
    let odd = "let odd = || { hidden!(); 1 }; odd();";
    let cases = [
        (
            format!("fn g(x: u8) -> u8 {{ {odd} x }}\nfn f(x: u8) -> u8 {{ g(x) }}"),
            "opaque g.any (n : Int) (x0 : Int) : Option (Int)",
        ),
        (
            format!(
                "fn g(v: &mut Vec<u8>, k: u8) {{ {odd} v.push(k); }}\nfn f(v: &mut Vec<u8>) -> usize {{ g(v, 3); v.len() }}"
            ),
            "v := v'1.1",
        ),
        (
            format!(
                "struct S {{ n: u8 }}\nimpl S {{ fn g(&mut self) -> bool {{ {odd} self.n = 3; true }} }}\nfn f(s: &mut S) -> u8 {{ s.g(); s.n }}"
            ),
            "s := v'1.2.1",
        ),
    ];
    for (source, held) in &cases {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
        assert!(
            model.contains("formal could not translate it: line"),
            "{source}\n{model}"
        );
        assert!(!model.contains("/-- code: "), "{source}\n{model}");
        assert!(strict(source).is_err(), "{source}");
    }
    let refused = [
        format!(
            "struct K<'a> {{ v: &'a mut Vec<u8> }}\nimpl<'a> K<'a> {{ fn new(v: &'a mut Vec<u8>) -> Self {{ {odd} K {{ v }} }} fn go(&mut self) {{ {odd} self.v.clear(); }} }}\nfn f(v: &mut Vec<u8>) -> usize {{ let mut k = K::new(v); k.go(); v.len() }}"
        ),
        format!(
            "struct K<'a> {{ v: &'a mut Vec<u8> }}\nimpl K<'_> {{ fn go(&mut self) {{ {odd} self.v.clear(); }} }}\nfn g(v: &mut Vec<u8>) -> K {{ {odd} K {{ v }} }}\nfn f(v: &mut Vec<u8>) -> usize {{ let mut k = g(v); k.go(); v.len() }}"
        ),
        format!(
            "struct K<'a> {{ v: &'a mut Vec<u8> }}\nimpl K<'_> {{ fn go(&mut self) {{ {odd} self.v.clear(); }} }}\nfn f(v: &mut Vec<u8>) -> usize {{ let mut k = K {{ v }}; k.go(); v.len() }}"
        ),
        format!(
            "struct K<'a> {{ v: &'a mut Vec<u8> }}\nimpl K<'_> {{ fn go(&mut self) {{ {odd} self.v.clear(); }} }}\nfn f(k: &mut K) -> usize {{ k.go(); k.v.len() }}"
        ),
        format!(
            "fn g(v: &mut Vec<u8>) -> other::Drain<u8> {{ {odd} v.drain(..) }}\nfn f(v: &mut Vec<u8>) -> usize {{ let k = g(v); drop(k); v.len() }}"
        ),
        format!(
            "fn g(v: &mut Vec<u8>) -> &mut u8 {{ {odd} &mut v[0] }}\nfn f(v: &mut Vec<u8>) -> usize {{ *g(v) = 3; v.len() }}"
        ),
        format!(
            "struct K<'a> {{ v: &'a mut Vec<u8> }}\nfn g<'a>(v: &'a mut Vec<u8>) -> K<'a> {{ {odd} K {{ v }} }}\nfn f(v: &mut Vec<u8>) -> usize {{ let k = g(v); k.v.clear(); v.len() }}"
        ),
        format!(
            "fn g(h: impl FnMut(u8)) {{ {odd} h(3); }}\nfn f(x: u8) -> u8 {{ let mut n = x; g(|k| n = k); n }}"
        ),
        format!("fn f(x: u8) -> u8 {{ {odd} x }}"),
    ];
    for source in &refused {
        if let Ok(model) = open(source, "f")
            && !overwrites(&model)
        {
            panic!("{source}\n{model}");
        }
    }
}

#[test]
fn a_part_that_formal_cannot_translate_gets_what_it_reads_and_changes_what_it_can() {
    let cases = [
        (
            "fn f(n: u8) -> u8 { let k = n / 2; let z = async { k }; k + 1 }",
            "(f_line_1 outside' k)",
        ),
        (
            "fn f(n: u8) -> u8 { if n > 3 { std::process::exit(1) } n }",
            "v'1 ← (f_line_1 outside')",
        ),
        (
            "struct K<'a> { v: &'a mut Vec<u8> }\nfn f(k: &K) -> usize { hidden(k); k.v.len() }",
            "structure K where\n  v : List Int",
        ),
        (
            "fn f(v: &mut Vec<u8>) -> usize { v.select_nth_unstable(1); v.len() }",
            "v := v'1.2",
        ),
        (
            "fn f(v: Vec<u8>) -> Vec<u8> { let mut w = v; w.select_nth_unstable(1); let u = w; u }",
            "w := v'1.2",
        ),
    ];
    for (source, held) in cases {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
        assert!(model.contains("Nothing here says how"), "{source}\n{model}");
        assert!(strict(source).is_err(), "{source}");
    }
    let g = "fn g(n: &mut u8) -> &mut u8 { n }\n";
    let refused = [
        "fn f(n: u8) -> bool { let mut k = n; let t = async { k = 3; }; k == 3 }".to_string(),
        format!("{g}fn f(n: u8) -> u8 {{ let mut k = n; let p = g(&mut k); *p = 3; k }}"),
        format!("{g}fn f(n: u8) -> u8 {{ let mut k = n; let p = {{ g(&mut k) }}; *p = 3; k }}"),
        format!(
            "{g}fn f(n: u8) -> u8 {{ let mut k = n; let p = if n > 1 {{ g(&mut k) }} else {{ return 1 }}; *p = 3; k }}"
        ),
        "fn f(n: u8) -> u8 { let mut k = n; let p = &mut k; let z = async { *p = 3; }; k }"
            .to_string(),
        "fn f(n: u8) -> u8 { hidden!(n); n }".to_string(),
        "fn f(n: u8) -> u8 { let g = |x: u8| async { x }; let z = g(n); n }".to_string(),
        "fn f(o: &mut Vec<u8>) -> usize { let i = o.weird_mut(); i.clear(); o.len() }".to_string(),
        "fn f(o: &mut Vec<u8>) -> usize { if let Some(x) = o.weird_mut() { *x = 3; } o.len() }"
            .to_string(),
        "fn f(o: &mut Vec<u8>) -> usize { for x in o.weird_mut() { *x = 3; } o.len() }".to_string(),
        "struct S { n: u8 }\nfn f(s: &mut S) -> u8 { let r = s.weird(); r.push(3); s.n }"
            .to_string(),
    ];
    for source in &refused {
        if let Ok(model) = open(source, "f")
            && !overwrites(&model)
        {
            panic!("{source}\n{model}");
        }
    }
}

#[test]
fn an_unknown_answer_can_refer_to_a_changed_value_only_when_nothing_runs_after_it() {
    let types = "struct S { n: u8 }\nstruct H<'a> { v: &'a mut Vec<u8>, n: u8 }\n";
    let told = "Its answer can refer to a value that it changes";
    let cases = [
        ("fn f(s: &mut S) -> u8 { hidden(s); s.n }", false),
        (
            "fn f(s: &mut S, t: &mut S) -> u8 { hidden(s, t); s.n }",
            false,
        ),
        ("fn f(s: &mut S) -> other::Guard { hidden(s) }", true),
        (
            "fn f(s: &mut S) -> other::Guard { let x: other::Guard = hidden(s); s.n = 3; x }",
            false,
        ),
        (
            "fn f(s: &mut S, n: u8) -> other::Guard { if n > 3 { hidden(s) } else { other::plain() } }",
            true,
        ),
        (
            "fn f(w: &mut other::Scope, k: &mut u8) -> bool { w.add(k) }",
            false,
        ),
        (
            "fn f<'a>(w: &mut other::Scope<'a>, k: &'a mut u8) -> bool { w.add(k) }",
            true,
        ),
        (
            "fn f(w: &mut other::Scope, k: &mut u8) { w.add(k); w.run(); }",
            false,
        ),
        (
            "fn f(p: &mut H, q: &mut S) -> u8 { hidden(p, q); p.n }",
            false,
        ),
    ];
    for (source, keeps) in cases {
        let source = format!("{types}{source}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(overwrites(&model), "{source}\n{model}");
        assert_eq!(model.contains(told), keeps, "{source}\n{model}");
    }
    let refused =
        ["fn f(s: &mut S, n: u8) -> other::Guard { if n > 3 { return f(s, n - 1); } hidden(s) }"];
    for source in refused {
        let source = format!("{types}{source}");
        if let Ok(model) = open(&source, "f") {
            panic!("{source}\n{model}");
        }
    }
}

#[test]
fn a_bound_that_ends_or_starts_with_a_lifetime_leaves_the_rest_of_the_file_readable() {
    let bounds = [
        "impl Fn() -> u8 + Send + 'static",
        "impl Fn() -> u8 + 'static + Send",
        "impl Fn() -> u8 + 'a + Send + 'a",
        "Box<dyn Fn() -> u8 + 'a>",
    ];
    for bound in bounds {
        let source = format!(
            "struct S {{ n: u8 }}\nimpl S {{ fn g<'a>(&'a self) -> {bound} {{ hidden() }} \
             fn f(&self) -> u8 {{ self.n }} }}"
        );
        let model = strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("return self.n"), "{source}\n{model}");
    }
}

#[test]
fn a_type_with_its_own_meaning_of_a_function_is_one_that_formal_knows_nothing_about() {
    let deref = "struct P { t: String }\nimpl std::ops::Deref for P { type Target = str; fn deref(&self) -> &str { &self.t } }\n";
    let clone = "struct C { n: u8 }\nimpl Clone for C { fn clone(&self) -> C { C { n: 0 } } }\n";
    let cases = [
        format!("{deref}fn f(p: &P) -> usize {{ let t: &str = &*p; t.len() }}"),
        format!("{deref}impl P {{ fn f(&self) -> bool {{ (*self).is_empty() }} }}"),
        format!("{clone}fn f(c: &C) -> u8 {{ let d = c.clone(); d.n }}"),
        format!("{clone}fn f(c: Vec<C>) -> Vec<C> {{ c.clone() }}"),
    ];
    for source in &cases {
        assert!(strict(source).is_err(), "{source}");
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(
            model.contains("of its own, which formal knows nothing about"),
            "{source}\n{model}"
        );
        assert!(model.contains("A model of"), "{source}\n{model}");
    }
}

#[test]
fn the_code_in_a_comment_of_a_model_cannot_end_the_comment() {
    let source = "fn f(n: u8) -> u8 { let t = async { n -/* x */ 1 }; n }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
    let ends = model.matches("-/").count();
    let starts = model.matches("/-").count();
    assert_eq!(starts, ends, "{model}");
    assert!(
        model
            .lines()
            .filter(|line| line.starts_with("/--"))
            .all(|line| line.ends_with("-/") && line.matches("-/").count() == 1),
        "{model}"
    );
}

#[test]
fn a_call_that_gives_code_to_an_unknown_list_ends() {
    let sources = [
        "fn f(n: u8) -> usize { let d = other::all(n); d.iter().filter(|(_, inside)| **inside).count() }",
        "fn f(n: u8) -> usize { other::all(n).iter().filter(|x| x.weird()).map(|x| x.odd()).count() }",
    ];
    for source in sources {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("A model of"), "{source}\n{model}");
    }
    let chain = ".route(1, other::get(1))".repeat(24);
    let source = format!("fn f(n: u8) -> u8 {{ let r = other::Router::new(){chain}; n }}");
    let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
    assert_eq!(
        model.matches("← (other_get outside' ").count(),
        24,
        "{model}"
    );
}

#[test]
fn code_written_for_a_type_named_by_its_path_or_by_a_reference_is_not_missed() {
    let types = "mod a { pub struct P { pub n: u8 } }\nstruct Q { n: u8 }\ntrait M { fn m(&self) -> u8 { 7 } }\n";
    let read = format!(
        "{types}impl M for a::P {{ fn m(&self) -> u8 {{ 3 }} }}\nfn f(p: &a::P) -> u8 {{ p.m() }}"
    );
    let model = strict(&read).unwrap_or_else(|why| panic!("{read}\n{why}"));
    assert!(model.contains("return 3"), "{model}");
    let refused = [
        "impl Clone for a::P { fn clone(&self) -> a::P { a::P { n: 0 } } }\nfn f(p: &a::P) -> u8 { p.clone().n }",
        "impl M for Q {}\nimpl M for &Q { fn m(&self) -> u8 { 9 } }\nfn f(q: &Q) -> u8 { (&q).m() }",
        "impl M for u8 {}\nimpl M for &u8 { fn m(&self) -> u8 { 9 } }\nfn f(q: &u8) -> u8 { (&q).m() }",
    ];
    for source in refused {
        let source = format!("{types}{source}");
        if let Ok(model) = strict(&source) {
            panic!("{source}\n{model}");
        }
    }
}

#[test]
fn an_attribute_of_a_known_crate_that_keeps_the_function_as_written_opens_the_model_only() {
    for attribute in [
        "#[tokio::main]",
        "#[tracing::instrument(skip(n))]",
        "#[utoipa::path(get, path = \"/x\")]",
        "#[target_feature(enable = \"avx2\")]",
    ] {
        let source = format!("{attribute}\nfn f(n: u8) -> u8 {{ n }}");
        assert!(strict(&source).is_err(), "{source}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("return n"), "{source}\n{model}");
    }
    for attribute in [
        "#[hidden]",
        "#[memoize]",
        "#[derivative(Clone)]",
        "#[other::main]",
    ] {
        let source = format!("{attribute}\nfn f(n: u8) -> u8 {{ n }}");
        assert!(open(&source, "f").is_err(), "{source}");
    }
}

#[test]
fn a_write_inside_a_macro_is_not_missed() {
    for write in [
        "let s = format!(\"{:?}\", w.pop());",
        "other::go(format!(\"{:?}\", w.pop()));",
    ] {
        let source = format!("fn f(v: Vec<u8>) -> usize {{ let mut w = v; {write} w.len() }}");
        assert!(strict(&source).is_err(), "{source}");
        let model = open(&source, "f").unwrap();
        assert!(model.contains("w := (List.dropLast"), "{source}\n{model}");
    }
    let writes = [
        "println!(\"{:?}\", w.pop());",
        "tracing::info!(x = w.pop(), \"a\");",
        "debug!(\"{}\", { w = Vec::new(); 3 });",
        "debug!(\"{}\", { w[0] += 3; 3 });",
        "debug!(\"{}\", { w.iter_mut().count() });",
    ];
    for write in writes {
        let source = format!("fn f(v: Vec<u8>) -> usize {{ let mut w = v; {write} w.len() }}");
        assert!(strict(&source).is_err(), "{source}");
        if let Ok(model) = open(&source, "f") {
            assert!(overwrites(&model), "{source}\n{model}");
        }
    }
    let reads = [
        "println!(\"{:?} {}\", w, w.len());",
        "tracing::info!(x = w.len(), \"a\");",
        "debug!(\"{}\", w[0] == 3 && w[1] <= 4);",
    ];
    for read in reads {
        let source = format!("fn f(v: Vec<u8>) -> usize {{ let mut w = v; {read} w.len() }}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!overwrites(&model), "{source}\n{model}");
    }
}

#[test]
fn a_parameter_of_an_outside_type_a_constant_parameter_and_a_returned_function_are_unknown() {
    let cases = [
        (
            "fn f(State(s): State<u8>, Path(id): Path<String>) -> usize { id.len() }",
            "let id : ",
        ),
        (
            "fn f(Json(mut b): Json<App>) -> usize { b.add(1); b.len() }",
            "let b : ",
        ),
        (
            "fn f<const N: usize>(v: [u8; N]) -> usize { N + v.len() }",
            "let N : Int := ",
        ),
        (
            "fn f(n: u8) -> impl Fn(u8) -> u8 { move |x| x / 2 + n / 2 }",
            "(f_line_1 outside' n)",
        ),
        (
            "async fn f(n: u8) -> u8 { let mut k = n; tokio::select! { x = other::a(n) => { k = x; }, _ = other::b() => {} } k }",
            "k := v'1.2",
        ),
        (
            "async fn f(n: u8) -> u8 { tokio::select! { x = other::a(n) => { return x; }, _ = other::b() => {} } n }",
            "if let some v'2 := v'1.2.2 then\n    return (v'2, outside')",
        ),
    ];
    for (source, held) in cases {
        assert!(strict(source).is_err(), "{source}");
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
        assert!(model.contains("A model of"), "{source}\n{model}");
    }
    let refused = [
        "fn f(n: u8) -> u8 { let mut k = n; let mut g = move |x: u8| other::go(&mut k, x); g(3); k }",
        "async fn f(n: u8) -> u8 { let mut k = n; loop { tokio::select! { x = other::a(n) => { k = x; break; }, _ = other::b() => {} } } k }",
    ];
    for source in refused {
        if let Ok(model) = open(source, "f") {
            panic!("{source}\n{model}");
        }
    }
}

#[test]
fn a_part_that_leaves_the_function_keeps_its_way_out() {
    let cases = [
        (
            "fn f(n: u8) -> u8 { if !other::ready(n).now() { return 3; } n }",
            "return (3, outside')",
        ),
        (
            "fn f(n: u8) -> u8 { if let Some(x) = other::find(n).filter(|_| n > 2) { return 3; } n }",
            "return (3, outside')",
        ),
        (
            "fn f(n: u8) -> bool { let end = other::now() + other::wait(n); if other::now() < end { return true; } false }",
            "return (true, outside')",
        ),
        (
            "use serde::Serializer;\nfn f<S: Serializer>(n: u8, s: S) -> u8 { s.put(n); n }",
            "return (n, outside')",
        ),
    ];
    for (source, held) in cases {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
        assert!(strict(source).is_err(), "{source}");
    }
}

#[test]
fn a_pattern_of_a_macro_ends_where_its_rule_goes_on_with_a_bar() {
    let source = "macro_rules! expect {\n    ($e:expr => $pat:pat |? $ret:expr) => { match $e { v@$pat => v, _ => return $ret } };\n}\nfn f(n: u8) -> u8 { let k = expect!(n / 2 => 3 |? 9); k }";
    let model = strict(source).unwrap_or_else(|why| panic!("{source}\n{why}"));
    assert!(model.contains("return 9"), "{model}");
}

#[test]
fn a_number_with_a_point_has_the_type_of_its_place() {
    let cases = [
        (
            "fn f(a: f32) -> f32 { if a > 1.0 { return 1.0; } a }",
            "opaque the_number_1_0 (n : Int) : f32",
        ),
        (
            "fn f(a: f32) -> f32 { 0.5 * a }",
            "opaque f32_mul (n : Int) (x0 : f32) (x1 : f32) : f32",
        ),
        (
            "fn f(a: f32, b: f32) -> f32 { let d = b.atan2(a).to_degrees(); if d < 0.0 { d + 360.0 } else { d } }",
            "opaque f32_to_degrees (n : Int) (x0 : f32) : f32",
        ),
        (
            "fn f() -> bool { 0.5 < 2.0 }",
            "opaque the_number_0_5 (n : Int) : f64",
        ),
    ];
    for (source, held) in cases {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
        assert!(strict(source).is_err(), "{source}");
    }
}

#[test]
fn a_default_function_of_a_trait_without_types_reads_an_unknown_self() {
    let source = "trait Clear { fn size(&self) -> usize; fn f(&self, n: usize) -> usize { self.size() + n } }";
    let model = open(source, "Clear::f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("(Clear_size outside' self)"), "{model}");
    assert!(model.contains("(usize (v'1 + n))"), "{model}");
}

#[test]
fn a_result_that_formal_cannot_match_leaves_only_the_last_part_unknown() {
    let source = "struct S { n: u8, k: Option<u8> }\nimpl S { fn f(&mut self) -> other::Held<&mut u8> { self.n = 4; match &mut self.k { Some(k) => Ok(k), None => Err(3) } } }";
    let model = open(source, "S::f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("self := { self with n := 4 }"), "{model}");
    assert!(
        model.contains("self := { self with k := (some k) }"),
        "{model}"
    );
}

#[test]
fn a_quoted_piece_of_code_is_an_unknown_answer_made_from_what_it_names() {
    let source = "use quote::quote;\nfn f(n: usize, t: &syn::Type) -> proc_macro2::TokenStream { if n > 3 { quote! { return #t? } } else { quote! { b } } }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(
        model.contains("(quote_quote outside' (\" return #t? \".toList) t)"),
        "{model}"
    );
}

#[test]
fn a_pinned_receiver_changes_like_a_plain_one() {
    let source = "use std::pin::Pin;\nstruct P { n: u8 }\nimpl P { fn g(self: Pin<&mut Self>) { self.get_mut().n = 3; } fn f(mut self: Pin<&mut Self>) -> u8 { self.as_mut().g(); self.n } }";
    let model = strict_of(source, "P::f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("{ self with n := 3 }"), "{model}");
    let own =
        "struct Pin<T>(T);\nstruct P { n: u8 }\nimpl P { fn f(self: Pin<&mut Self>) -> u8 { 1 } }";
    assert!(strict_of(own, "P::f").is_err());
}

#[test]
fn a_function_that_gives_its_changed_receiver_can_name_the_type() {
    for ty in ["Self", "B"] {
        let source = format!(
            "struct B {{ n: u8 }}\nimpl B {{ fn f(&mut self, n: u8) -> &mut {ty} {{ self.n = n; self }} }}"
        );
        let model = strict_of(&source, "B::f").unwrap_or_else(|why| panic!("{why}"));
        assert!(model.contains("return self"), "{model}");
    }
}

#[test]
fn a_trait_written_for_a_reference_changes_what_it_refers_to() {
    let held = "struct S { n: u8 }\ntrait T { type Q; fn f(self) -> u8; fn me(self) -> Self::Q; }\nimpl<'a> T for &'a mut S { type Q = Self; fn f(self) -> u8 { self.n = 1; 3 } fn me(self) -> Self::Q { self.n = 2; self } }\n";
    let model = open(held, "S::f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("return (3, self)"), "{model}");
    let user = format!("{held}fn g(s: &mut S) -> u8 {{ let q = s.me(); q.n = 9; s.n }}");
    let given = open(&user, "g");
    assert!(
        given
            .as_ref()
            .map_or(true, |model| model.contains("s := v'")),
        "{given:?}"
    );
    assert!(strict_of(held, "S::f").is_err());
}

#[test]
fn a_bound_on_another_type_tells_nothing_about_the_inputs() {
    let source = "trait It { type Item; fn next(&mut self) -> Option<Self::Item>; fn f<F>(&mut self, mut k: F) -> bool where Self: Sized, F: FnMut(Self::Item) -> bool { while let Some(v) = self.next() { if !k(v) { return false; } } true } }";
    let model = open(source, "It::f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("return (false, self, outside')"), "{model}");
}

#[test]
fn a_function_of_a_feature_that_is_off_is_read_with_all_features() {
    let folder = tempfile::tempdir().expect("a folder");
    let source = "pub fn f(n: u8) -> u8 { n }\n#[cfg(feature = \"more\")]\npub fn g(n: u8) -> u8 { n }\n#[cfg(not(feature = \"more\"))]\npub fn h(n: u8) -> u8 { n }\n";
    let manifest = "[package]\nname = \"a\"\nversion = \"1.0.0\"\n[features]\nmore = []\n";
    std::fs::create_dir(folder.path().join("src")).expect("a folder");
    std::fs::write(folder.path().join("Cargo.toml"), manifest).expect("a file");
    let file = folder.path().join("src/lib.rs");
    std::fs::write(&file, source).expect("a file");
    for (name, build) in [
        ("f", "the default features"),
        ("g", "all features"),
        ("h", "the default features"),
    ] {
        let model = model_in(&file, source, name, None).unwrap_or_else(|why| panic!("{why}"));
        assert!(model.contains(&format!("with {build} on Linux")), "{model}");
    }
    let why = model_in(&file, source, "k", None).expect_err("no function");
    assert_eq!(why.to_string(), "there is no function `k`");
}

#[test]
fn a_file_whose_only_function_needs_a_feature_is_read_with_it() {
    let folder = tempfile::tempdir().expect("a folder");
    let source = "#[cfg(feature = \"more\")]\npub fn g(n: u8) -> u8 { n }\n";
    let manifest = "[package]\nname = \"a\"\nversion = \"1.0.0\"\n[features]\nmore = []\n";
    std::fs::create_dir(folder.path().join("src")).expect("a folder");
    std::fs::write(folder.path().join("Cargo.toml"), manifest).expect("a file");
    let file = folder.path().join("src/lib.rs");
    std::fs::write(&file, source).expect("a file");
    let model = model_in(&file, source, "g", None).unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("with all features on Linux"), "{model}");
}

#[test]
fn a_function_that_a_feature_turns_off_is_read_without_that_feature() {
    let folder = tempfile::tempdir().expect("a folder");
    let source = "pub fn f(n: u8) -> u8 { n }\n#[cfg(all(not(feature = \"std\"), feature = \"small\"))]\npub fn g(n: u8) -> u8 { h(n) }\n#[cfg(feature = \"tiny\")]\nfn h(n: u8) -> u8 { n / 3 }\n#[cfg(not(feature = \"tiny\"))]\nfn h(n: u8) -> u8 { n / 5 }\n#[cfg(all(not(feature = \"std\"), not(feature = \"small\")))]\npub fn k(n: u8) -> u8 { n }\n#[cfg(all(not(feature = \"tiny\"), feature = \"small\", not(feature = \"std\")))]\npub fn l(n: u8) -> u8 { n }\n#[cfg(all(windows, not(feature = \"std\")))]\npub fn m(n: u8) -> u8 { n }\n";
    let whole =
        "#![cfg(all(not(feature = \"std\"), feature = \"small\"))]\npub fn p(n: u8) -> u8 { n }\n";
    let manifest = "[package]\nname = \"a\"\nversion = \"1.0.0\"\n[features]\ndefault = [\"std\"]\nstd = []\nsmall = [\"tiny\"]\ntiny = []\n";
    std::fs::create_dir(folder.path().join("src")).expect("a folder");
    std::fs::write(folder.path().join("Cargo.toml"), manifest).expect("a file");
    let file = folder.path().join("src/lib.rs");
    std::fs::write(&file, source).expect("a file");
    let model = model_in(&file, source, "g", None).unwrap_or_else(|why| panic!("{why}"));
    assert!(
        model.contains("with only the features `small`, `tiny` on Linux"),
        "{model}"
    );
    assert!(model.contains(" 3") && !model.contains(" 5"), "{model}");
    let model = model_in(&file, source, "k", None).unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("with no features on Linux"), "{model}");
    for name in ["l", "m"] {
        let why = model_in(&file, source, name, None).expect_err("no build holds it");
        assert_eq!(why.to_string(), format!("there is no function `{name}`"));
    }
    std::fs::write(&file, whole).expect("a file");
    let model = model_in(&file, whole, "p", None).unwrap_or_else(|why| panic!("{why}"));
    assert!(
        model.contains("with only the features `small`, `tiny` on Linux"),
        "{model}"
    );
}

#[test]
fn two_functions_of_one_name_are_told_apart_by_what_their_traits_hold() {
    let source = "struct V(u8);\nimpl From<u8> for V { fn from(n: u8) -> Self { V(n) } }\nimpl From<bool> for V { fn from(n: bool) -> Self { V(7) } }\n";
    let why = strict_of(source, "V::from").expect_err("two functions");
    assert!(
        why.what.ends_with("V.From<u8>.from, V.From<bool>.from"),
        "{why}"
    );
    let model = strict_of(source, "V::From<bool>::from").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains('7'), "{model}");
    let model = strict_of(source, "V.From<u8>.from").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains('7'), "{model}");
}

#[test]
fn no_two_things_of_a_model_get_one_name() {
    let cases = [
        (
            "fn add(a: u8) -> u8 { a }",
            "add",
            "namespace AddModel",
            "namespace Add\n",
        ),
        (
            "enum V { Bool(bool), Items(Vec<V>) }\nfn f(v: &V) -> bool { match v { V::Bool(b) => *b, V::Items(i) => i.is_empty() } }",
            "f",
            "def V'same : (a b : V)",
            "V.same",
        ),
        (
            "enum W { W(u8), N }\nfn f(v: &W) -> u8 { match v { W::W(n) => *n, W::N => 0 } }",
            "f",
            "def W'getW",
            "W.getW",
        ),
        (
            "trait T { fn atan(self) -> f32; }\nimpl T for f32 { fn atan(self) -> f32 { f32::sin(self) } }",
            "f32::atan",
            "opaque f32_sin ",
            "opaque f32_atan ",
        ),
        (
            "fn f(x: other::Pair<{ 0 }>) -> u8 { let k: ! = other::stop(x); 1 }",
            "f",
            "namespace F",
            "structure  where",
        ),
    ];
    for (source, name, held, never) in cases {
        let model = open(source, name).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
        assert!(!model.contains(never), "{source}\n{model}");
    }
}

#[test]
fn an_enum_with_more_cases_than_lean_allows_is_refused_or_unknown() {
    use std::fmt::Write as _;
    let mut cases = String::new();
    for at in 0..250 {
        let _ = write!(cases, "C{at}, ");
    }
    let source = format!("enum E {{ {cases} Other(u8) }}\nfn f(e: &E, n: u8) -> u8 {{ n }}");
    assert!(strict(&source).is_err());
    let model = open(&source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("inductive"), "{model}");
}

#[test]
fn a_type_with_two_names_is_written_once() {
    let source = "enum A { L, R }\ntype B = A;\nstruct S { a: A, b: B }\nfn f(s: S) -> B { match s.a { A::L => s.b, A::R => B::L } }";
    let model = strict(source).unwrap_or_else(|why| panic!("{why}"));
    assert_eq!(model.matches("inductive A where").count(), 1, "{model}");
}

#[test]
fn a_helper_of_one_type_leaves_the_helper_of_a_longer_name() {
    let source = "enum LongE { X(u8), Y }\nenum E { LongE(LongE), N(u8) }\nfn f(e: E) -> u8 { match e { E::LongE(LongE::X(n)) => n, E::N(n) => n, _ => 0 } }";
    let model = strict(source).unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("(LongE.fits "), "{model}");
}

#[test]
fn a_call_on_an_unknown_type_is_one_that_lean_knows_nothing_about() {
    let cases = [
        (
            "trait It { fn len(&self) -> usize; }\nstruct C<I> { it: I }\nimpl<I: It> It for C<I> { fn len(&self) -> usize { 7 } }\nimpl<I: It> C<I> { fn f(&self) -> usize { self.it.len() } }",
            "C::f",
            "opaque It_len.any",
            "return 7",
        ),
        (
            "trait Zero { fn zero() -> Self; }\nfn f<T: Zero>(t: T) -> T { T::zero() }",
            "f",
            "(Zero_zero outside')",
            "_line_",
        ),
        (
            "fn f(n: u32) -> (u8, u16) { (other::to::<u8>(n), other::to::<u16>(n)) }",
            "f",
            "other_to_u16",
            "_line_",
        ),
    ];
    for (source, name, held, never) in cases {
        let model = open(source, name).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
        assert!(!model.contains(never), "{source}\n{model}");
    }
}

#[test]
fn a_type_that_a_call_writes_and_the_model_cannot_follow_is_refused() {
    let sources = [
        "fn g(n: u8) -> u8 { n }\nfn f(n: u8) -> u8 { g::<u8>(n) }",
        "fn g<T>(t: T) -> T { t }\nfn f(n: u8) -> u8 { g::<u16>(n) }",
        "fn g<T, U>(t: T, u: U) -> T { t }\nfn f(n: u8) -> u8 { g::<u8>(n, n) }",
        "trait Z { fn z() -> u8; }\ntrait Y { fn z() -> u8; }\nimpl Z for u8 { fn z() -> u8 { 1 } }\nimpl Y for u8 { fn z() -> u8 { 2 } }\nfn f() -> u8 { u8::z() }",
    ];
    for source in sources {
        assert!(strict(source).is_err(), "{source}");
    }
    let two = "trait Z { fn z() -> u8; }\ntrait Y { fn z() -> u8; }\nimpl Z for u8 { fn z() -> u8 { 1 } }\nimpl Y for u8 { fn z() -> u8 { 2 } }\nfn f() -> u8 { <u8 as Y>::z() }";
    let model = strict(two).unwrap_or_else(|why| panic!("{why}"));
    assert!(
        model.contains("return 2") && !model.contains("return 1"),
        "{model}"
    );
}

#[test]
fn a_type_that_decides_what_equal_means_is_never_compared_by_its_fields() {
    let bodies = [
        "a.contains(&a[0])",
        "a.starts_with(a)",
        "a.ends_with(a)",
        "a.strip_prefix(a).is_some()",
        "{ let mut b = a.to_vec(); b.dedup(); b.is_empty() }",
        "a.iter().eq(a.iter())",
    ];
    for body in bodies {
        let source = format!(
            "struct Q(u8);\nimpl PartialEq for Q {{ fn eq(&self, o: &Q) -> bool {{ false }} }}\nfn f(a: &[Q]) -> bool {{ {body} }}"
        );
        assert!(strict(&source).is_err(), "{source}");
        let floats = source.replace("[Q]", "[f32]");
        for helper in [
            "List.contains",
            "Lang.startsWith",
            "Lang.endsWith",
            "Lang.sameList",
        ] {
            let model = open(&floats, "f").unwrap_or_else(|why| panic!("{floats}\n{why}"));
            assert!(!model.contains(helper), "{model}");
        }
    }
}

#[test]
fn a_copy_that_the_code_defines_itself_is_never_the_value_itself() {
    let cases = [
        ("&R", "R", "a.clone()"),
        ("&Vec<R>", "Vec<R>", "a.clone()"),
        ("&Pair", "Pair", "a.clone()"),
        ("&[R]", "Vec<R>", "a.to_vec()"),
        ("&Option<R>", "Option<R>", "a.clone()"),
        ("&[R]", "Vec<R>", "a.iter().cloned().collect()"),
        ("R", "Vec<R>", "vec![a; 3]"),
    ];
    for (takes, gives, body) in cases {
        let source = format!(
            "struct R(u8);\nimpl Clone for R {{ fn clone(&self) -> R {{ R(9) }} }}\n#[derive(Clone)]\nstruct Pair {{ r: R, n: u8 }}\nfn f(a: {takes}) -> {gives} {{ {body} }}"
        );
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("return a\n"), "{source}\n{model}");
        assert!(!model.contains("replicate"), "{source}\n{model}");
    }
    let other = "struct R(u8);\nimpl Clone for R { fn clone(&self) -> R { R(9) } }\nfn f(a: &R, b: &Vec<u8>) -> (Vec<u8>, R) { (b.clone(), a.clone()) }";
    let model = open(other, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains(" : (List Int) := b\n"), "{model}");
}

#[test]
fn a_call_through_a_trait_runs_the_function_of_the_trait() {
    let cases = ["<S as T>::go(&s)", "T::go(&s)", "<S as T>::st()"];
    for call in cases {
        let source = format!(
            "struct S;\ntrait T {{ fn go(&self) -> u8 {{ 4 }} fn st() -> u8 {{ 4 }} }}\nimpl T for S {{}}\nimpl S {{ fn go(&self) -> u8 {{ 8 }} fn st() -> u8 {{ 8 }} }}\nfn f(s: S) -> u8 {{ {call} }}"
        );
        let model = strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(
            model.contains("return 4") && !model.contains("return 8"),
            "{model}"
        );
    }
}

#[test]
fn an_operator_of_the_code_is_a_call_of_its_function() {
    let own = "use std::cmp::Ordering;\nuse std::ops::*;\n#[derive(Clone, Copy)]\nstruct K(u8);\nimpl PartialEq for K { fn eq(&self, o: &K) -> bool { self.0 / 2 == o.0 / 2 } }\nimpl PartialOrd for K { fn partial_cmp(&self, o: &K) -> Option<Ordering> { o.0.partial_cmp(&self.0) } }\nimpl Sub for K { type Output = K; fn sub(self, o: K) -> K { K(o.0) } }\nimpl SubAssign for K { fn sub_assign(&mut self, o: K) { self.0 = o.0; } }\nimpl Neg for K { type Output = K; fn neg(self) -> K { K(1) } }\n";
    let cases = [
        ("fn f(a: K, b: K) -> bool { a == b }", "K_eq (a, b)"),
        ("fn f(a: K, b: K) -> bool { a != b }", "K_eq (a, b)"),
        (
            "fn f(a: K, b: K) -> bool { a <= b }",
            "K_partial_cmp (a, b)",
        ),
        ("fn f(a: K, b: K) -> K { a - b }", "K_sub (a, b)"),
        (
            "fn f(mut a: K, b: K) -> K { a -= b; a }",
            "K_sub_assign (a, b)",
        ),
        ("fn f(a: K) -> K { -a }", "K_neg (a)"),
    ];
    for (function, held) in cases {
        let source = format!("{own}{function}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains(held), "{model}");
    }
}

#[test]
fn an_operator_with_two_functions_that_could_run_is_refused() {
    let sources = [
        "struct K(u8);\nimpl std::ops::Add<&K> for K { type Output = K; fn add(self, o: &K) -> K { K(1) } }\nimpl std::ops::Add<K> for K { type Output = K; fn add(self, o: K) -> K { K(2) } }\nfn f(a: K, b: K) -> K { a + b }",
        "struct K(u8);\nimpl PartialEq for K { fn eq(&self, o: &K) -> bool { true } fn ne(&self, o: &K) -> bool { true } }\nfn f(a: K, b: K) -> bool { a != b }",
        "struct K(u8);\nimpl PartialEq for K { fn eq(&self, o: &K) -> bool { true } }\nimpl PartialOrd for K { fn partial_cmp(&self, o: &K) -> Option<std::cmp::Ordering> { None } fn lt(&self, o: &K) -> bool { true } }\nfn f(a: K, b: K) -> bool { a < b }",
    ];
    for source in sources {
        assert!(strict(source).is_err(), "{source}");
    }
}

#[test]
fn a_value_taken_out_leaves_the_default_that_the_code_writes() {
    let source = "use std::mem;\nstruct S { n: u8 }\nimpl Default for S { fn default() -> S { S { n: 7 } } }\nfn f(n: u8) -> u8 { let mut s = S { n }; mem::take(&mut s); s.n }";
    let model = strict(source).unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("return ({ n := 7 } : S)"), "{model}");
    assert!(model.contains("let v'1 ← S_default ()"), "{model}");
    assert!(model.contains("s := v'1"), "{model}");
}

const HELD: &str = "struct S { n: u8, v: Vec<u8> }\nimpl S { fn n_mut(&mut self) -> &mut u8 { &mut self.n } fn v_mut(&mut self, k: usize) -> Option<&mut u8> { self.v.get_mut(k) } }\n";

#[test]
fn an_answer_that_lends_a_place_gives_its_value_when_the_function_returns() {
    let cases = [
        ("fn f(s: &mut S) -> &mut u8 { &mut s.n }", "return (s.n, s)"),
        (
            "fn f(s: &mut S) -> &mut u8 { s.n = 3; s.n_mut() }",
            "let v'1 ← S_n_mut (s)",
        ),
        (
            "fn f(s: &mut S) -> &mut u8 { let r = &mut s.n; *r = 3; r }",
            "s := { s with n := r }",
        ),
        (
            "fn f(s: &mut S) -> Option<&mut u8> { s.v.iter_mut().find(|x| **x == 3) }",
            "Lang.firstOf s.v",
        ),
    ];
    for (function, held) in cases {
        let source = format!("{HELD}{function}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains(held), "{model}");
        assert!(
            model
                .contains("/-- code: a.rs f\nIts answer can refer to a value that it changes, and"),
            "{model}"
        );
    }
}

#[test]
fn a_write_through_the_answer_of_a_function_goes_to_the_value_that_holds_the_place() {
    let cases = [
        (
            "fn f(s: &mut S) -> u8 { *s.n_mut() = 3; s.n }",
            "(S_n_mut_puts_ (v'1, 3))",
        ),
        (
            "fn f(s: &mut S) -> u8 { let r = s.n_mut(); *r = 3; s.n }",
            "(S_n_mut_puts_ (v'1, r))",
        ),
        (
            "fn f(s: &mut S) -> u8 { if let Some(r) = s.v_mut(0) { *r = 3; } s.n }",
            "(S_v_mut_puts_ (v'4, v'5, r))",
        ),
        (
            "fn f(s: &mut S) -> &mut u8 { *s.n_mut() = 3; s.n_mut() }",
            "(S_n_mut_puts_ (v'1, 3))",
        ),
        (
            "fn f(s: &mut S) -> &mut u8 { let r = s.n_mut(); *r = 3; r }",
            "return (r, s)",
        ),
        (
            "fn f(s: &mut S) -> (&mut u8, u8) { let r = s.n_mut(); *r = 3; (r, 1) }",
            "return ((r, 1), s)",
        ),
        (
            "fn f(s: &mut S) { add(s.n_mut(), 3); }\nfn add(n: &mut u8, k: u8) { *n = k; }",
            "S_n_mut_puts_",
        ),
        (
            "fn f(s: &mut S) { for x in all(s).iter_mut() { *x = 1; } }\nfn all(s: &mut S) -> &mut Vec<u8> { &mut s.v }",
            "all_puts_",
        ),
        (
            "fn f(s: &mut S, t: &mut S) { *left(s, t) = 1; }\nfn left<'a>(s: &'a mut S, t: &mut S) -> &'a mut u8 { t.n = 2; &mut s.n }",
            "left_puts_",
        ),
        (
            "fn g(v: &mut Vec<u8>) -> &mut u8 { &mut v[0] }\nfn f(v: &mut Vec<u8>) -> usize { *g(v) = 3; v.len() }",
            "g_puts_",
        ),
        (
            "fn f(s: &mut S) { set(id(&mut s.n)); }\nfn id(n: &mut u8) -> &mut u8 { n }\nfn set(n: &mut u8) { *n = 1; }",
            "id_puts_",
        ),
    ];
    for (function, held) in cases {
        let source = format!("{HELD}{function}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains(held), "{function}\n{model}");
    }
    let refused = [
        "fn f(s: &mut S) { *some(s) = 1; }\nfn some(s: &mut S) -> &mut u8 { hidden(s); &mut s.n }",
        "fn f<'a>(s: &'a mut S, t: &'a mut S) { *one(s, t) = 1; }\nfn one<'a>(s: &'a mut S, t: &'a mut S) -> &'a mut u8 { if t.n > 3 { &mut s.n } else { &mut t.n } }",
    ];
    for function in refused {
        let source = format!("{HELD}{function}");
        assert!(strict(&source).is_err(), "{function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(
            model.contains("Nothing here says how"),
            "{function}\n{model}"
        );
        assert!(!model.contains("_puts_ ("), "{function}\n{model}");
    }
}

#[test]
fn a_write_through_a_lent_answer_is_never_lost() {
    let functions = [
        "fn f(s: &mut S) -> u8 { s.v_mut(0).map(|r| *r = 3); s.n }",
        "fn f(s: &mut S) -> &mut u8 { let r = hidden(s); *r = 3; r }",
        "fn f(s: &mut S) -> Option<&mut u8> { s.v_mut(0).map(|r| { *r = 3; r }) }",
        "fn f(s: &mut S) -> Option<&mut u8> { s.v.iter_mut().map(|r| { *r = 3; r }).next() }",
        "fn f(s: &mut S) -> Option<&mut u8> { let g = S::v_mut; g(s, 0).map(|r| { *r = 3; r }) }",
    ];
    for function in functions {
        let source = format!("{HELD}{function}");
        assert!(strict(&source).is_err(), "{function}");
        if let Ok(model) = open(&source, "f") {
            assert!(
                model.contains("Nothing here says how"),
                "{function}\n{model}"
            );
            assert!(overwrites(&model), "{function}\n{model}");
        }
    }
}

#[test]
fn a_path_from_the_root_and_a_default_of_an_alias_mean_the_type_of_the_library() {
    let cases = [
        "type R<T> = ::core::result::Result<T, E>;\nfn f(n: u8) -> R<u8> { if n > 3 { Ok(n) } else { Err(E::A) } }",
        "type R<T, B = E> = std::result::Result<T, B>;\nfn f(n: u8) -> R<u8> { if n > 3 { Ok(n) } else { Err(E::A) } }",
        "type R<A, B> = Result<B, A>;\nfn f(n: u8) -> R<E, u8> { if n > 3 { Ok(n) } else { Err(E::A) } }",
        "struct S { p: alloc::sync::Arc<[u8]>, q: ::std::vec::Vec<u8> }\nfn f(s: &S) -> usize { s.p.len() + s.q.len() }",
        "fn f(n: u8) -> ::std::option::Option<u8> { Some(n) }",
    ];
    for code in cases {
        let source = format!("enum E {{ A, B }}\n{code}");
        strict(&source).unwrap_or_else(|why| panic!("{code}\n{why}"));
    }
    let refused = [
        "type R<T, B = E> = std::result::Result<T, B>;\nfn f(n: u8) -> R<u8> { if n > 3 { Ok(n) } else { Err(4) } }",
        "type R<T, B> = std::result::Result<T, B>;\nfn f(n: u8) -> R<u8> { Ok(n) }",
        "mod sync { struct Arc<T> { t: T } }\nfn f(s: sync::Arc<[u8]>) -> usize { s.len() }",
    ];
    for code in refused {
        let source = format!("enum E {{ A, B }}\n{code}");
        assert!(strict(&source).is_err(), "{code}");
    }
}

const HOLDER: &str = "struct K<'a> { v: &'a mut Vec<u8>, n: u8 }\nfn add(v: &mut Vec<u8>) { v.push(7); }\nimpl<'a> K<'a> { fn new(v: &'a mut Vec<u8>) -> Self { Self { v, n: 0 } } fn push(&mut self, b: u8) { self.v.push(b); } }\n";

#[test]
fn a_struct_that_refers_to_a_value_holds_it() {
    let cases = [
        (
            "fn f<'a>(v: &'a mut Vec<u8>) -> K<'a> { v.clear(); K { v, n: 1 } }",
            "({ v := v, n := 1 } : K)",
        ),
        (
            "fn f(k: &mut K) { k.push(1); add(k.v); }",
            "k := { k with v := v'",
        ),
        (
            "fn f(k: K) -> usize { k.v.push(3); k.v.len() }",
            "k := { k with v := (k.v ++ [3]) }",
        ),
        (
            "fn f<'b>(k: &'b mut K) -> K<'b> { K { v: k.v, n: 9 } }",
            "({ v := k.v, n := 9 } : K)",
        ),
        (
            "struct T<'a>(&'a mut u8);\nfn f(t: &mut T) { *t.0 += 1; }",
            "t := { t with x0 := v'1 }",
        ),
    ];
    for (function, held) in cases {
        let source = format!("{HOLDER}{function}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains(held), "{model}");
        assert!(
            model.contains("Where the code refers to a value through"),
            "{model}"
        );
    }
}

#[test]
fn a_change_through_a_struct_that_refers_to_a_value_is_never_lost() {
    let functions = [
        "fn f(v: &mut Vec<u8>) -> usize { let mut k = K { v, n: 0 }; k.push(3); v.len() }",
        "fn f(v: &mut Vec<u8>) -> usize { let mut k = K::new(v); k.push(3); v.len() }",
        "fn f(v: &mut Vec<u8>) -> usize { K::new(v).push(3); v.len() }",
        "fn f<'a>(k: &mut K<'a>, o: &'a mut Vec<u8>) { k.v = o; k.push(1); }",
        "fn f<'a>(k: &mut K<'a>, o: &mut K<'a>) { std::mem::swap(&mut k.v, &mut o.v); }",
        "fn f(k: K) -> usize { hidden::go(k.v); k.v.len() }",
        "fn f(k: K) -> usize { hidden::go(&mut *k.v); k.v.len() }",
        "fn f(k: &mut K) -> usize { let K { v, n } = k; v.push(3); k.v.len() }",
        "fn f(o: Option<K>) -> Option<usize> { o.map(|k| { k.v.push(1); hidden::go(k.v); k.v.len() }) }",
    ];
    for function in functions {
        let source = format!("{HOLDER}{function}");
        assert!(strict(&source).is_err(), "{function}");
        if let Ok(model) = open(&source, "f") {
            assert!(overwrites(&model), "{function}\n{model}");
        }
    }
}

#[test]
fn a_call_of_what_no_file_holds_is_named_and_can_stop() {
    let cases = [
        (
            "make!(It);\nstruct S { v: Vec<u8> }\nfn f(s: &S) -> It<'_> { It::new(s) }",
            "← (It_new outside' s)",
        ),
        (
            "make!(E);\nfn f(n: u8) -> Result<u8, E> { if n > 3 { Err(E::Big(n)) } else { Ok(n) } }",
            "← (E_Big outside' n)",
        ),
        (
            "fn f(n: u8) -> bool { super::strange(n) }",
            "← (super_strange outside' n)",
        ),
        (
            "fn f(n: libc::c_int) -> libc::c_int { n + 1 }",
            "← (libc_c_int_add outside' n 1)",
        ),
        (
            "fn f(n: libc::c_int) -> libc::c_int { -n }",
            "← (libc_c_int_neg outside' n)",
        ),
    ];
    for (source, held) in cases {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
    }
    let source =
        "make!(It);\nfn f(v: &mut Vec<u8>) -> usize { It::go(&mut v[0]); It::go(v); v.len() }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
    assert!(
        model.contains("v := (List.set v (Int.toNat 0) v'2.2)") && model.contains("v := v'3.2"),
        "{model}"
    );
}

#[test]
fn a_generic_choice_keeps_one_name_for_its_test_whatever_it_holds() {
    let source = "struct Custom { n: u8 }\nenum Repr<T> { Plain(u8), Custom(T) }\nstruct Name { inner: Repr<Custom> }\nfn f(n: Name) -> bool { true }";
    let model = strict(source).unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("def Repr'.fits"), "{model}");
    assert!(model.contains("(Repr'.fits"), "{model}");
}

#[test]
fn a_value_behind_a_trait_keeps_what_the_code_around_it_does() {
    let head = "struct A { n: u8 }\nstruct B { n: u8 }\nenum K { X(A), Y(B) }\n";
    let cases = [
        (
            "fn f(k: K) -> Box<dyn std::error::Error> { match k { K::X(e) => Box::new(e), K::Y(e) => Box::new(e) } }",
            vec![
                "(dyn_std_error_Error_from outside' e)",
                "(dyn_std_error_Error_from' outside' e)",
            ],
        ),
        (
            "fn f(n: u8) -> Result<u8, Box<dyn std::error::Error>> { if n > 2 { return Err(Box::new(A { n })); } Ok(n) }",
            vec!["(dyn_std_error_Error_from outside'", "(Lang.Result.ok n)"],
        ),
        (
            "fn f(k: &A) -> Option<&dyn ext::Tr> { Some(k) }",
            vec!["return ((some v'1), outside')"],
        ),
        (
            "fn f(n: u8) -> impl Eq { (n, n) }",
            vec!["(Eq_from outside' (n, n))"],
        ),
        (
            "fn own(e: &dyn ext::Tr) -> u8 { e.size() }\nfn f(a: A) -> u8 { own(&a) }",
            vec!["← own (v'2, outside')"],
        ),
        (
            "fn change(e: &mut dyn ext::Tr) { e.go() }\nfn f(mut a: A) -> u8 { change(&mut a); a.n }",
            vec!["  a := v'1.2"],
        ),
        (
            "fn f(a: &mut A) -> Box<dyn ext::Tr + '_> { Box::new(a) }",
            vec!["  a := v'1.2"],
        ),
    ];
    for (source, held) in cases {
        let source = format!("{head}{source}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        for held in held {
            assert!(model.contains(held), "{source}\n{model}");
        }
    }
}

#[test]
fn a_lazy_call_that_nothing_walks_is_not_taken_for_a_list() {
    let source = "struct C { r: ext::R }\nfn f(c: C) -> std::io::Result<()> { c.r.map(|_| ()) }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("← (ext_R_map outside' c.r)"), "{model}");
    let source = "fn f(c: ext::R) -> Vec<u8> { c.map(|x: u8| x / 2).collect() }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("(ext_R_in_turn outside' c)"), "{model}");
}

#[test]
fn a_function_is_found_by_each_word_of_the_path_of_its_type() {
    let source = "struct Er(u8);\nimpl From<Er> for std::io::Error { fn from(e: Er) -> std::io::Error { std::io::Error::new(std::io::ErrorKind::Other, e.0) } }";
    for name in [
        "io::Error::from",
        "Error::from",
        "io::Error::From::from",
        "from",
    ] {
        let model = open(source, name).unwrap_or_else(|why| panic!("{name}\n{why}"));
        assert!(model.contains("std_io_Error_new outside'"), "{model}");
    }
    assert!(open(source, "net::Error::from").is_err());
}

#[test]
fn a_function_with_a_flag_of_a_build_script_is_read_where_its_condition_holds() {
    let folder = tempfile::tempdir().expect("a folder");
    let source = "#[cfg(fast)]\npub fn f(n: u8) -> u8 { g(n) }\n#[cfg(fast)]\nfn g(n: u8) -> u8 { n / 2 }\n#[cfg(not(fast))]\nfn g(n: u8) -> u8 { n / 3 }\n#[cfg(any(fast, unix))]\npub fn h(n: u8) -> u8 { n }\n#[cfg(fast)]\n#[cfg(feature = \"more\")]\npub fn m(n: u8) -> u8 { n }\n#[cfg(all(fast, feature = \"more\"))]\npub fn p(n: u8) -> u8 { other::see(n) }\npub fn k(n: u8) -> u8 { if cfg!(slow) { 1 } else { n } }\n";
    std::fs::create_dir(folder.path().join("src")).expect("a folder");
    let manifest = "[package]\nname = \"a\"\nversion = \"1.0.0\"\n[features]\nmore = []\n";
    std::fs::write(folder.path().join("Cargo.toml"), manifest).expect("a file");
    let file = folder.path().join("src/lib.rs");
    std::fs::write(&file, source).expect("a file");
    let read = |name| model_in(&file, source, name, None).unwrap_or_else(|why| panic!("{why}"));
    let model = read("f");
    let said = "with the default features on Linux x86-64, where cfg(fast) holds";
    assert!(model.contains(said), "{model}");
    assert!(
        model.contains("(Int.tdiv n 2)") && !model.contains("n 3"),
        "{model}"
    );
    let both = "with all features on Linux x86-64, where cfg(fast) holds";
    let model = read("m");
    assert!(model.contains(both), "{model}");
    assert!(!read("h").contains("where"));
    let model = read("k");
    assert!(!model.contains("where"), "{model}");
    let model = read("p");
    let both = "with all features on Linux x86-64, where cfg(all(fast, feature = \"more\")) holds";
    assert_eq!(model.matches(both).count(), 2, "{model}");
}

#[test]
fn a_type_or_a_function_that_lean_would_reject_gets_another_form() {
    let source = "struct At<T> { n: u8, m: PhantomData<*mut T> }\nstruct Entry { next: At<Entry> }\nstruct Local { entry: Entry, n: u8 }\nfn f(l: Local) -> u8 { l.n }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("next : At Entry"), "{model}");
    let source = "fn u32(n: u8) -> u8 { n / 2 }\nfn f(n: u8) -> u32 { u32(n) as u32 + 1 }";
    let model = strict(source).unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("← u32' (n)"), "{model}");
    let source = "fn f(v: &[ext::S]) -> usize { let s: std::collections::HashSet<_> = v.iter().map(|x| x.as_str()).collect(); s.len() }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("Lang.setOf"), "{model}");
}

#[test]
fn a_write_inside_code_that_formal_cannot_translate_is_not_lost() {
    let types = "struct Ct { n: u8 }\nimpl Ct { fn len(&mut self) -> u8 { self.n += 1; self.n } }\nstruct P { x: u8, y: u8 }\n";
    let cases = [
        (
            "fn f(b: u8) -> Vec<u8> { let mut a = vec![b, 3]; a.sort_unstable_by(|a, b| b.cmp(a)); a }",
            "a := v'",
        ),
        (
            "fn f(b: u8) -> usize { let mut a = vec![b, 3]; a.dedup_by(|a, b| a == b); a.len() }",
            "a := v'",
        ),
        (
            "fn f(b: u8) -> Vec<u8> { let mut v = vec![b, 3]; (v[0], v[1]) = (v[1], v[0]); v }",
            "v := v'",
        ),
        (
            "fn f(b: u8) -> u8 { let (mut x, mut y) = (b, 1u8); [x, y] = [y, x]; x }",
            "x := v'",
        ),
        (
            "fn f(b: u8) -> u8 { let mut p = P { x: b, y: 1 }; (p.x, p.y) = (p.y, p.x); p.x }",
            "p := v'",
        ),
        (
            "fn f(b: u8) -> u8 { let mut c = Ct { n: b }; println!(\"{}\", c.len()); c.n }",
            "c := v'",
        ),
    ];
    for (function, written) in cases {
        let source = format!("{types}{function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains(written), "{model}");
    }
}

#[test]
fn a_value_with_a_drop_of_its_own_goes_away_in_a_step_that_can_stop() {
    let types = "struct B(u8);\nimpl Drop for B { fn drop(&mut self) { if self.0 > 3 { panic!() } } }\nstruct H { b: Option<B>, n: u8 }\nstruct E(u8);\nimpl Drop for E { fn drop(&mut self) {} }\n";
    let stepped = [
        "fn f(v: &[u8]) -> u8 { let mut s = 0; for x in v { if *x == 0 { return s; } let b = B(*x); s = b.0; } s }",
        "fn f(n: u8) -> u8 { let b = B(n); b.0 }",
        "fn f(b: B) -> u8 { b.0 }",
        "fn f(h: H) -> u8 { h.n }",
        "fn f(h: &mut H) { h.b = None; }",
        "fn f(v: &mut Vec<B>) { v.clear(); }",
        "fn f(n: u8) -> Option<B> { let b = B(n); if n > 9 { return None; } Some(b) }",
        "fn g(n: u8) -> B { B(n) }\nfn f(n: u8) -> u8 { g(n).0 }",
    ];
    for function in stepped {
        let source = format!("{types}{function}");
        let why = strict(&source).expect_err(function);
        assert!(why.to_string().contains("goes away"), "{function}\n{why}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{function}\n{why}"));
        let (_, body) = model.split_once("\ndef f (").expect("a model");
        let (body, _) = body.split_once("\n\n").expect("its end");
        let lines: Vec<&str> = body.lines().collect();
        let ends = |line: &&str| line.trim_start().starts_with("return ");
        assert!(lines.iter().any(ends), "{model}");
        for pair in lines.windows(2).filter(|pair| ends(&pair[1])) {
            let step = "outside' := (Lang.afterCall outside' \"B_drop'\" ";
            assert!(pair[0].trim().starts_with(step), "{model}");
        }
        assert!(body.contains("← (B_drop' outside')"), "{model}");
    }
    let drop = "{ fn drop(&mut self) { other::go(self.n); } }";
    let reaching = [
        ("struct G<'a> { n: u8, v: &'a mut Vec<u8> }", "G<'_>"),
        ("struct G { n: u8, p: *mut u8 }", "G"),
        (
            "struct G { n: u8, c: std::rc::Rc<std::cell::RefCell<u8>> }",
            "G",
        ),
        ("struct G { n: u8, c: std::sync::Arc<other::Shared> }", "G"),
        ("struct G { n: u8, c: Box<dyn Fn()> }", "G"),
        (
            "struct C { c: std::cell::Cell<u8> }\nstruct G { n: u8, c: Option<C> }",
            "G",
        ),
    ];
    for (declared, ty) in reaching {
        let source =
            format!("{declared}\nimpl Drop for {ty} {drop}\nfn f(g: {ty}) -> u8 {{ g.n }}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("← (G_drop' outside')"), "{model}");
    }
    let source = format!(
        "struct G {{ n: u8 }}\nimpl Drop for G {drop}\nfn f(n: u8) -> u8 {{ let g = G {{ n }}; unsafe {{ other::go() }}; g.n }}"
    );
    let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
    assert!(model.contains("← (G_drop' outside')"), "{model}");
    let kept = [
        "fn f(n: u8) -> B { let b = B(n); b }",
        "fn f(n: u8) -> Option<B> { if n > 3 { None } else { Some(B(n)) } }",
        "fn f(b: &B) -> u8 { b.0 }",
        "fn f(h: &mut H) { h.n = 1; }",
        "fn f(n: u8) -> u8 { let e = E(n); e.0 }",
    ];
    for function in kept {
        let source = format!("{types}{function}");
        strict(&source).unwrap_or_else(|why| panic!("{function}\n{why}"));
    }
}

#[test]
fn a_method_that_the_code_gives_a_type_of_the_library_is_not_replaced() {
    let sources = [
        "trait S { fn sum(&self) -> u8; }\nimpl S for Vec<u8> { fn sum(&self) -> u8 { 4 } }\nfn f(v: Vec<u8>) -> u8 { v.sum() }",
        "trait S { fn sum(&self) -> u8; }\nimpl S for [u8] { fn sum(&self) -> u8 { 4 } }\nfn f(v: &[u8]) -> u8 { v.sum() }",
        "trait S { fn first(&self) -> u8; }\nimpl<T> S for Vec<T> { fn first(&self) -> u8 { 4 } }\nfn f(v: Vec<u8>) -> u8 { v.first() }",
    ];
    for source in sources {
        assert!(strict(source).is_err(), "{source}");
    }
}

#[test]
fn an_own_clone_runs_in_each_copy_of_the_library() {
    let types = "struct W(u8);\nimpl Clone for W { fn clone(&self) -> W { W(self.0 + 1) } }\n";
    let functions = [
        "fn f(a: &mut [W], b: &[W]) { a.clone_from_slice(b); }",
        "fn f(a: &[W]) -> Vec<W> { a.into() }",
        "fn f(a: &mut Vec<W>, b: &[W]) { a.extend_from_slice(b); }",
    ];
    for function in functions {
        let source = format!("{types}{function}");
        assert!(strict(&source).is_err(), "{function}");
        if let Ok(model) = open(&source, "f") {
            assert!(
                !model.contains(" ++ ") && !model.contains("List.append"),
                "{model}"
            );
        }
    }
}

#[test]
fn each_program_of_a_package_is_a_crate_of_its_own() {
    let folder = tempfile::tempdir().expect("a folder");
    let source = "fn limit() -> u8 { 20 }\npub fn f() -> u8 { crate::limit() }\npub fn g() -> u8 { a::limit() }\n";
    std::fs::create_dir_all(folder.path().join("src/bin/large")).expect("a folder");
    let manifest = "[package]\nname = \"a\"\nversion = \"1.0.0\"\n";
    std::fs::write(folder.path().join("Cargo.toml"), manifest).expect("a file");
    let library = "pub fn limit() -> u8 { 10 }\n";
    std::fs::write(folder.path().join("src/lib.rs"), library).expect("a file");
    for file in ["src/bin/tool.rs", "src/bin/large/main.rs"] {
        let file = folder.path().join(file);
        std::fs::write(&file, source).expect("a file");
        for (name, answer) in [("f", "return 20"), ("g", "return 10")] {
            let model = model_in(&file, source, name, None).unwrap_or_else(|why| panic!("{why}"));
            assert!(model.contains(answer), "{model}");
        }
    }
}

#[test]
fn a_place_keeps_the_index_that_it_had_when_the_code_took_it() {
    let next = "fn nx(i: &mut usize) -> usize { *i += 1; *i }\nfn setp(a: &mut usize, b: usize) { *a = b; }\n";
    for (body, wanted) in [
        (
            "let r = &mut v[i]; i += 1; *r = i;",
            " : Int := i
",
        ),
        (
            "for x in &mut v[i..] { i += 1; *x += i; }",
            " : Int := i
",
        ),
        (
            "v[nx(&mut i)] = i;",
            " : Int := i
",
        ),
    ] {
        let source =
            format!("{next}fn f(mut v: Vec<usize>, mut i: usize) -> Vec<usize> {{ {body} v }}");
        let written = strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(written.contains(wanted), "{source}\n{written}");
    }
    let source = format!(
        "{next}fn f(mut v: Vec<usize>, mut i: usize) -> Vec<usize> {{ setp(&mut v[i], nx(&mut i)); v }}"
    );
    let refused = refusal("a.rs", &source, "f");
    assert!(refused.contains("where this call writes"), "{refused}");
}

#[test]
fn a_name_of_the_code_does_not_hide_a_name_that_the_model_uses() {
    let shadowed = "fn rd(v: &mut u8) -> u8 { *v ^= 1; *v }\nfn f(n: u8) -> [u8; 2] { let v = n; let mut v = v & 7; [v, rd(&mut v)] }";
    let written = strict(shadowed).expect("a model");
    assert!(written.contains("let mut v_'"), "{written}");
    let source = "fn f(n: u8, mut v: Vec<u8>) -> u8 { let mut x = n; for q in &mut v { *q = 1; } let mut add = |q: u8| { x = x.wrapping_add(q); }; add(1); add(2); (127 >> (n % 8)).max(x) }";
    let written = strict(source).expect("a model");
    assert!(written.contains("((127 : Int) >>> "), "{written}");
    assert_eq!(written.matches("\n  let mut q : ").count(), 1, "{written}");
    let source = "fn pure(a: u8) -> u8 { a / 2 }\nfn f(n: u8) -> u8 { let max = n.max(3); let some = pure(max); max.max(some) }";
    let written = strict(source).expect("a model");
    for wanted in [
        "def pure' ",
        "let max' : Int := (max n 3)",
        "(max max' some')",
    ] {
        assert!(written.contains(wanted), "{written}");
    }
}

#[test]
fn a_default_method_of_the_code_on_a_type_of_the_library_is_not_ignored() {
    let source = "trait Seq { fn first(&self) -> Option<i32> { Some(42) } }\nimpl Seq for Vec<i32> {}\nfn f(v: Vec<i32>) -> Option<i32> { v.first() }";
    let refused = refusal("a.rs", source, "f");
    assert!(refused.contains("of its own"), "{refused}");
    let source = "fn f(v: Vec<i32>) -> usize { let mut it = v.iter(); let a = it.rposition(|x| *x == 1); it.count() }";
    assert!(strict(source).is_err());
}

#[test]
fn two_values_come_in_the_order_that_the_code_derives() {
    let head = "#[derive(PartialEq, PartialOrd)]\nenum K { A, B(u8) }\n#[derive(PartialEq, PartialOrd)]\nenum N { A = 5, B = 2 }\n";
    for (code, wanted) in [
        (
            "fn f(a: K, b: K) -> bool { a < b }",
            "| K.A => 0 | K.B _ => 1",
        ),
        (
            "fn f(a: Vec<u8>, b: Vec<u8>) -> bool { a >= b }",
            "(!(Lang.precedes ",
        ),
        (
            "fn f(a: Option<u8>, b: Option<u8>) -> bool { a < b }",
            "| none, some _ => true",
        ),
    ] {
        let source = format!("{head}{code}");
        let written = strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(written.contains(wanted), "{written}");
    }
    assert!(strict(&format!("{head}fn f(a: N, b: N) -> bool {{ a < b }}")).is_err());
}

#[test]
fn each_gap_names_its_code_and_the_whole_function_can_be_compared_once_it_is_filled() {
    let source = "fn f(n: u8) -> u8 { let c = other::go(n); n / 2 }";
    let written = open(source, "f").expect("a model");
    for wanted in [
        " gap: other::go -/\nopaque other_go",
        "/-- filled code: a.rs f -/\ndef f.whole (input : Int) : Option Int := (f (input, 0)).map (fun answer => answer.1)",
        "def f.whole.valid (input : Int) : Bool := f.valid (input, 0)",
        "def f.whole.inputs : List Int := [0, 1]",
    ] {
        assert!(written.contains(wanted), "{wanted}\n{written}");
    }
    let outside = open("fn f(c: other::C) -> u8 { c.go() }", "f").expect("a model");
    assert!(!outside.contains("f.whole"), "{outside}");
    assert!(
        !strict("fn f(n: u8) -> u8 { n / 2 }")
            .expect("a model")
            .contains(".whole")
    );
}

#[test]
fn a_function_that_formal_refuses_becomes_one_gap_when_its_types_can_be_read() {
    let gap = |source: &str| {
        let file = std::path::Path::new("a.rs");
        let why = model_in(file, source, "f", None).expect_err("a refusal");
        gap_in(file, source, "f", None, &why)
    };
    let written =
        gap("fn f(v: &mut Vec<u8>, n: u8) -> bool { let k = || { mine!(v); 1 }; k(); n > 3 }")
            .expect("a spec");
    for wanted in [
        "formal could not translate it: line 1, formal cannot translate `mine!(v)`",
        "gap: fn f(v: &mut Vec<u8>, n: u8) -> bool { let k = || { mine!(v); 1 }; k(); n > 3 } -/\nopaque f.any ",
        "/-- filled code: a.rs f -/\ndef f.whole (input : (List Int) × Int) : Option (Bool × (List Int))",
        "def f.whole.inputs : ",
    ] {
        assert!(written.contains(wanted), "{wanted}\n{written}");
    }
    assert!(!written.contains("/-- code: "), "{written}");
    let held =
        "fn f(s: &mut u8, n: u8) -> other::Guard { if n > 3 { return f(s, n - 1); } hidden(s) }";
    let written = gap(held).expect("a spec");
    assert!(written.contains("\nopaque f.any "), "{written}");
}

#[test]
fn a_type_with_a_constant_is_unknown_when_an_impl_is_for_one_value_of_it() {
    let source = "trait Tr { fn t(&self) -> u8 { 1 } }\nstruct L<const N: usize> { n: u8 }\n\
         impl Tr for L<3> { fn t(&self) -> u8 { 2 } }\nimpl Tr for L<4> {}\n\
         fn f(a: &L<4>) -> u8 { a.t() }";
    let model = open(source, "f").expect("a model");
    assert!(model.contains("What `L<4>::t` answers"), "{model}");
    let source = "struct V<const N: usize> { n: u8 }\n\
         impl<const N: usize> V<N> { fn n(&self) -> usize { N } }\n\
         fn f(a: &V<4>, b: &V<3>) -> bool { a.n() == b.n() }";
    let model = open(source, "f").expect("a model");
    assert_eq!(model.matches("← V_n (").count(), 2, "{model}");
    assert_eq!(
        model.matches("(the_constant_N outside')").count(),
        1,
        "{model}"
    );
}

#[test]
fn a_type_named_by_a_path_is_built_matched_and_answered() {
    let own = "mod io { pub struct E(pub u8); pub struct R { pub a: u8 } \
               pub type Result<T> = std::result::Result<T, E>; }\n";
    for body in [
        "fn f(n: u8) -> io::Result<u8> { if n > 3 { Err(io::E(n)) } else { Ok(n) } }",
        "fn f(n: u8) -> u8 { let io::R { a } = (io::R { a: n }); a }",
        "fn f(n: Option<u8>) -> Option<io::E> { n.map(io::E) }",
        "struct Z<T, F = u16> { a: T, b: Option<F> }\nfn f(z: &Z<u8>) -> u8 { z.a }",
        "use std::marker::PhantomData;\nstruct Q<T> { n: u8, k: PhantomData<T> }\n\
         fn f(n: u8) -> u8 { let q: Q<u8> = Q { n, k: PhantomData }; q.n }",
    ] {
        let source = format!("{own}{body}");
        strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
    }
    let shadowed = "struct PhantomData;\nstruct Q { n: u8, k: PhantomData }\n\
         fn f(n: u8) -> Q { Q { n, k: PhantomData } }";
    if let Ok(model) = strict(shadowed) {
        assert!(model.contains("PhantomData"), "{model}");
    }
}

#[test]
fn functions_of_one_name_get_names_that_tell_them_apart() {
    let source = "trait T { fn g(&self) -> u8; }\n\
         impl T for &str { fn g(&self) -> u8 { 1 } }\n\
         impl T for [u8; 2] { fn g(&self) -> u8 { self[0] } }\n\
         struct S;\n\
         impl S {\n#[cfg(one)]\nfn g(&self) -> u8 { 3 }\n#[cfg(not(one))]\nfn g(&self) -> u8 { 4 }\n}";
    let why = refusal("a.rs", source, "g");
    let wanted = "4 functions named `g`: &str.T.g, [u8;2].T.g, S.g@7, S.g@9";
    assert!(why.ends_with(wanted), "{why}");
    let array = open(source, "[u8;2].T.g").expect("a model");
    assert!(array.contains("self : List Int := input"), "{array}");
    assert!(array.contains("code: a.rs [u8;2].T.g -/"), "{array}");
    assert!(array.contains("namespace U82TG\n"), "{array}");
    let text = open(source, "&str.T.g").expect("a model");
    assert!(
        text.contains("some 1") || text.contains("return 1"),
        "{text}"
    );
}

#[test]
fn a_macro_of_another_crate_can_return_and_can_change_what_it_receives() {
    let early = "if let some v'2 := ";
    let cases = [
        (
            "fn f(n: u8) -> u8 { let k: u8 = other::go!(n); k / 2 }",
            vec![early, "return (v'2, outside')", "let k : Int := v'1.1"],
        ),
        (
            "fn f(n: u8) -> u8 { let mut k = n / 2; other::go!(k); k }",
            vec![early, "k := v'1.2.1"],
        ),
        (
            "fn f(n: u8) -> u8 { let m = n / 2; if n > 9 { other::go!(m); } m }",
            vec![early, "let mut m : Int", "m := v'1.2.1"],
        ),
        (
            "fn f(n: &mut u8) -> u8 { let k: u8 = other::go!(n); k / 2 }",
            vec![early, "return (v'2, n, outside')", "n := v'1.2.1"],
        ),
    ];
    for (source, held) in cases {
        assert!(strict(source).is_err(), "{source}");
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        for wanted in held {
            assert!(model.contains(wanted), "{wanted}\n{model}");
        }
    }
    let refers = "Its answer can refer to a value that it changes";
    let kept = open(
        "fn f<'a>(v: &'a mut Vec<u8>) -> Out<'a> { other::go!(v); other::new() }",
        "f",
    );
    assert!(kept.expect("a model").contains(refers));
    let assembly = open(
        "fn f(a: usize) -> usize { let r; unsafe { asm!(\"svc 0\", inlateout(\"x0\") a => r); } r }",
        "f",
    );
    let assembly = assembly.expect("a model");
    assert!(!assembly.contains(early), "{assembly}");
    assert!(assembly.contains("r := v'1.2"), "{assembly}");
    let leaving = open(
        "fn f(a: usize) -> usize { asm!(\"\", options(noreturn)); a }",
        "f",
    );
    assert!(leaving.expect("a model").contains(early));
    let printed = open(
        "fn f(n: u8) -> u8 { tracing::info!(?n, \"x\"); n / 2 }",
        "f",
    );
    let printed = printed.expect("a model");
    assert!(!printed.contains(early), "{printed}");
    let looped = "fn f(n: u8) -> u8 { let mut s = 0; for i in 0..n { other::go!(i); s += 1; } s }";
    let looped = open(looped, "f").expect("a model");
    assert!(looped.contains("gap: other::go!(i) -/"), "{looped}");
}

#[test]
fn a_call_of_another_function_with_the_same_name_is_not_a_call_of_the_function_itself() {
    for source in [
        "pub fn f(bufs: &mut [u8]) -> usize { backend::io::f(bufs) }",
        "impl<R: Other> Read for &mut R { fn f(&mut self, buf: &mut [u8]) -> usize { (**self).f(buf) } }",
    ] {
        assert!(strict(source).is_err(), "{source}");
        if let Err(why) = open(source, "f") {
            panic!("{source}\n{why}");
        }
    }
    let source = "fn f<'a>(v: &'a mut Vec<u8>, n: u8) -> Out<'a> { if n > 3 { let k = f(v, 2); drop(k); } other::go(v) }";
    if let Ok(model) = open(source, "f") {
        panic!("{source}\n{model}");
    }
}

#[test]
fn a_number_whose_type_is_unknown_leaves_a_gap_where_the_code_computes_with_it() {
    for (source, gaps) in [
        (
            "fn f(n: u8) -> usize { let r = other::size(n); (r >> 8) as usize }",
            vec![
                "gap: other::size",
                "gap: other::size()::shr",
                "gap: as usize",
            ],
        ),
        (
            "fn f(n: u8) -> u8 { let r = other::size(n); let l = r.len as usize - other::least(0) as usize; if l > 3 { 1 } else { 2 } }",
            vec![
                "gap: other::size().len",
                "gap: other::least",
                "gap: as usize",
            ],
        ),
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        for gap in gaps {
            assert!(model.contains(&format!("{gap} -/")), "{gap}\n{model}");
        }
    }
    let known = open(
        "fn f(n: u8) -> u16 { let r = other::size(n); let k: u16 = r; r >> 8 }",
        "f",
    );
    let known = known.expect("a model");
    assert_eq!(known.matches(" -/\nopaque").count(), 1, "{known}");
}

#[test]
fn an_attribute_that_changes_no_answer_is_read() {
    for attribute in ["proc_macro_derive(Show)", "mutants::skip"] {
        let source = format!("#[{attribute}]\nfn f(n: u8) -> u8 {{ n / 2 }}");
        strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
    }
    assert!(strict("#[other::twice]\nfn f(n: u8) -> u8 { n / 2 }").is_err());
}

#[test]
fn code_that_returns_early_can_be_a_gap() {
    let early = "if let some v'2 := v'1.";
    for source in [
        "fn f(v: &[u8]) -> Result<u8, u8> { let mut s = 0; for i in v { other::go!(i); s = other::next(s)?; } Ok(s) }",
        "fn f(v: &[u8]) -> u8 { let mut s = 0; for i in v { other::go!(i); if *i > 3 { return 1; } s += 1; } s }",
        "fn f(v: &[u8]) -> u8 { let mut s = 0; loop { other::go!(s); if s > 3 { break; } s += 1; } s }",
    ] {
        assert!(strict(source).is_err(), "{source}");
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("if let some v'"), "{model}");
        assert!(
            model.contains(") -/") && model.contains("gap: other::go!("),
            "{model}"
        );
        assert_eq!(
            model.contains("s := v'1.2"),
            source.contains("go!(s)"),
            "{model}"
        );
    }
    for source in [
        "fn f(v: &[u8]) -> u8 { let mut s = 0; for i in v { s += 1; { other::go!(i); if *i > 3 { break; } } } s }",
        "fn f(v: &[u8]) -> u8 { let mut s = 0; 'a: for i in v { for k in v { other::go!(k); if k > i { continue 'a; } } s += 1; } s }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert_eq!(model.matches(" -/\nopaque").count(), 1, "{model}");
        assert!(model.contains("\n  for "), "{model}");
    }
    let inner =
        "fn f(v: Option<u8>) -> Option<u8> { v.map(|x| { let y = other::go!(x); return y; }) }";
    if let Ok(model) = open(inner, "f") {
        assert!(!model.contains(early), "{model}");
    }
}

#[test]
fn a_variant_that_the_code_imports_hides_a_name_of_the_language() {
    let source = "enum Act { None, Run }\nfn g(a: Act) -> u8 { match a { Act::None => 1, Act::Run => 2 } }\nfn f(n: u8) -> u8 { use Act::*; match n { 1 => g(None), _ => g(Run) } }";
    let model = strict(source).unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("Act.None"), "{model}");
    let matched = "enum Act { None, Run }\nfn f(a: Act) -> u8 { use Act::*; match a { None => 1, Run => 2 } }";
    let model = strict(matched).unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("none"), "{model}");
    let some = "enum Act { Some(u8), Run }\nfn f(n: u8) -> u8 { use Act::*; let a = Some(n); match a { Act::Some(k) => k, Act::Run => 2 } }";
    let model = strict(some).unwrap_or_else(|why| panic!("{why}"));
    assert!(
        model.contains("Act.Some") && !model.contains("(some"),
        "{model}"
    );
    let taken = "enum Act { Some(u8), Run }\nfn f(a: Act) -> u8 { use Act::*; match a { Some(k) => k, _ => 2 } }";
    assert!(strict(taken).is_err());
}

#[test]
fn a_case_becomes_the_number_that_the_code_gives_it() {
    let source = "enum A { X = 3, Y, Z = -1 }\nfn f(a: A) -> u8 { a as u8 }";
    let model = strict(source).unwrap_or_else(|why| panic!("{why}"));
    for number in ["then (3)", "then (4)", "else (-1)"] {
        assert!(model.contains(number), "{number}\n{model}");
    }
    for source in [
        "enum A { X(u8), Y }\nfn f(a: A) -> u8 { a as u8 }",
        "const K: isize = 4;\nenum A { X = K, Y }\nfn f(a: A) -> u8 { a as u8 }",
    ] {
        assert!(strict(source).is_err(), "{source}");
    }
}

#[test]
fn a_gap_can_hold_what_binds_a_name_or_makes_a_value() {
    let cases = [
        (
            "fn f(v: &[u8], s: &mut Option<u8>) -> u8 { for i in v { match s.as_mut() { Some(k) => { *k += other::go!(i); } None => { *s = Some(*i); } } } 1 }",
            "s := (some k)",
        ),
        (
            "fn f(v: &[u8], s: &mut Option<u8>) -> u8 { for i in v { if let Some(k) = s.as_mut() { *k = other::go!(i); } } 1 }",
            "s := (some k)",
        ),
        (
            "fn f(n: u8) -> u8 { let mut r = other::open(n); let mut t = 0; loop { match r.next_of(&mut t) { Err(ref e) if e.kind() == ::std::io::ErrorKind::Interrupted => { other::go!(e); } _ => return t, } } }",
            "t := v'3.2",
        ),
    ];
    for (source, held) in cases {
        assert!(strict(source).is_err(), "{source}");
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{held}\n{model}");
    }
    let outer = "fn f(v: &mut Vec<Vec<u8>>) -> u8 { let k = &mut v[0]; for i in 0..3 { k.push(other::go!(i)); } 1 }";
    let model = open(outer, "f").unwrap_or_else(|why| panic!("{outer}\n{why}"));
    assert!(
        model.contains("v := (List.set v (Int.toNat 0) k)"),
        "{model}"
    );
}

#[test]
fn a_gap_gives_back_only_what_the_code_reads_after_it() {
    let read = "fn f(n: u8) -> u8 { let mut b = vec![0u8; 3]; let mut t = 0u8; if n > 3 { other::go!(t, b); } b[0] }";
    let model = open(read, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains(" b := "), "{model}");
    assert!(!model.contains(" t := "), "{model}");
    for kept in [
        "fn f(n: u8) -> u8 { let mut t = 0u8; while n > 3 { other::go!(t); } t }",
        "fn f(n: u8) -> u8 { let mut t = 0u8; let mut s = 0u8; for i in 0..n { if t > 3 { s = 1; } if other::on(i) { while t < 9 { other::go!(t); } } } s }",
        "fn f(n: u8) -> u8 { let mut t = 0u8; let mut s = 0u8; for i in 0..n { if t > 3 { s = 1; } unsafe { asm!(\"x\", inout(\"a\") t); } } s }",
    ] {
        let model = open(kept, "f").unwrap_or_else(|why| panic!("{kept}\n{why}"));
        assert!(model.contains(" t := "), "{model}");
    }
}

#[test]
fn a_method_that_has_the_name_of_a_local_is_not_that_local() {
    let source = "fn f(w: &[String], n: u8) -> usize { let mut t = 0; if n > 3 { let len = 2; t = len; } let p = w.iter().map(|a| { other::go!(a); a.len() }).max(); t + p.unwrap() }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("gap: w.iter()"), "{model}");
    let named = "fn f(n: u8) -> u8 { let k = other::go(|| { mine!(\"{m}\"); 1 }); k }";
    assert!(open(named, "f").is_ok());
}

#[test]
fn a_value_whose_type_nothing_tells_gets_an_unknown_one() {
    for source in [
        "fn f(n: u8) -> other::Out<Vec<String>> { let mut r = Vec::new(); if n > 3 { r.extend(other::read(n)?.lines().map(str::to_string)); } Ok(r) }",
        "fn f(n: u8) -> u8 { let r = Vec::new(); other::go(n, &r); n / 2 }",
        "fn f<T>(g: impl Fn(Option<&T>) -> u8) -> u8 { other::go(None); 1 }",
    ] {
        assert!(strict(source).is_err(), "{source}");
        if let Err(why) = open(source, "f") {
            panic!("{source}\n{why}");
        }
    }
    assert!(strict("fn f(n: u8) -> u8 { let r = Vec::new(); n / 2 }").is_err());
}

#[test]
fn a_built_in_pattern_can_test_a_value_of_an_unknown_type() {
    for (source, held) in [
        (
            "fn f(k: other::Held) -> u8 { match k { Ok(x) => 1, _ => 2 } }",
            "Ok_matches",
        ),
        (
            "fn f(k: other::Held) -> u8 { if let Some(x) = k { return other::go(x); } 2 }",
            "Some_holds_x",
        ),
        (
            "fn f(k: other::Held) -> u8 { match k { None => 1, _ => 2 } }",
            "None_matches",
        ),
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{held}\n{model}");
    }
}

#[test]
fn a_text_names_a_local_only_between_braces() {
    let plain = "fn f(w: &[String], n: u8) -> usize { let mut t = 0; if n > 3 { let lib = 2; t = lib; } let p = w.iter().map(|a| { other::go!(\"a lib={}\", a); 1usize }).max(); t + p.unwrap() }";
    open(plain, "f").unwrap_or_else(|why| panic!("{why}"));
}

#[test]
fn a_type_without_a_lifetime_keeps_no_reference_to_a_local() {
    let body = "let mut b = vec![0u8; 3]; for i in 0..n { other::go!(i, s, b); } s.put(1); b[0]";
    let own = format!(
        "use std::path::PathBuf;\nstruct S {{ at: PathBuf, n: u8 }}\nimpl S {{ fn put(&mut self, n: u8) {{ self.n = n; }} }}\nfn f(s: &mut S, n: u8) -> u8 {{ {body} }}"
    );
    let model = open(&own, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("gap: other::go!(i, s, b) -/"), "{model}");
    let paths = "use std::path::PathBuf;\nfn f(n: u8) -> usize { let mut a = Vec::new(); let mut b = vec![0u8; 3]; a.push(PathBuf::from(\"x\")); for i in 0..n { other::go!(i, a, b); } a.len() + b.len() }";
    open(paths, "f").unwrap_or_else(|why| panic!("{why}"));
    let lent = format!(
        "struct S<'a> {{ at: other::Path<'a>, n: u8 }}\nimpl<'a> S<'a> {{ fn put(&mut self, n: u8) {{ self.n = n; }} }}\nfn f(s: &mut S, n: u8) -> u8 {{ {body} }}"
    );
    let model = open(&lent, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("gap: other::go!(i, s, b) -/"), "{model}");
    let kept = [
        format!(
            "struct S {{ at: *mut u8, k: other::Path, n: u8 }}\nimpl S {{ fn put(&mut self, n: u8) {{ self.n = n; }} }}\nfn f(s: &mut S, n: u8) -> u8 {{ {body} }}"
        ),
        format!(
            "struct S {{ at: other::Path, n: u8 }}\nimpl S {{ fn put(&mut self, n: u8) {{ self.n = n; }} }}\nunsafe fn f(s: &mut S, n: u8) -> u8 {{ {body} }}"
        ),
        own.replace("s.put(1);", "unsafe { s.put(1); }"),
    ];
    for source in kept {
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(renewed(&model, "b") > 0, "{source}\n{model}");
    }
}

#[test]
fn a_method_with_the_name_of_a_local_does_not_read_it() {
    let source = "struct S { n: u8 }\nfn f(s: &mut S, v: &[u8]) -> usize { let mut iter = other::parts(v); while let Some(p) = iter.next() { other::go!(p, s); } v.iter().count() + s.n as usize }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("s := v'3.2.2.1"), "{model}");
    let shown = "fn f(n: u8) -> u8 { let mut t = 0u8; while n > 3 { other::go!(t); } println!(\"{t}\"); if n > 7 { return other::text(format!(\"{t:?}\")); } 1 }";
    let model = open(shown, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains(" t := "), "{model}");
}

#[test]
fn a_type_parameter_hides_a_trait_with_its_name() {
    let traits = "trait Float { const OFF: i32; fn low() -> u8 { 143 } }\ntrait Bits: Copy { const OFF: i32; fn low() -> u8; }\nimpl Float for f32 { const OFF: i32 = 4242; }\n";
    let constant = format!(
        "{traits}fn f<Float: Bits>(s: Float, e: i64) -> i64 {{ e - i64::from(Float::OFF) }}"
    );
    let model = open(&constant, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("opaque"), "{model}");
    assert!(!model.contains("4242"), "{model}");
    let call = format!("{traits}fn f<Float: Bits>(s: Float) -> u8 {{ Float::low() }}");
    let model = open(&call, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("opaque"), "{model}");
    assert!(!model.contains("143"), "{model}");
}

#[test]
fn a_hint_about_the_size_of_the_code_changes_nothing() {
    for hint in [
        "#[optimize(size)]",
        "#[cfg_attr(feature = \"nightly\", optimize(size))]",
    ] {
        let source = format!(
            "struct S {{ n: u8 }}\nimpl S {{ #[inline]\n{hint}\nfn f(&mut self, n: u8) {{ self.n = n; }} }}"
        );
        open(&source, "f").unwrap_or_else(|why| panic!("{hint}\n{why}"));
    }
}

#[test]
fn a_default_method_of_a_trait_has_a_self_of_an_unknown_type() {
    let held = |method: &str| {
        format!(
            "struct M<P, F> {{ p: P, f: F }}\ntrait Q<I, O> {{ fn low(&self) -> u8 {{ 143 }}\nfn put(&mut self, n: u8);\n{method} }}"
        )
    };
    let method =
        |method: &str| open(&held(method), "f").unwrap_or_else(|why| panic!("{method}\n{why}"));
    let plain = method("fn f(&self, n: u8) -> u8 { n + 1 }");
    assert!(plain.contains("n + 1"), "{plain}");
    method("fn f(self) -> (Self, u8) where Self: Sized { (self, 2) }");
    method("fn f<G>(self, map: G) -> M<Self, G> where Self: Sized { M { p: self, f: map } }");
    let replaced = method("fn f(&self, n: u8) -> u8 { self.low() }");
    assert!(replaced.contains("opaque"), "{replaced}");
    assert!(!replaced.contains("143"), "{replaced}");
    let changed = method("fn f(&mut self, n: u8) -> u8 { self.put(n); self.put(n); n }");
    assert!(changed.contains("opaque"), "{changed}");
}

#[test]
fn a_constant_of_an_inner_block_counts_when_only_that_block_names_it() {
    for source in [
        "fn f(r: bool, n: u8) -> u8 { while r { const H: u8 = 3; if n == H { break; } const J: u8 = H + 1; return J; } 1 }",
        "fn f(n: u8) -> u8 { if n > 7 { const H: u8 = 3; return H; } n }",
        "fn f(n: u8) -> u8 { if n > 7 { fn low(n: u8) -> u8 { n / 2 } return low(n); } n }",
    ] {
        strict(source).unwrap_or_else(|why| panic!("{source}\n{why}"));
    }
    let source = "use other::*;\nfn f(n: u8) -> u8 { if n > 7 { const H: u8 = 3; return H; } H }";
    let why = strict(source).expect_err(source);
    assert!(
        why.to_string().contains("what `H` holds"),
        "{source}\n{why}"
    );
}

#[test]
fn a_function_can_import_the_variants_of_its_own_enum() {
    let own = "fn f(n: u8) -> u8 { enum Act { Go, Stop(u8) } use Act::*; let a = if n > 3 { Stop(n) } else { Go }; match a { Go => 1, Stop(k) => k } }";
    strict(own).unwrap_or_else(|why| panic!("{own}\n{why}"));
    let hidden = "enum Act { Go }\nfn f(n: u8) -> u8 { enum Act { None, Stop(u8) } use Act::*; let a = if n > 3 { Stop(n) } else { None }; match a { None => 1, Stop(k) => k } }";
    if let Ok(model) = strict(hidden) {
        assert!(!model.contains("Option Int := none"), "{model}");
    }
}

#[test]
fn a_literal_of_an_outside_type_translates_the_value_of_each_field() {
    for (source, held) in [
        (
            "fn f(n: u8, s: &[u8]) -> other::Entry { other::Entry { at: n / 2, size: s.len() } }",
            "Int.tdiv n 2",
        ),
        (
            "fn f(n: u8) -> other::Cursor { let low = 3; other::Cursor::Margins { low, top: n + low } }",
            "n + low",
        ),
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{model}");
        assert!(model.contains("with the fields"), "{model}");
        assert!(!model.contains("the code at"), "{model}");
    }
    for source in [
        "fn f(b: &mut Vec<u8>) -> usize { let e = other::Entry { at: b, n: 3 }; e.go(); b.len() }",
        "fn f(n: u8) -> usize { let mut b = vec![n]; let e = other::Entry { at: &mut b, n: 3 }; e.go(); b.len() }",
    ] {
        if let Ok(model) = open(source, "f") {
            assert!(model.contains("b := "), "{source}\n{model}");
        }
    }
}

#[test]
fn a_constant_of_a_type_is_a_pattern() {
    let types = "#[derive(PartialEq, Clone, Copy)]\nstruct Cat;\nimpl Cat { const LU: u8 = 41; const LL: u8 = 42; }\nenum Act { Go, Stop }\nimpl Act { const TOP: u8 = 43; }\n";
    for (function, held) in [
        (
            "fn f(n: u8) -> u8 { match n { Cat::LU => 1, Cat::LL => 2, _ => 3 } }",
            "42",
        ),
        (
            "fn f(n: u8) -> u8 { match n { Cat::LU | Cat::LL => 1, _ => 3 } }",
            "42",
        ),
        (
            "fn f(n: Option<u8>) -> u8 { match n { Some(Cat::LL) => 1, _ => 3 } }",
            "42",
        ),
        (
            "impl Cat { fn f(n: u8) -> bool { matches!(n, Self::LU) } }",
            "41",
        ),
        (
            "fn f(n: u8) -> u8 { match n { Act::TOP => 1, _ => 3 } }",
            "43",
        ),
        (
            "fn f(a: Act) -> u8 { match a { Act::Go => 1, Act::Stop => 3 } }",
            "",
        ),
    ] {
        let source = format!("{types}{function}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains(held), "{model}");
    }
}

#[test]
fn a_borrowed_or_owned_value_is_the_value_itself() {
    let types = "use std::borrow::Cow;\nenum E { Custom(Cow<'static, str>), Other(u8) }\n";
    for function in [
        "fn f(n: u8) -> E { if n > 3 { return E::Custom(\"no\".into()); } E::Other(n) }",
        "fn f(n: u8) -> E { E::Custom(Cow::Borrowed(\"no\")) }",
        "fn f<'a>(s: &'a str) -> Cow<'a, str> { if s.is_empty() { Cow::Owned(String::from(\"no\")) } else { Cow::Borrowed(s) } }",
        "fn f(s: Cow<'_, str>) -> usize { s.len() }",
        "fn f(s: Cow<str>) -> String { s.into_owned() }",
        "fn f(s: Cow<'_, [u8]>) -> Vec<u8> { s.into_owned() }",
        "fn f<'a>(b: &'a [u8]) -> Cow<'a, [u8]> { Cow::Borrowed(&b[1..]) }",
    ] {
        let source = format!("{types}{function}");
        strict(&source).unwrap_or_else(|why| panic!("{function}\n{why}"));
    }
    for function in [
        "fn f(s: Cow<'_, str>) -> u8 { match s { Cow::Borrowed(_) => 1, Cow::Owned(_) => 2 } }",
        "fn f(s: Cow<'_, str>) -> bool { matches!(s, Cow::Borrowed(_)) }",
        "fn f(s: &Cow<'_, str>) -> bool { s.is_borrowed() }",
    ] {
        let source = format!("{types}{function}");
        if let Ok(model) = strict(&source) {
            panic!("{function}\n{model}");
        }
    }
    let own = "struct Cow<T> { n: T, k: u8 }\nfn f(c: Cow<u8>) -> u8 { c.k }";
    let why = strict(own).expect_err("a type of its own");
    assert!(why.to_string().contains("meaning of its own"), "{why}");
}

#[test]
fn a_number_made_by_a_cast_keeps_no_reference() {
    for source in [
        "fn f(v: &mut other::Buf) -> i32 { let k = v.at() as i32; k }",
        "fn f(n: i32) -> i32 { let mut v = other::Buf::new(n); let k = v.at() as i32; v.go(k); k }",
    ] {
        open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
    }
    let pointer = "fn f(b: u8) -> usize { let mut v = vec![b, 3]; let k = other::at(&mut v) as *mut u8; other::go(k); v.len() }";
    let model = open(pointer, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(renewed(&model, "v") > 0, "{model}");
}

#[test]
fn an_outside_value_is_written_as_an_unknown_text() {
    for source in [
        "fn f(p: &other::Cmd) -> String { let c = format!(\"{}\", p.id()); format!(\"{}\", c) }",
        "fn f(p: &other::Cmd) -> String { let c = p.id(); let d = p.all(); format!(\"{}{}\", c, d) }",
        "fn f(p: &other::Cmd, n: u8) -> String { format!(\"{} at {}\", p, n) }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("written as text"), "{model}");
        assert!(!model.contains("the code at"), "{model}");
    }
    let number = "fn f(n: u8) -> String { let k = 3; format!(\"{}{}\", n, k) }";
    let model = strict(number).unwrap_or_else(|why| panic!("{why}"));
    assert!(model.matches("Lang.decimal ").count() >= 2, "{model}");
}

#[test]
fn a_closure_for_outside_code_can_use_another_closure() {
    for source in [
        "fn f(n: u8) -> u8 { let stop = || panic!(\"no {}\", n); other::made(3).unwrap_or_else(|_| stop()) }",
        "fn f(n: u8) -> u8 { let two = |k: u8| k / 2 + n; let more = |k: u8| two(k) + 1; other::made(3).unwrap_or_else(|e| more(3)) }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        let mut calls = model.lines().filter(|line| line.contains("← (other_made"));
        assert!(calls.any(|line| line.ends_with(" n)")), "{model}");
    }
    for source in [
        "fn f(n: u8) -> u8 { let mut k = n; let mut more = || { k += 1; k }; let a = other::made(3).unwrap_or_else(|e| more()); a + k }",
        "fn f(n: u8) -> u8 { let k = n; let two = |a: u8| a / 2 + k; let k = 9u8; other::made(3).unwrap_or_else(|e| two(3)) + k }",
    ] {
        if let Ok(model) = open(source, "f") {
            assert!(!model.contains("unwrap_or_else` with"), "{source}\n{model}");
        }
    }
}

#[test]
fn a_macro_that_writes_is_the_whole_arm_of_a_match() {
    for source in [
        "fn f(n: u8) { match n { 0 => print!(\"a\"), k => println!(\"{k}\") } }",
        "fn f(v: &[u8]) -> usize { let mut n = 0; for e in v { match e { 0 => print!(\"a\"), _ => n += 1 } } n }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("the code at"), "{model}");
        assert!(model.contains("(print"), "{model}");
    }
}

#[test]
fn a_list_of_a_computed_size_asks_first_whether_there_is_room() {
    for (source, held) in [
        (
            "fn f(n: usize) -> Vec<u8> { vec![7u8; n] }",
            "List.replicate (Int.toNat n) 7",
        ),
        (
            "fn f(n: usize) -> Option<Vec<u8>> { let k = n.checked_mul(2)?; Some(vec![7u8; k]) }",
            "List.replicate (Int.toNat k) 7",
        ),
        (
            "fn f(n: usize) -> Vec<u8> { let mut v = Vec::with_capacity(n); v.push(3); v }",
            "++ [3]",
        ),
        ("fn f(x: &[u8], n: usize) -> Vec<u8> { x.repeat(n) }", "x"),
        (
            "fn f(b: &[u8]) -> Result<Vec<u8>, other::E> { Ok(vec![0u8; other::len(b)?]) }",
            "List.replicate",
        ),
    ] {
        let why = strict(source).expect_err(source);
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("room for so many items"), "{why}\n{model}");
        assert!(model.contains(held), "{model}");
        assert!(!model.contains("the code at"), "{model}");
        assert!(model.matches("← (other_len").count() <= 1, "{model}");
    }
}

#[test]
fn a_negative_number_with_a_point_is_one_unknown_number() {
    for source in [
        "const A: f64 = -7.0e-09;\nfn f(x: f64) -> f64 { x * A }",
        "fn f(x: f64) -> f64 { let y: f64 = -7.0e-09; x * y }",
        "fn f(x: f32) -> bool { x < -7.0e-09 }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("the code at"), "{model}");
        assert!(model.contains("-7.0e-09"), "{model}");
    }
}

#[test]
fn an_item_read_without_a_check_is_read_with_one() {
    for (source, same) in [
        (
            "fn f(v: &[u8], i: usize) -> u8 { unsafe { *v.get_unchecked(i) } }",
            "fn f(v: &[u8], i: usize) -> u8 { unsafe { v[i] } }",
        ),
        (
            "fn f(v: &mut [u8], i: usize) { unsafe { *v.get_unchecked_mut(i) = 3; } }",
            "fn f(v: &mut [u8], i: usize) { unsafe { v[i] = 3; } }",
        ),
        (
            "fn f(v: &[u8], i: usize) -> usize { unsafe { v.get_unchecked(i..).len() } }",
            "fn f(v: &[u8], i: usize) -> usize { unsafe { v[i..].len() } }",
        ),
    ] {
        let found = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        let wanted = open(same, "f").unwrap_or_else(|why| panic!("{same}\n{why}"));
        assert_eq!(found, wanted);
    }
    let own = "struct S(u8);\nimpl S { fn get_unchecked(&self, i: usize) -> u8 { self.0 } }\nfn f(s: S, i: usize) -> u8 { s.get_unchecked(i) }";
    let model = open(own, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("← S_get_unchecked (s, i)"), "{model}");
}

#[test]
fn a_mutable_slice_that_moves_forward_is_a_place_in_the_first_one() {
    let step = "fn w(o: &mut [u8]) -> usize { if o.len() > 0 { o[0] = 1; 1 } else { 0 } }\n";
    for (source, same) in [
        (
            "fn f(o: &mut [u8]) -> usize { let mut p = o; let mut n = 0; while !p.is_empty() { p[0] = 7; p = &mut p[1..]; n += 1; } n }",
            "fn f(o: &mut [u8]) -> usize { let mut p_at: usize = 0; let mut n = 0; while !o[p_at..].is_empty() { o[p_at..][0] = 7; p_at += o[p_at..].len() - o[p_at..][1..].len(); n += 1; } n }",
        ),
        (
            "fn f(mut p: &mut [u8], n: usize) -> usize { let k = w(p); p = &mut std::mem::take(&mut p)[k..]; w(&mut *p) + n }",
            "fn f(p: &mut [u8], n: usize) -> usize { let mut p_at: usize = 0; let k = w(&mut p[p_at..]); p_at += p[p_at..].len() - p[p_at..][k..].len(); w(&mut p[p_at..]) + n }",
        ),
    ] {
        let source = format!("{step}{source}");
        let found = strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        let wanted = strict(&format!("{step}{same}")).unwrap_or_else(|why| panic!("{same}\n{why}"));
        assert_eq!(found, wanted);
    }
    for source in [
        "fn f(o: &mut [u8]) -> &mut [u8] { let mut p = o; p = &mut p[1..]; p }",
        "fn f(o: &mut [u8]) { let mut p = o; p = &mut p[1..]; let mut g = || p[0] = 1; g(); }",
        "fn f(o: &mut [u8], q: &mut [u8]) { let mut p = o; p = &mut p[1..]; p = q; p[0] = 1; }",
        "fn f(o: &mut [u8]) { let mut p = o; p = &mut p[1..]; { let p = 3; other::go(p); } p[0] = 1; }",
        "fn f(o: &mut [u8], p_at: usize) { let mut p = o; p = &mut p[p_at..]; p[0] = 1; }",
    ] {
        if let Ok(model) = open(source, "f") {
            assert!(!model.contains("p_at +"), "{source}\n{model}");
            assert!(!model.contains("let mut p_at"), "{source}\n{model}");
        }
    }
}

#[test]
fn a_loop_can_give_a_value_of_each_type() {
    let types = "#[derive(PartialEq)]\npub enum S { Ok, End }\npub struct K { s: S }\n";
    for (source, start) in [
        (
            "fn f(n: u8) -> u8 { let r = loop { if n > 3 { break S::Ok; } break S::End; }; match r { S::Ok => 1, _ => 0 } }",
            " := (default : S)",
        ),
        (
            "fn f(n: u8) -> u8 { let r = loop { if n > 3 { break Err(S::Ok); } break Ok(K { s: S::End }); }; match r { Ok(_) => 1, Err(_) => 0 } }",
            " := (default : ",
        ),
        (
            "fn f(n: u8) -> u8 { let r = loop { if n > 3 { break n; } break 7; }; r }",
            " : Int := (0 : Int)",
        ),
    ] {
        let source = format!("{types}{source}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(start), "{model}");
    }
}

#[test]
fn a_call_that_never_returns_stands_where_a_value_is_wanted() {
    let stop = "fn stop(k: u8) -> ! { panic!(\"no {}\", k) }\n";
    for source in [
        "fn f(n: Option<u8>) -> u8 { n.unwrap_or_else(|| stop(3)) }",
        "fn f(n: Option<u8>) -> u8 { match n { Some(k) => k, None => stop(3) } }",
        "fn f(n: Option<u8>) -> u8 { let end = || panic!(\"no\"); match n { Some(k) => k, None => end() } }",
        "fn f(n: Option<u8>) -> u8 { let end = || panic!(\"no\"); n.unwrap_or_else(|| end()) }",
        "fn f(n: Option<u8>) -> u8 { let k = if n.is_none() { stop(3) } else { 4 }; k }",
        "fn f(n: Option<u8>) -> u8 { if n.is_none() { stop(3); } n.unwrap_or(2) }",
    ] {
        let source = format!("{stop}{source}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        let (_, body) = model.split_once("\ndef f (").expect("a model");
        assert!(body.contains("none\n"), "{model}");
    }
    let early = "fn f(n: Option<u8>) -> u8 { let end = || { return 3; }; match n { Some(k) => k, None => end() } }";
    let model = strict(early).unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("=> 3) ())"), "{model}");
}

#[test]
fn a_function_handed_on_under_the_same_name_ends() {
    let source =
        "fn f<F: FnMut()>(user: F) { g(user); }\nfn g<F: FnMut()>(user: F) { other::go(user); }\n";
    let thread = std::thread::Builder::new().stack_size(1 << 24);
    let done = thread.spawn(move || open(source, "f").map(|model| model.contains("def f (")));
    assert_eq!(done.expect("a thread").join().expect("an end"), Ok(true));
}

#[test]
fn a_name_that_two_blocks_declare_means_the_nearest_one() {
    for (source, answers) in [
        (
            "fn g(n: i64) -> i64 { n + 100 }\nfn f(n: i64) -> i64 { if n > 1 { fn g(n: i64) -> i64 { n } return g(n); } g(n) }",
            vec!["← g_0_33 (n)", "← g (n)"],
        ),
        (
            "const H: u8 = 9;\nfn f(n: u8) -> u8 { if n > 7 { const H: u8 = 3; return H; } H }",
            vec!["return 3", "return 9"],
        ),
        (
            "fn f(n: u8) -> u8 { if n > 7 { const H: u8 = 3; return H; } else { const H: u8 = 4; return H; } }",
            vec!["return 3", "return 4"],
        ),
        (
            "fn f(n: u8) -> u8 { if n > 7 { const H: u8 = 3; if n > 8 { const H: u8 = 5; return H; } return H; } n }",
            vec!["return 5", "return 3", "return n"],
        ),
        (
            "fn f(n: u8) -> u8 { if n > 3 { type T = u16; let k: T = 300; return (k / 100) as u8; } else { type T = u8; let k: T = 9; return k; } }",
            vec!["300", "9"],
        ),
        (
            "pub enum K { A, B(u8) }\nfn f(k: K) -> u8 { if true { use K::*; match k { A => 1, B(n) => n } } else { 0 } }",
            vec!["1", "0"],
        ),
        (
            "pub enum K { A, B(u8) }\npub enum P { A, B }\npub struct S { k: K, p: P }\nfn f(s: S) -> u8 { use K::*; match s.k { A => match s.p { ref p => { use P::*; match *p { A => 11, B => 12 } } }, B(n) => n } }",
            vec!["11", "12"],
        ),
    ] {
        let model = strict(source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        let (_, mut body) = model.split_once("\ndef f (").expect("a model");
        for answer in answers {
            let at = body
                .find(answer)
                .unwrap_or_else(|| panic!("{answer}\n{model}"));
            body = &body[at + answer.len()..];
        }
    }
    let source = "fn f(n: u8) -> u8 { fn low(n: u8) -> u8 { n } if n > 7 { fn low(n: u8) -> u8 { n / 2 } let low = 3; return low; } low(n) }";
    let why = strict(source).expect_err(source);
    assert!(why.to_string().contains("inner block"), "{source}\n{why}");
}

#[test]
fn a_parameter_behind_dyn_takes_the_type_that_the_call_gives() {
    let own = "trait T { fn size(&self) -> u8; }\nstruct A(u8);\nimpl T for A { fn size(&self) -> u8 { self.0 / 2 } }\nstruct B;\nimpl T for B { fn size(&self) -> u8 { 7 } }\nfn g(t: &dyn T, n: u8) -> u8 { t.size() / n }\n";
    let source = format!("{own}fn f(n: u8) -> u8 {{ g(&A(n), 1) + g(&B, 2) }}");
    let model = strict(&source).unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("tdiv") && model.contains('7'), "{model}");
    let outside = "fn put(n: u8, b: &mut dyn std::io::Write) { b.write_all(&[n]); }\n";
    for source in [
        "fn f(mut o: std::fs::File) { put(3, &mut o); put(4, &mut o); }",
        "fn f(p: &std::path::Path) -> Result<u8, std::io::Error> { let mut o = std::fs::File::create(p)?; put(3, &mut o); Ok(3) }",
    ] {
        let source = format!("{outside}{source}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("the code at"), "{model}");
        assert!(model.contains("def put"), "{model}");
    }
    let two = "fn g(a: &dyn other::T, b: &dyn other::T) -> bool { a.size() == b.size() }\nfn f(a: other::A, b: other::B) -> bool { g(&a, &b) }";
    let model = open(two, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("(dyn_other_T_from outside' a)"), "{model}");
    assert!(model.contains("(dyn_other_T_from' outside' b)"), "{model}");
}

#[test]
fn a_parameter_that_only_reads_keeps_no_way_to_write() {
    let own = "pub trait Gen { fn name(&self, n: &str) -> String; fn any(&self, n: other::N) -> other::N; }\nfn long(k: &str) -> usize { k.len() }\n";
    for source in [
        "fn f<G: Gen>(gen: G, cmd: &mut other::C) -> String { let name = gen.name(cmd.get()); cmd.go(); name }",
        "fn f<G: Gen>(gen: G, cmd: &mut other::C) -> String { let name = gen.name(cmd.get().unwrap()); cmd.go(); name }",
        "fn f<G: Gen>(gen: G, cmd: &mut other::C) -> String { let k: &str = cmd.get(); let name = gen.name(k); cmd.go(); name }",
        "fn f(cmd: &mut other::C) -> usize { let k = long(cmd.get()); cmd.go(); k }",
        "fn f<G: Gen>(gen: G, cmd: &mut other::C) -> other::F { let name = gen.name(cmd.get()); let q = other::path(name); let r = other::go(&q); cmd.go(); r }",
        "fn f(cmd: &mut other::C) -> other::F { let k = long(cmd.get()); let q = other::path(k); let r = other::go(&q); cmd.go(); r }",
    ] {
        let source = format!("{own}{source}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("the code at"), "{model}");
    }
    let source = "fn f<G: Gen>(gen: G, cmd: &mut other::C) -> usize { let k = gen.any(cmd.get()); cmd.go(); k.len() }";
    let model = open(&format!("{own}{source}"), "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("the code at"), "{model}");
    let source = "fn f<G: Gen>(gen: G, v: &mut Vec<u8>) -> usize { let k = gen.any(v.iter_mut()); v.push(1); other::go(k); v.len() }";
    if let Ok(model) = open(&format!("{own}{source}"), "f") {
        assert!(model.contains("the code at"), "{model}");
    }
}

#[test]
fn a_condition_in_a_macro_keeps_its_words() {
    let source = "macro_rules! pick { ($n:expr) => { match $n { #[cfg(target_has_atomic = \"8\")] 1 => 5, #[cfg(target_os = \"windows\")] 2 => 6, k => k } }; }\nfn f(n: u8) -> u8 { pick!(n) }";
    let model = strict(source).unwrap_or_else(|why| panic!("{why}"));
    assert!(
        model.contains("pure 5") && !model.contains("pure 6"),
        "{model}"
    );
}

#[test]
fn a_long_sum_of_an_outside_type_takes_no_longer_for_each_part() {
    let sum = vec!["m.a * m.b"; 40].join(" - ");
    let source = format!(
        "use core::ops::{{Mul, Sub}};\nuse other::One;\nstruct M<T> {{ a: T, b: T }}\nfn f<T: Copy + Mul<T, Output = T> + Sub<T, Output = T> + One>(m: M<T>) -> T {{ {sum} }}"
    );
    let (sender, receiver) = std::sync::mpsc::channel();
    std::thread::spawn(move || sender.send(open(&source, "f")));
    let model = receiver.recv_timeout(std::time::Duration::from_secs(20));
    let model = model
        .expect("a model in time")
        .unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("the code at"), "{model}");
}

#[test]
fn a_side_in_brackets_runs_once() {
    for source in [
        "fn f(k: f32, a: f32, b: f32) -> f32 { k * (a - b) }",
        "fn f(k: f32, a: f32, b: f32) -> f32 { (a - b) * k }",
        "fn f(k: f32, a: f32, b: f32) -> f32 { ((a - b)) / k }",
        "fn f(k: f32, a: f32, b: f32) -> f32 { k * { a - b } }",
        "fn f(k: f32, a: f32, b: f32) -> f32 { (match k > a { true => a - b, false => a }) / 2.0 }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert_eq!(model.matches("(f32_sub outside'").count(), 1, "{model}");
    }
    let source = "fn f(k: f32, a: f32) -> f32 { k * (other::g(a)) }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert_eq!(model.matches("(other_g outside'").count(), 1, "{model}");
}

#[test]
fn an_imported_struct_takes_the_fields_that_the_code_gives() {
    let own = "use other::{Shape, Win};\n";
    for (source, part) in [
        (
            "fn f(n: u16) -> Win { Win { row: n, col: 3 } }",
            "with the fields row, col",
        ),
        (
            "fn f(n: u16) -> Shape { Shape::Box { top: n, side: other::g(n) } }",
            "with the fields top, side",
        ),
        (
            "fn f(n: u16) -> Win { Win { row: n, ..Win::default() } }",
            "with the fields row and the rest of another value",
        ),
        (
            "fn f(n: Option<u16>) -> Option<Win> { Some(Win { row: n?, col: 1 }) }",
            "with the fields row, col",
        ),
    ] {
        let model = open(&format!("{own}{source}"), "f");
        let model = model.unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("the code at"), "{model}");
        assert!(model.contains(part), "{model}");
    }
}

#[test]
fn a_function_held_in_a_value_is_called() {
    let own = "enum How { Own(fn(u8) -> u8), Twice }\nstruct Held { how: fn(u8) -> u8 }\nstruct Boxed { how: Box<dyn FnMut(u8) -> u8> }\nstruct Any<F> { how: F }\nfn twice(x: u8) -> u8 { x * 2 }\n";
    for source in [
        "fn f(h: &How, x: u8) -> u8 { match h { How::Own(g) => (g)(x), How::Twice => x } }",
        "fn f(h: &Held, x: u8) -> u8 { (h.how)(x) }",
        "fn f(h: &Held, x: u8) -> u8 { (h.how)(x) + 1 }",
        "fn f(h: &Held, x: u8) -> u8 { (h\n.how)(x) }",
        "fn f(h: &mut Boxed, x: u8) -> u8 { (h.how)(x) }",
        "fn f<F: Fn(u8) -> u8>(h: &Any<F>, x: u8) -> u8 { (h.how)(x) }",
    ] {
        let model = open(&format!("{own}{source}"), "f");
        let model = model.unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("the code at"), "{model}");
        assert!(model.contains("_call outside'"), "{model}");
    }
    let model = strict(&format!("{own}fn f(x: u8) -> u8 {{ (twice)(x) }}"));
    let model = model.unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("twice"), "{model}");
}

#[test]
fn the_size_of_an_unknown_type_is_a_number_nothing_tells() {
    for source in [
        "use std::mem;\nfn f<A, B>(n: u8) -> bool { mem::size_of::<A>() == mem::size_of::<B>() }",
        "use other::Win;\nfn f(n: usize) -> usize { n * std::mem::size_of::<Win>() }",
        "fn f<T>(n: usize) -> usize { n * core::mem::size_of::<Option<T>>() }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("the code at"), "{model}");
        assert!(
            model.contains("Option Int") || model.contains(": Int"),
            "{model}"
        );
    }
    let model = strict("fn f(n: usize) -> usize { n + std::mem::size_of::<u32>() }");
    assert!(
        model
            .unwrap_or_else(|why| panic!("{why}"))
            .contains("n + 4")
    );
}

#[test]
fn a_call_of_outside_code_runs_once() {
    for source in [
        "fn f(p: &other::P) -> f32 { other::g(p) as f32 }",
        "fn f(p: &other::P) -> f32 { -(other::g(p) as f32) }",
        "fn f(p: &other::P) -> f32 { other::g(p) as u8 as f32 }",
        "fn f(p: &other::P) -> other::P { -other::g(p) }",
        "fn f(p: &other::P) -> f32 { let k: other::K = other::h(1); k.go(other::g(p)) as f32 }",
        "fn f(p: &other::P) -> f32 { other::g(p).x as f32 }",
        "fn f(p: &other::P) -> bool { other::g(p).x == 2.0 }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(
            model.matches("(other_g outside'").count() < 2,
            "{source}\n{model}"
        );
    }
}

#[test]
fn an_answer_of_an_unknown_type_meets_a_number() {
    for source in [
        "fn f(d: i32) -> bool { other::io(d) == 0 }",
        "fn f(d: i32) -> i32 { if other::io(d) == -1 { 1 } else { 2 } }",
        "fn f(d: i32) -> bool { let r = other::io(d); r != 0 && r < 7 }",
        "fn f(d: i32) -> u16 { let r = other::io(d); r as u16 }",
        "fn f(p: &other::P) -> bool { p.feat() & 4 != 0 }",
        "fn f<T>(n: u8) -> bool { std::mem::align_of::<T>() >= 8 }",
        "fn f(p: &other::P) -> u16 { (p.y - p.top) as u16 }",
        "fn f(p: &other::P) -> other::F { other::F::A | other::F::B }",
        "fn f(p: other::P, k: other::P) -> bool { (p ^ k) << 2 != 0 }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("the code at"), "{model}");
    }
    let source = "fn g(n: i32) -> i32 { n }\nfn f(d: i32) -> bool { let r = other::io(d); r == 0 && g(r) == 1 }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(
        model.contains("Option Int") && model.contains("== 0"),
        "{model}"
    );
}

#[test]
fn a_pattern_can_test_an_answer_of_an_unknown_type() {
    for source in [
        "fn f(d: i32) -> u8 { match other::io(d) { 0 => 1, _ => 2 } }",
        "fn f(d: i32) -> u8 { match other::io(d) { 0 | 1 => 1, 2..=5 => 3, -1 => 4, _ => 2 } }",
        "fn f(k: other::K) -> u8 { match k.0 { 0 => 1, _ => 2 } }",
        "fn f(x: f32) -> u8 { match x { 0.0 => 1, _ => 2 } }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("the code at"), "{source}\n{model}");
        assert!(model.contains(" matches 0"), "{source}\n{model}");
    }
}

#[test]
fn a_value_of_an_outside_type_changes_through_its_own_operator() {
    for (source, call) in [
        (
            "fn f(d: other::K) -> other::K { let mut n = d; n |= other::K::A; n }",
            "other::K::bitor_assign",
        ),
        (
            "fn f(d: i32) -> bool { let mut n = other::io(d); n += 1; n > 3 }",
            "other::io()::add_assign",
        ),
        (
            "struct S { k: other::K }\nfn f(s: &mut S) { s.k <<= 2; }",
            "other::K::shl_assign",
        ),
        (
            "fn f(x: f32, y: f32) -> f32 { let mut a = x; a += y; a }",
            "f32::add",
        ),
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("the code at"), "{source}\n{model}");
        assert!(model.contains(call), "{source}\n{model}");
    }
    let source = "fn f(k: &mut u8, d: other::K) -> u8 { let mut n = d; n += &mut *k; *k }";
    if let Ok(model) = open(source, "f") {
        assert!(model.contains("the code at"), "{model}");
    }
}

#[test]
fn an_answer_that_a_statement_throws_away_keeps_no_reference() {
    let file = "use std::fs::File;\nuse std::io::Read;\n";
    for source in [
        "fn f(p: &str) -> Option<String> { let mut file = File::open(p).ok()?; let mut buf = String::new(); file.read_to_string(&mut buf).ok()?; Some(buf) }",
        "fn f(p: &str) -> String { let mut file = other::open(p); let mut buf = String::new(); let _ = other::read(&mut buf); buf }",
        "fn f(p: &str) -> String { let mut buf = String::new(); other::read(p, &mut buf).unwrap(); buf }",
    ] {
        let model = open(&format!("{file}{source}"), "f");
        let model = model.unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(
            overwrites(&model) && !model.contains("keep a reference"),
            "{source}\n{model}"
        );
    }
    for source in [
        "fn f(p: &str) -> String { let mut keep = other::keep(p); let mut buf = String::new(); keep.hold(&mut buf); keep.go(); buf }",
        "fn f(p: &str) -> String { let mut buf = String::new(); let k = other::read(p, &mut buf); other::go(k); buf }",
    ] {
        if let Ok(model) = open(&format!("{file}{source}"), "f") {
            assert!(
                model.contains("keep a reference")
                    || model.contains("the code at")
                    || renewed(&model, "buf") > 0,
                "{model}"
            );
        }
    }
}

#[test]
fn a_value_taken_out_of_a_place_cannot_write_to_it() {
    let own = "use std::mem;\n#[derive(Default)]\npub enum T { #[default] Out, Err, Pipe(Box<dyn std::io::Write>) }\npub struct S { t: T, n: bool }\n";
    for source in [
        "fn f(s: &mut S) -> other::W { let t = mem::take(&mut s.t); match t { T::Out => other::W::out(s.n), T::Err => other::W::err(s.n), T::Pipe(p) => other::W::pipe(p) } }",
        "fn f(s: &mut S) -> other::W { match mem::take(&mut s.t) { T::Out => other::W::out(s.n), T::Err => other::W::err(s.n), T::Pipe(p) => other::W::pipe(Box::new(p)) } }",
        "fn f(s: &mut S) -> other::W { match mem::replace(&mut s.t, T::Err) { T::Out => other::W::out(s.n), T::Err => other::W::err(s.n), T::Pipe(p) => other::W::pipe(p) } }",
    ] {
        let model = open(&format!("{own}{source}"), "f");
        let model = model.unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("the code at"), "{source}\n{model}");
    }
}

#[test]
fn the_text_of_one_name_is_a_literal() {
    for source in [
        "fn f(s: &str) -> u8 { match s { stringify!(A) => 1, _ => 2 } }",
        "fn f(s: &str) -> u8 { macro_rules! m { ($($v:ident),*) => { match s { $( stringify!($v) => return 1, )* _ => {} } } } m!(A, B); 2 }",
        "fn f(s: &str) -> bool { s == stringify!(A) }",
    ] {
        let model = strict(source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("\"A\""), "{source}\n{model}");
    }
}

#[test]
fn a_choice_starts_with_the_case_that_the_code_marks() {
    let own = "#[derive(Default)]\npub enum V { Out, #[default] Err }\n#[derive(Default)]\npub struct W { v: V, n: u8 }\n";
    for source in [
        "fn f(n: u8) -> bool { matches!(V::default(), V::Err) }",
        "fn f(n: u8) -> V { Default::default() }",
        "fn f(n: u8) -> V { W::default().v }",
        "fn f(s: &mut V) -> V { std::mem::take(s) }",
    ] {
        let before = "macro_rules! one { () => { 1 } }\nfn g(s: &str) -> bool { (s) == stringify!(A) && one!() == 1 }\n";
        let later = strict(&format!("{before}{own}{source}\n{before}").replacen("fn g", "fn h", 1));
        assert!(later.is_ok_and(|model| model.contains("V.Err")), "{source}");
        let model = strict(&format!("{own}{source}"));
        let model = model.unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("V.Err"), "{source}\n{model}");
    }
}

#[test]
fn a_macro_of_the_function_hides_the_one_of_the_library() {
    let source =
        "fn f(n: i64) -> i64 { macro_rules! assert { ($a:expr) => {}; } assert!(n > 3); n }";
    let model = strict(source).unwrap_or_else(|why| panic!("{why}"));
    assert!(
        model.contains("  return n\n") && !model.contains("n > 3"),
        "{model}"
    );
}

#[test]
fn the_input_and_output_of_the_library_answer_what_it_declares() {
    let own = "use std::fs::File;\nuse std::io::{self, Read, Write};\n";
    for source in [
        "fn f(p: &str) -> io::Result<String> { let mut file = File::open(p)?; let mut buf = String::new(); file.read_to_string(&mut buf)?; Ok(buf) }",
        "fn f(p: &str) -> io::Result<usize> { let mut file = File::open(p)?; let mut buf = String::new(); let n = file.read_to_string(&mut buf)?; Ok(n + buf.len()) }",
        "fn f(p: &str) -> Option<String> { let mut file = File::open(p).ok()?; let mut buf = String::new(); match file.read_to_string(&mut buf) { Ok(_) => Some(buf), Err(_) => None } }",
        "fn f(r: &mut impl Read) -> io::Result<u8> { let mut b = [0u8; 4]; let n = r.read(&mut b)?; if n == 0 { return Ok(0); } Ok(b[0]) }",
        "fn f<R: Read>(r: &mut R) -> io::Result<u8> { let mut b = [0u8; 4]; let n = r.read(&mut b)?; if n == 0 { return Ok(0); } Ok(b[0]) }",
        "fn f(r: &mut dyn Read) -> io::Result<u8> { let mut b = [0u8; 4]; r.read_exact(&mut b)?; Ok(b[0]) }",
        "fn f(s: &str) -> Option<String> { let mut line = String::new(); match io::stdin().read_line(&mut line) { Ok(0) => None, Ok(_) => Some(line), Err(_) => None } }",
    ] {
        let model = open(&format!("{own}{source}"), "f");
        let model = model.unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(overwrites(&model), "{source}\n{model}");
    }
    let source = "use other::Read;\nfn f<R: Read>(r: &mut R) -> u8 { let mut b = [0u8; 4]; let n = r.read(&mut b); r.go(); b[0] }";
    if let Ok(model) = open(source, "f") {
        assert!(!model.contains("std_io_Error"), "{model}");
    }
}

fn gapped(source: &str) -> Result<String, Refusal> {
    let file = std::path::Path::new("a.rs");
    let why = model_in(file, source, "f", None).expect_err("a refusal");
    gap_in(file, source, "f", None, &why)
}

#[test]
fn a_refused_function_keeps_what_comes_before_the_code_that_formal_cannot_translate() {
    let source = "fn f(n: u8, v: &mut Vec<u8>) -> u8 { if n > 9 { return 1; } let m = n + 1; let k = || { mine!(v); 1 }; k(); m }";
    let model = gapped(source).unwrap();
    for wanted in [
        "gap: let k = || { mine!(v); 1 }; k(); m -/",
        "(u8 (n + 1))",
        "return (1, v, outside')",
        "(n : Int) (x0 : Int) (x1 : (List Int)) (x2 : Int) : Option (Int × (List Int))",
    ] {
        assert!(model.contains(wanted), "{wanted}\n{model}");
    }
}

#[test]
fn the_rest_of_a_function_gets_each_value_that_can_reach_it() {
    let source = "fn f(n: u8, v: &mut Vec<u8>) -> u8 { let c = n / 2; let d = n / 3; let k = || { mine!(v); 1 }; k(); d }";
    let model = gapped(source).unwrap();
    let call = model.lines().find(|line| line.contains("← (f_line_1"));
    let call = call.unwrap_or_else(|| panic!("{model}"));
    for name in ["c", "d", "n", "v"] {
        let given = call
            .trim_end_matches(')')
            .split(' ')
            .any(|word| word == name);
        assert!(given, "{name}\n{call}");
    }
}

#[test]
fn a_pointer_that_changes_its_target_can_change_both() {
    let head = "fn f(c: bool) -> u8 { let mut n = 1u8; let mut m = 2u8; let mut p = &mut n; if c { p = &mut m; }";
    for rest in ["other::set(p); n + m }", "*p = 7; n + m }"] {
        let model = open(&format!("{head} {rest}"), "f").unwrap_or_else(|why| panic!("{why}"));
        let sum = model.rfind("(n + m)").expect("the sum");
        for name in ["n", "m"] {
            let asked = model.rfind(&format!("(f_{name} outside' {name})"));
            assert!(asked.is_some_and(|at| at < sum), "{rest}\n{model}");
        }
    }
}

#[test]
fn a_change_through_a_local_reaches_each_value_behind_it() {
    let source = "fn f(p: &mut Vec<u8>, q: &mut Vec<u8>, n: u8) -> usize { let w = if n > 3 { p } else { q }; w.set(1); 1 }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(
        renewed(&model, "p") > 0 || model.contains("  p := v'"),
        "{model}"
    );
    assert!(model.contains("  q := v'"), "{model}");
}

#[test]
fn an_unknown_call_can_depend_on_what_the_calls_before_it_got() {
    let model = open("fn f(n: u8) -> u8 { other::set(n, 3); other::get() }", "f").unwrap();
    for wanted in [
        "outside' := (Lang.afterCall outside' \"other_set\" (n, 3))",
        "outside' := (Lang.afterCall outside' \"other_get\" ())",
        "opaque Lang.afterCall ",
    ] {
        assert!(model.contains(wanted), "{wanted}\n{model}");
    }
    let model = open(
        "fn f(n: u8) { let r: Result<u8, u8> = Ok(n); other::set(r, Ok::<u8, u8>(n)); }",
        "f",
    )
    .unwrap();
    assert!(model.contains(": (Lang.Result Int Int))"), "{model}");
    let source = "static mut P: u8 = 0;\nfn f(n: u8) -> u8 { unsafe { P = n; } unsafe { P } }";
    let model = open(source, "f").unwrap();
    assert!(
        model.contains("(Lang.afterCall outside' \"set_P\" n)"),
        "{model}"
    );
}

#[test]
fn a_name_that_lean_keeps_for_itself_gets_another_spelling() {
    for name in ["ensures", "given", "requires", "throws"] {
        let model = strict(&format!("fn f({name}: u8) -> u8 {{ {name} / 2 }}")).unwrap();
        assert!(model.contains(&format!("let «{name}» : Int")), "{model}");
    }
    for name in ["mk", "rec"] {
        let source = format!("struct S {{ {name}: u8 }}\nfn f(s: S) -> u8 {{ s.{name} / 2 }}");
        let model = strict(&source).unwrap();
        assert!(model.contains(&format!("  {name}' : Int")), "{model}");
        assert!(model.contains(&format!("s.{name}'")), "{model}");
    }
}

#[test]
fn the_sign_of_an_unknown_answer_is_the_other_truth_only_where_the_code_needs_a_truth() {
    for source in [
        "fn f(s: &other::S) -> u8 { if !s.has(3) && s.ok() { 1 } else { 2 } }",
        "fn f(s: &other::S) -> bool { !s.has(3) }",
        "fn f(s: &other::S) -> bool { let r = !s.has(3) && s.ok(); r }",
        "fn f(v: &[other::A]) -> bool { v.iter().any(|a| !a.path().is(\"x\")) }",
        "fn f(c: Option<other::A>) -> bool { c.map_or(false, |a| !a.ok()) }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
        assert!(model.contains("(!v'"), "{source}\n{model}");
    }
    let source = "fn f(b: u8) -> u8 { let r = !other::t(b); r }";
    let model = open(source, "f").unwrap();
    assert!(!model.contains("(!v'"), "{model}");
}

#[test]
fn two_dots_match_what_a_built_in_case_holds() {
    let source = "fn f(n: Option<u8>, r: Result<u8, u8>) -> u8 { match n { Some(..) => 1, None => match r { Ok(..) => 2, Err(..) => 3 } } }";
    let model = strict(source).unwrap();
    assert!(model.contains("(Option.isSome n)"), "{model}");
    assert!(model.contains("(Lang.isGood r)"), "{model}");
}

#[test]
fn a_name_that_a_pattern_makes_mutable_is_a_copy_that_changes() {
    for source in [
        "fn f(c: Option<Vec<u8>>) -> usize { match c { Some(mut s) => { s.push(1); s.len() } None => 0 } }",
        "fn f(c: Option<u8>) -> u8 { match c { Some(mut s) if s < 9 => { s += 1; s } _ => 0 } }",
        "fn f(c: Option<u8>) -> u8 { if let Some(mut s) = c { s /= 2; return s; } 7 }",
        "fn f(c: Option<u8>) -> u8 { let Some(mut s) = c else { return 1; }; s /= 2; s }",
        "enum K { P(u8), R }\nfn f(k: K) -> u8 { match k { K::P(mut a) => { a /= 2; a } K::R => 3 } }",
        "fn f(v: Vec<u8>) -> Vec<u8> { v.into_iter().map(|mut x| { x /= 2; x }).collect() }",
        "fn f(v: Vec<u8>) -> u8 { let mut t = 0; for mut x in v { x /= 2; t |= x; } t }",
    ] {
        strict(source).unwrap_or_else(|why| panic!("{source}\n{why}"));
    }
}

#[test]
fn an_outside_function_that_is_passed_by_its_path_gets_each_value() {
    for source in [
        "fn f(r: Result<u8, u8>) -> Result<u8, other::E> { r.map_err(other::E::from) }",
        "fn f(n: u8) -> Option<other::B> { n.checked_add(1).and_then(other::B::new) }",
        "fn f<T: other::Tr>(v: &[u8]) -> Vec<T> { v.iter().copied().map(T::made).collect() }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
    }
}

#[test]
fn a_pattern_on_a_cow_finds_its_value_and_not_who_owns_it() {
    let source = "use std::borrow::Cow;\nfn f(c: Cow<'static, str>) -> usize { match c { Cow::Owned(mut s) => { s.push('a'); s.len() } Cow::Borrowed(s) => s.len() } }";
    let model = open(source, "f").unwrap();
    assert!(!model.contains("with the code at"), "{model}");
    assert!(model.contains("Cow_Owned_matches"), "{model}");
}

#[test]
fn what_a_parameter_refers_to_keeps_no_reference_to_what_the_function_holds() {
    for source in [
        "fn f(p: &mut other::P, r: &mut dyn other::Sink) -> u8 { let mut k = 3u8; r.report(&mut k); k }",
        "fn f(v: &mut Vec<u8>, r: &mut other::R) -> usize { r.close(v); v.len() }",
        "fn f<R: other::Sink>(v: &mut Vec<u8>, r: &mut R) -> usize { r.close(v); v.len() }",
        "struct S { r: other::R }\nimpl S { fn f(&mut self, v: &mut Vec<u8>) -> usize { self.r.close(v); v.len() } }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(overwrites(&model), "{source}\n{model}");
    }
    let shadowed = "fn f(v: &mut Vec<u8>, r: &mut other::R) -> usize { let mut r = other::make(); r.close(v); r.go(); v.len() }";
    let model = open(shadowed, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(renewed(&model, "v") > 1, "{model}");
    for source in [
        "struct S { r: *mut Vec<u8>, k: other::R }\nfn f(v: &mut Vec<u8>, r: &mut S) -> usize { other::go(r, v); v.len() }",
        "fn f(v: &mut Vec<u8>, r: &mut other::R) -> usize { unsafe { other::t() }; r.close(v); v.len() }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(renewed(&model, "v") > 0, "{source}\n{model}");
    }
}

#[test]
fn a_closure_with_a_name_that_calls_outside_code_runs_where_the_code_calls_it() {
    for source in [
        "fn f(n: u8) -> u8 { let c = |e: u8| -> u8 { let _ = other::close(1); e }; if n > 3 { return c(n); } c(2) }",
        "fn f(v: Option<u8>) -> Option<other::B> { let g = |x: u8| other::go(x); v.map(g) }",
        "fn f(v: Vec<u8>, l: impl Fn(u8) -> other::B) -> Vec<other::B> { let g = |x| l(x); v.into_iter().map(g).collect() }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
    }
    let wide = "fn f(n: u8) -> u64 { let c = |e: u8| -> u64 { other::close(e); 200 }; c(n) * 2 }";
    let model = open(wide, "f").unwrap();
    assert!(model.contains("(u64 (200 * 2))"), "{model}");
}

#[test]
fn a_loop_changes_the_items_that_its_steps_leave() {
    for source in [
        "fn f(v: &mut [u8], s: &[u8]) { for (a, b) in v.iter_mut().zip(s) { *a = *b; } }",
        "fn f(v: Vec<i64>) -> i64 { let mut v = v; for (a, b) in v.iter_mut().zip([1, 2]) { *a = b; } v[0] }",
        "fn f(v: &mut [u8], s: &[u8]) { v.iter_mut().zip(s.iter()).for_each(|(a, b)| *a = *b); }",
        "fn f(v: &mut [u8]) { v.iter_mut().for_each(|a| *a /= 2) }",
        "fn f(v: &mut [u8]) { for a in v.iter_mut().rev() { *a = 1; } }",
        "fn f(v: &mut [u8], n: usize) { for a in v.iter_mut().skip(1).take(n) { *a = 1; } }",
        "fn f(v: &mut [u8]) { for ((i, a), b) in v.iter_mut().enumerate().zip([3u8, 4]) { if i > 0 { *a = b; } } }",
        "fn f(v: &mut [u8]) { for (i, a) in v.iter_mut().enumerate().skip(1) { *a = i as u8; } }",
    ] {
        strict(source).unwrap_or_else(|why| panic!("{source}\n{why}"));
    }
    for source in [
        "fn f(v: &mut [u8]) { for (i, a) in v.iter_mut().rev().enumerate() { *a = i as u8; } }",
        "fn f(v: &mut [u8]) { for (i, a) in v.iter_mut().skip(1).enumerate() { *a = i as u8; } }",
        "fn f(v: &mut [u8]) { for (i, (a, b)) in v.iter_mut().zip([3u8, 4]).enumerate() { *a = b + i as u8; } }",
        "fn f(v: &mut [u8], s: &mut [u8]) { for (a, b) in v.iter_mut().zip(s.iter_mut()) { *a = 1; *b = 2; } }",
        "fn f(v: &mut [u8], mut s: std::slice::Iter<u8>) -> usize { for (a, b) in v.iter_mut().zip(&mut s) { *a = *b; } s.count() }",
    ] {
        assert!(strict(source).is_err(), "{source}");
    }
}

#[test]
fn a_reference_with_a_second_name_never_loses_a_write() {
    let head = "struct P { x: u8 }";
    for body in [
        "let a = &mut p.x; let mut n = a; *n = 1;",
        "let a = &mut p.x; let mut n = a; *n = 1; if *k > 3 { n = k; } *n = 2;",
        "let a = &mut p.x; let mut n = { a }; *n = 1;",
        "let a = &mut p.x; let (mut n, _) = (a, 1); *n = 1;",
        "let a = &mut p.x; let mut n = if *k > 3 { a } else { k }; *n = 1;",
        "let a = &mut p.x; let mut t = (a, 1); *t.0 = 1;",
        "let a = &mut p.x; let mut o = Some(a); if let Some(n) = &mut o { **n = 1; }",
    ] {
        let source = format!("{head} fn f(p: &mut P, k: &mut u8) {{ {body} }}");
        if let Ok(written) = strict(&source) {
            assert!(written.contains("p := { p with x := "), "{body}\n{written}");
        }
    }
}

#[test]
fn a_pattern_that_splits_a_changed_value_changes_each_part() {
    let head = "struct P { x: u8, y: u8 } enum Q { A(u8, u8), B { x: u8 }, C }";
    for source in [
        "fn f(p: &mut Option<i64>) { if let Some(n) = p { *n = 1; } }",
        "fn f(p: &mut Option<i64>) { match p { Some(n) => { *n = 1; } None => {} } }",
        "fn f(v: Vec<(i64, i64)>) -> i64 { let mut v = v; if let Some((a, _)) = v.last_mut() { *a = 1; } v[0].0 }",
        "fn f(p: &mut P) { let P { x, y } = p; *x = 1; *y = 2; *x = 3; }",
        "fn f(v: &mut [(u8, u8)]) { for (a, b) in v.iter_mut() { *a = *b; *b = 2; } }",
        "fn f(v: &mut [P]) { for (i, P { x, .. }) in v.iter_mut().enumerate() { *x = i as u8; } }",
        "fn f(q: &mut Q) { match q { Q::A(a, b) => { *a = *b; *b = 2; } Q::B { x } => *x = 3, Q::C => *q = Q::A(1, 2) } }",
        "fn f(t: &mut (u8, (u8, u8))) { t.0 = 1; t.1.1 += t.0; }",
    ] {
        let source = format!("{head} {source}");
        strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
    }
    let written = strict(&format!(
        "{head} fn f(p: &mut P) {{ let P {{ x, y }} = p; *x = 1; *y = 2; }}"
    ));
    let written = written.unwrap();
    assert!(written.contains(" with y := y }"), "{written}");
}

#[test]
fn a_reference_into_a_value_of_another_crate_is_an_unknown_answer() {
    let head = "use other::{Tok, Slab}; struct S { e: Slab, v: Vec<u8> }";
    for body in [
        "let x = s.e.get_mut(i).unwrap(); x.n = 3; s.v.push(1); 1",
        "if let Some(x) = s.e.get_mut(i) { x.n = 3; return 2; } s.v.push(1); 1",
        "match s.e.get_mut(i) { Some(x) => x.n = 3, None => return 2 } s.v.push(1); 1",
        "let x = s.e.entry(i).or_insert(3); s.v.push(1); 1",
        "s.e.last_mut().unwrap().n = 2; s.v.push(1); 1",
    ] {
        let source = format!("{head} fn f(s: &mut S, i: Tok) -> u8 {{ {body} }}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{body}\n{why}"));
        assert!(!model.contains("with the code at"), "{body}\n{model}");
        assert!(model.contains("s.v ++ [1]"), "{body}\n{model}");
    }
}

#[test]
fn a_number_that_gets_its_value_later_turns_into_a_type_of_another_crate() {
    let source = "use other::W; fn f(c: bool, m: u16) -> W { let n; if c { n = m; } else { n = 2; } n.into() }";
    let model = open(source, "f").unwrap();
    assert!(!model.contains("with the code at"), "{model}");
    let kept = "use other::W; fn f(m: u16) -> W { let mut n = m; n += 1; n.weird() }";
    let model = open(kept, "f").unwrap();
    assert!(!model.contains("with the code at"), "{model}");
    assert!(model.contains("(u16_weird outside' n)"), "{model}");
}

#[test]
fn a_choice_inside_a_pattern_gives_each_name_the_value_of_the_first_match() {
    let head = "#[derive(Clone, Copy)] enum S { A { len: u8 }, B { len: u8 }, C }";
    for source in [
        "fn f(s: S) -> u8 { if let S::A { len } | S::B { len } = s { len } else { 0 } }",
        "fn f(s: Option<S>) -> u8 { match s { Some(S::A { len } | S::B { len }) => len, _ => 0 } }",
        "fn f(s: (u8, u8)) -> u8 { match s { (n, 0) | (0, n) => n, _ => 1 } }",
        "fn f(s: S, c: u8) -> S { match (s, c) { (S::A { len } | S::B { len }, _) if len >= 3 => S::C, (S::A { len } | S::B { len }, b'-') => S::B { len: len + 1 }, _ => s } }",
    ] {
        let source = format!("{head} {source}");
        strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
    }
    let guarded = "fn f(s: (Option<(u8, u8)>, u8)) -> u8 { match s { (Some((n, _) | (_, n)), _) if n > 5 => n, _ => 0 } }";
    let model = strict(guarded).unwrap();
    assert_eq!(model.matches("> 5").count(), 2, "{model}");
}

#[test]
fn the_arguments_of_a_format_are_the_text_that_they_write() {
    let head = "use core::fmt; struct E { m: String }";
    for source in [
        "fn e(m: fmt::Arguments<'_>) -> E { E { m: m.to_string() } } fn f(n: u8) -> E { e(format_args!(\"bad {n}\")) }",
        "fn f(n: u8, w: &mut fmt::Formatter) -> fmt::Result { w.write_fmt(format_args!(\"bad {n}\")) }",
        "fn f(n: u8) -> String { format!(\"{a} {} {n} {a}\", n / 2, a = n / 3) }",
        "fn f(n: u8, b: bool) -> String { format!(\"{n:?} {:?}\", b) }",
        "fn f(n: i64) -> String { format!(\"{m}\", m = n) }",
    ] {
        let source = format!("{head} {source}");
        strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
    }
    let optional = "fn f(n: u8, m: u8) -> bool { let a = format_args!(\"x{}\", n); let b = format_args!(\"y{}\", m); a.as_str() == b.as_str() }";
    let model = open(optional, "f").unwrap();
    assert!(!model.contains("List Char) :="), "{model}");
    assert!(!model.contains("(a == b)"), "{model}");
}

#[test]
fn a_way_to_write_a_value_that_formal_does_not_know_gives_an_unknown_text() {
    for body in [
        "format!(\"{:?} b\", v)",
        "format!(\"{v:#?} b\")",
        "format!(\"{:>8.3} b\", other::float(n))",
    ] {
        let source = format!("fn f(v: Vec<u8>, n: u8) -> String {{ {body} }}");
        assert!(strict(&source).is_err(), "{body}");
        let model = open(&source, "f").unwrap();
        assert!(!model.contains("with the code at"), "{body}\n{model}");
        assert!(model.contains("(\" b\".toList)"), "{body}\n{model}");
        assert!(!model.contains('⟪'), "{body}\n{model}");
    }
    for body in [
        "format!(\"{:1$}\", n, 3)",
        "format!(\"{:.*}\", 3, other::float(n))",
    ] {
        let source = format!("fn f(n: u8) -> String {{ {body} }}");
        assert!(strict(&source).is_err(), "{body}");
    }
}

#[test]
fn a_choice_of_the_build_keeps_the_branch_that_the_build_takes() {
    let body =
        "if #[cfg(windows)] { let k = 1; } else if #[cfg(unix)] { let k = 2; } else { let k = 3; }";
    let own = format!("fn f(n: u8) -> u8 {{ cfg_if::cfg_if! {{ {body} }} k }}");
    let model = strict(&own).unwrap();
    assert!(model.contains("let k : Int := 2"), "{model}");
    let last = "use cfg_if::cfg_if; fn f(n: u8) -> u8 { cfg_if! { if #[cfg(windows)] { 1 } else { n / 2 } } }";
    assert!(strict(last).unwrap().contains("Int.tdiv n 2"));
    let items = "cfg_if::cfg_if! { if #[cfg(windows)] { fn g() -> u8 { 1 } } else { fn g() -> u8 { 7 } } } fn f() -> u8 { g() }";
    assert!(strict(items).unwrap().contains('7'));
    let none = "fn f(n: u8) -> u8 { cfg_if::cfg_if! { if #[cfg(windows)] { return 1; } } n }";
    assert!(!strict(none).unwrap().contains("return 1"));
    for unknown in [
        "fn f(n: u8) -> u8 { cfg_if::cfg_if! { if #[cfg(strange)] { 1 } else { 2 } } }",
        "macro_rules! cfg_if { ($($t:tt)*) => { 5 } } fn f(n: u8) -> u8 { cfg_if! { if #[cfg(unix)] { 1 } else { 2 } } }",
        "use other::cfg_if; fn f(n: u8) -> u8 { cfg_if! { if #[cfg(unix)] { 1 } else { 2 } } }",
    ] {
        let model = strict(unknown).unwrap_or_default();
        assert!(
            !model.contains("return 1") && !model.contains("return 2"),
            "{unknown}\n{model}"
        );
    }
}

#[test]
fn a_macro_in_a_pattern_is_an_unknown_test_of_the_value() {
    let head = "struct E { n: other::Name }";
    let source = format!(
        "{head} fn f(e: &E) -> u8 {{ match e.n {{ local_name!(\"a\") => 1, name!(html \"b\") | name!(html \"c\") => 2, _ => 3 }} }}"
    );
    let model = open(&source, "f").unwrap();
    assert!(!model.contains("with the code at"), "{model}");
    for source in [
        "fn f(e: &E) -> u8 { match e.n { name!(html) => html, _ => 3 } }",
        "fn f(e: &E, html: u8) -> u8 { match e.n { name!(html) => 1, _ => 3 } }",
    ] {
        let source = format!("{head} {source}");
        assert!(
            open(&source, "f").unwrap().contains("with the code at"),
            "{source}"
        );
    }
}

#[test]
fn a_value_that_meets_a_type_of_another_crate_turns_into_it() {
    let head = "use other::*; struct E { n: u8 }";
    for source in [
        "fn g(c: &other::Cmd) -> u8 { c.go(); 1 } fn f(c: &Cmd) -> u8 { g(c) / 2 }",
        "fn g(c: Vec<other::Cmd>) -> usize { c.len() } fn f(c: Vec<Cmd>) -> usize { g(c) / 2 }",
        "fn g(e: E) -> u8 { e.n } fn f(c: &Cmd) -> u8 { g(c.error()) / 2 }",
        "struct S { c: other::Cmd, n: u8 } fn f(c: Cmd) -> u8 { let s = S { c, n: 2 }; s.n / 2 }",
        "fn g(p: impl other::Span, n: u8) -> u8 { n } fn f(n: u8) -> u8 { g(3, n) / 2 }",
        "fn f(c: &Cmd) -> Result<u8, E> { if c.bad() { return Err(c.error()); } Ok(1) }",
    ] {
        let source = format!("{head} {source}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
    }
    for source in [
        "fn g(c: &mut Vec<other::Cmd>) { c.pop(); } fn f(mut c: Vec<Cmd>) -> usize { g(&mut c); c.len() }",
        "fn g(n: &mut u8) { *n = 1; } fn f(c: &Cmd) -> u8 { let mut n = c.number(); g(&mut n); 3 }",
    ] {
        let source = format!("{head} {source}");
        let model = open(&source, "f").unwrap_or_default();
        assert!(
            model.is_empty() || model.contains("with the code at") || model.contains("n := "),
            "{source}\n{model}"
        );
    }
}

#[test]
fn a_name_of_the_standard_library_reached_through_the_crate_keeps_its_meaning() {
    let own = "use crate::alloc::{boxed::Box, vec, vec::Vec};\nfn f(v: Vec<u8>, b: Box<u8>) -> usize { let w = vec![1, 2]; let c = Box::new(1); w.len() + v.len() / 2 + *b as usize }";
    let types = "use crate::alloc::{boxed::Box, vec::Vec};\nfn f(v: Vec<u8>, b: Box<u8>) -> usize { v.len() / 2 + *b as usize }";
    let other = "use crate::lib::{Box, Vec};\nfn f(v: Vec<u8>, b: Box<u8>) -> usize { v.len() / 2 + *b as usize }";
    for (root, own) in [
        ("extern crate alloc;\nmod own;\n", own),
        ("#[macro_use]\npub extern crate alloc;\nmod own;\n", own),
        ("extern crate std as alloc;\nmod own;\n", types),
        (
            "mod own;\nmod alloc { pub use std::{boxed, vec}; }\n",
            types,
        ),
        (
            "mod own;\nmod lib { pub use std::vec::Vec; pub use std::boxed::Box; }\n",
            other,
        ),
    ] {
        let written = in_crate(&[("k::own", own), ("k", root)], "f");
        let written = written.unwrap_or_else(|why| panic!("{root}: {why}"));
        assert!(written.contains("List.length"), "{root}\n{written}");
    }
    for root in [
        "mod own;\nmod alloc { pub mod vec { pub struct Vec<T> { pub t: T } impl<T> Vec<T> { pub fn len(&self) -> usize { 7 } } } pub mod boxed { pub use std::boxed::Box; } }\n",
        "extern crate other as alloc;\nmod own;\n",
        "mod own;\n",
        "mod own;\npub use other::alloc;\n",
    ] {
        for own in [own, types] {
            let written = in_crate(&[("k::own", own), ("k", root)], "f");
            assert!(written.is_err(), "{root}\n{written:?}");
        }
    }
}

#[test]
fn an_import_from_the_standard_library_keeps_each_macro() {
    let body = "fn f() -> usize { let v: Vec<u8> = vec![1, 2]; v.len() }";
    for head in [
        "use std::vec::Vec;",
        "use std::vec;",
        "extern crate alloc; use alloc::{vec, vec::Vec, fmt::Write as _};",
    ] {
        let source = format!("{head} {body}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("List.length"), "{source}\n{model}");
    }
    for head in [
        "use other::vec;",
        "use std::println as vec;",
        "use std::{println as vec, fmt};",
        "macro_rules! vec { ($($t:tt)*) => { Vec::new() } }",
    ] {
        let source = format!("{head} {body}");
        let model = strict(&source).unwrap_or_default();
        assert!(!model.contains("[1, 2]"), "{source}\n{model}");
    }
}

#[test]
fn a_model_with_a_long_definition_gives_lean_more_depth() {
    let source = |count: usize| {
        let steps = "if n > 3 { n = n / 2; } else { n = n / 3; }\n".repeat(count);
        format!("fn f(mut n: u32) -> u32 {{\n{steps}n }}")
    };
    let deep = "\nset_option maxRecDepth ";
    assert!(!strict(&source(2)).expect("a model").contains(deep));
    assert!(strict(&source(150)).expect("a model").contains(deep));
}

#[test]
fn an_answer_of_code_outside_the_file_turns_into_the_type_that_the_code_wants() {
    let head = "use other::X; fn p(x: &X) -> *mut u8 { x.go() }";
    for source in [
        "fn f(x: &X) -> u8 { let v = unsafe { &mut *(p(x)) }; let old = *v; *v = 3; old }",
        "fn f(x: &X) -> u8 { loop { if x.t() { break { let v = unsafe { &mut *(p(x)) }; let old = *v; *v = 3; old }; } break 3; } }",
        "fn f(x: &X) -> u8 { 'a: { if x.t() { break 'a { let v = unsafe { &mut *(p(x)) }; let old = *v; *v = 3; old }; } 3 } }",
    ] {
        let source = format!("{head} {source}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        for gap in ["gap: old", "gap: loop", "gap: {"] {
            assert!(!model.contains(gap), "{source}\n{model}");
        }
    }
}

#[test]
fn a_local_name_of_a_macro_does_not_rename_a_part_of_a_path() {
    let source = "mod a { pub mod kept { pub struct K { pub n: u8 } } } macro_rules! m { ($e:expr) => {{ let kept = $e; let k = crate::a::kept::K { n: kept }; kept::one(k.n) + kept }} } mod kept { pub fn one(n: u8) -> u8 { n / 2 } } fn f(n: u8) -> u8 { m!(n / 3) }";
    let model = in_crate(&[("k", source)], "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("opaque"), "{model}");
}

#[test]
fn a_drop_that_can_change_a_value_of_the_function_never_leaves_it_as_it_was() {
    let types = "pub struct G<'a> { n: u8, v: Option<&'a mut u8> } impl Drop for G<'_> { fn drop(&mut self) { if let Some(v) = &mut self.v { **v = 9; } } } impl<'a> G<'a> { fn put(&mut self, v: &'a mut u8) { self.v = Some(v); } } pub struct P { p: *mut u8 } impl Drop for P { fn drop(&mut self) { unsafe { *self.p = 9; } } } pub struct L { n: u8 } pub struct K<'a> { l: &'a mut L } impl Drop for K<'_> { fn drop(&mut self) { self.l.n = 9; } } impl L { fn lock(&mut self) -> K<'_> { K { l: self } } } fn make<'a>(v: &'a mut u8) -> G<'a> { G { n: 1, v: Some(v) } } fn eat(g: G<'_>) -> u8 { g.n } struct C<X: FnMut()> { c: X } impl<X: FnMut()> Drop for C<X> { fn drop(&mut self) { (self.c)(); } } struct W<'a> { r: &'a mut u8 } fn kill(w: W<'_>) { let g = G { n: 1, v: Some(w.r) }; }";
    for (function, stale) in [
        (
            "fn f(mut x: u8) -> u8 { { let g = G { n: 1, v: Some(&mut x) }; } x }",
            "x",
        ),
        ("fn f(mut x: u8) -> u8 { { let g = make(&mut x); } x }", "x"),
        (
            "fn f(mut x: u8) -> u8 { eat(G { n: 1, v: Some(&mut x) }); x }",
            "x",
        ),
        ("fn f(mut x: u8) -> u8 { kill(W { r: &mut x }); x }", "x"),
        (
            "fn f(mut x: u8) -> u8 { let mut g = G { n: 1, v: None }; g.put(&mut x); drop(g); x }",
            "x",
        ),
        (
            "fn f(mut x: u8) -> u8 { let mut g = G { n: 1, v: None }; g.v = Some(&mut x); drop(g); x }",
            "x",
        ),
        (
            "fn f(x: &mut u8) -> u8 { let mut g = G { n: 1, v: None }; g.put(x); drop(g); *x }",
            "x",
        ),
        ("fn f(x: &mut u8) -> u8 { { let g = make(x); } *x }", "x"),
        (
            "fn f(mut x: u8) -> u8 { { let p = P { p: &mut x as *mut u8 }; } x }",
            "x",
        ),
        (
            "fn f(mut x: u8) -> u8 { { let p = &raw mut x; let q = P { p }; } x }",
            "x",
        ),
        (
            "fn f(mut x: u8) -> u8 { { let c = C { c: || x = 9 }; } x }",
            "x",
        ),
        (
            "fn f(n: u8) -> u8 { let mut l = L { n }; { let g = l.lock(); } l.n }",
            "l",
        ),
        ("fn f(l: &mut L) -> u8 { { let g = l.lock(); } l.n }", "l"),
        (
            "fn f(l: &mut L) -> u8 { match l { L { n } => { let g = make(n); } } l.n }",
            "l",
        ),
    ] {
        let source = format!("{types} {function}");
        let Ok(model) = open(&source, "f") else {
            continue;
        };
        let (_, body) = model.split_once("\ndef f (").expect("a model");
        let (body, _) = body.split_once("\n\n").expect("its end");
        assert!(
            body.contains(&format!("  {stale} := v'")),
            "{function}\n{model}"
        );
    }
}

#[test]
fn a_template_of_code_is_a_call_that_gets_its_text_and_its_values() {
    let head =
        "use quote::{quote, quote_spanned}; use proc_macro2::TokenStream; use syn::parse_quote;";
    for (function, wanted) in [
        (
            "fn f(n: &Ident, v: Vec<Ident>) -> TokenStream { quote! { impl X for #n { #(#v),* } } }",
            "(quote_quote outside' (\" impl X for #n { #(#v),* } \".toList) n v)",
        ),
        (
            "fn f(n: &Ident) -> TokenStream { quote!(#[doc = \"#v\"] \"a\"# #n #n) }",
            "(quote_quote outside' (\"#[doc = \\\"#v\\\"] \\\"a\\\"# #n #n\".toList) n)",
        ),
        (
            "fn f(n: &Ident) -> TokenStream { quote_spanned!(n.span()=> #n) }",
            "(\" #n\".toList) n)",
        ),
        (
            "fn f(n: &Ident) -> Type { parse_quote!(Vec<#n>) }",
            "(syn_parse_quote outside' (\"Vec<#n>\".toList) n)",
        ),
        (
            "fn f(n: &Ident) -> TokenStream { let mut out = TokenStream::new(); if n.is_x() { out.extend(quote::quote!(a #n)); } out }",
            "(\"a #n\".toList) n)",
        ),
    ] {
        let source = format!("{head} {function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(wanted), "{source}\n{model}");
        assert!(!model.contains("with the code at"), "{source}\n{model}");
    }
    for source in [
        "use other::quote; fn f(n: &Ident) -> u8 { quote!(a #n) }",
        "use quote::x; macro_rules! quote { ($($t:tt)*) => { 7 } } fn f(n: u8) -> u8 { quote!(a #n) }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("quote_quote"), "{source}\n{model}");
    }
}

#[test]
fn a_formatter_tells_its_flags_and_keeps_what_a_builder_writes() {
    let head = "use std::fmt; struct S { a: u8, b: Vec<u8> }";
    let flags = "impl fmt::Display for S { fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { let p = f.precision().unwrap_or_else(|| self.b.len() * 2); if f.alternate() && p > 3 { f.write_str(\"0x\")?; } f.write_str(\"a\") } }";
    let model = open(&format!("{head} {flags}"), "S::fmt").unwrap_or_else(|why| panic!("{why}"));
    assert!(
        model.contains("x0 : (List Char)) : (Option Int)"),
        "{model}"
    );
    assert!(model.contains("(\"0x\".toList)"), "{model}");
    assert!(!model.contains("with the code at"), "{model}");
    for body in [
        "f.debug_struct(\"S\").field(\"a\", &self.a).field(\"b\", &self.b).finish()",
        "let mut d = f.debug_struct(\"S\"); if self.a > 3 { d.field(\"a\", &self.a); } d.finish()",
        "write!(f, \"a\")?; f.debug_list().entries(self.b.iter()).finish()",
    ] {
        let source = format!(
            "{head} impl fmt::Debug for S {{ fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {{ {body} }} }}"
        );
        let model = open(&source, "S::fmt").unwrap_or_else(|why| panic!("{why}"));
        assert!(!model.contains("with the code at"), "{model}");
        assert!(model.contains("_finish outside'"), "{model}");
    }
}

#[test]
fn a_text_written_to_a_value_of_another_crate_is_a_call_with_that_text() {
    let head = "use std::{fmt, fs::File, io::{self, Write}}; use other::Term;";
    for (function, wanted) in [
        (
            "fn f(mut t: Term, n: u8) { write!(t, \"a{n}\").unwrap(); }",
            "(other_Term_write_fmt outside' t ((\"a\".toList) ++ (Lang.decimal n)))",
        ),
        (
            "fn f(t: &mut File, n: u8) -> io::Result<()> { writeln!(t, \"a\")?; Ok(()) }",
            "_write_fmt outside' t ((\"a\".toList) ++ (\"\\n\".toList)))",
        ),
        (
            "struct S { t: Term } fn f(s: &mut S, n: u8) -> u8 { let _ = write!(s.t, \"a\"); n }",
            "(other_Term_write_fmt outside' s.t (\"a\".toList))",
        ),
        (
            "fn f(n: u8) -> io::Result<()> { writeln!(io::stdout(), \"a\") }",
            "_write_fmt outside' v'1 ((\"a\".toList) ++ (\"\\n\".toList)))",
        ),
    ] {
        let source = format!("{head} {function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(wanted), "{source}\n{model}");
        assert!(!model.contains("with the code at"), "{source}\n{model}");
    }
}

#[test]
fn an_import_hides_a_macro_only_when_it_brings_its_name() {
    let body = "fn f(n: u8) -> String { let v = vec![n]; format!(\"a{}\", v.len()) }";
    for head in [
        "use other::vec::Item;",
        "use crate::vec::Item; mod vec { pub struct Item; }",
        "use crate::vec; mod vec { pub struct Item; }",
        "use other::{format::A, vec::{self as list, B}};",
        "use crate::m::make as vec; mod m { pub fn make() {} }",
        "use crate::m::make as vec; mod m { pub fn make() {} } use std::fmt::*;",
        "#[macro_use] extern crate std;",
        "#[macro_use(log)] extern crate other;",
        "extern crate other;",
    ] {
        let source = format!("{head} {body}");
        strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
    }
    for head in [
        "use other::vec;",
        "use other::{a, b::vec};",
        "use other::a as vec;",
        "use crate::a as vec; pub use other::a;",
        "use crate::m::vec; mod m { pub use other::*; }",
        "use crate::m::a as vec; mod m { pub use other::*; }",
        "use crate::m::b as vec; mod m { pub use super::a as b; } pub use other::a;",
        "#[macro_use] extern crate other;",
        "#[macro_use(vec)] extern crate other;",
        "use crate::vec; mod m { pub use other::vec; }",
    ] {
        let source = format!("{head} {body}");
        assert!(strict(&source).is_err(), "{source}");
    }
}

#[test]
fn a_macro_that_names_a_type_gives_a_type_that_no_file_holds() {
    let source = "use syn::Token; fn f(s: ParseStream) -> syn::Result<u8> { let mut n = 0u8; while !s.is_empty() { s.parse::<Token![,]>()?; let k: Token![as] = s.parse()?; n = 3; } Ok(n) }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("with the code at"), "{model}");
}

#[test]
fn a_parse_that_code_outside_the_file_does_answers_a_value_or_an_error() {
    for (source, wanted) in [
        (
            "fn f(s: syn::parse::ParseStream) -> syn::Result<u8> { let k = s.parse::<syn::Ident>()?; if k.go() { return Ok(1); } Ok(2) }",
            "Option (Lang.Result syn_Ident syn_Error)",
        ),
        (
            "fn f(s: &str) -> u8 { match s.parse::<std::net::IpAddr>() { Ok(a) => 1, Err(_) => 2 } }",
            "(x0 : (List Char)) : Option (Lang.Result std_net_IpAddr ",
        ),
        (
            "fn f(s: &other::Line) -> u8 { s.parse::<u8>().unwrap() / 2 }",
            "(x0 : other_Line) : Option (Option Int)",
        ),
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
        assert!(model.contains(wanted), "{source}\n{model}");
    }
}

#[test]
fn two_calls_named_after_a_word_of_lean_get_names_that_lean_reads() {
    let source = "fn f(x: &X, y: Y) -> u8 { let a: u8 = from(y); let b: u8 = from(3); let c: u8 = from(x); a / 2 }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("»'"), "{model}");
    assert!(
        model.contains("«from'» outside'") && model.contains("«from''» outside'"),
        "{model}"
    );
}

#[test]
fn unknown_code_that_changes_a_value_answers_its_new_value() {
    let head = "use std::{fs::File, io::{self, Read}}; use other::{go, Term}; struct S { v: Vec<u8>, n: u8, t: Term }";
    for (function, held) in [
        (
            "fn f(n: u8) -> u8 { let mut v = vec![n]; go(&mut v); v[0] }",
            ["(other_go outside' v)", "v := v'1.2"],
        ),
        (
            "fn f(s: &mut S) -> u8 { s.t.fill(&mut s.v); s.n }",
            [
                "(other_Term_fill outside' s.t s.v)",
                "s := { s with v := v'1.2 }",
            ],
        ),
        (
            "fn f(v: &mut Vec<Vec<u8>>) { go(&mut v[other::next() as usize]); }",
            [
                "(other_go outside' v'3)",
                "v := (List.set v (Int.toNat v'2) v'4.2)",
            ],
        ),
        (
            "fn f(t: &mut Term, v: &mut Vec<u8>) -> bool { t.fill(v).is_ok() }",
            ["(other_Term_fill outside' t v)", "v := v'1.2"],
        ),
        (
            "fn f(t: &mut Term, v: &mut Vec<u8>) -> u8 { let n = t.fill(v).unwrap(); if n == 0 { return 3; } v[0] }",
            ["(other_Term_fill outside' t v)", "v := v'1.2"],
        ),
        (
            "fn f(r: &mut File) -> io::Result<usize> { let mut b = [0u8; 9]; let n = r.read(&mut b)?; Ok(b.len() + n) }",
            ["(std_fs_File_read outside' r b)", "b := v'1.2"],
        ),
    ] {
        let source = format!("{head} {function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        for held in held {
            assert!(model.contains(held), "{held}\n{source}\n{model}");
        }
        assert_eq!(
            model.matches("(other_next outside'").count(),
            usize::from(source.contains("next"))
        );
    }
}

#[test]
fn an_answer_that_holds_no_reference_changes_nothing_when_unknown_code_gets_it() {
    let head = "#[derive(Clone, Copy)] struct P { a: u8 } struct L<'a> { a: &'a mut u8 } struct S { p: P, n: u8 } impl P { fn next(self) -> Self { P { a: self.a / 2 } } } impl S { fn p(&self) -> P { self.p } fn o(&self) -> Option<P> { Some(self.p) } fn l(&mut self) -> L<'_> { L { a: &mut self.n } } fn r(&mut self) -> &mut u8 { &mut self.n } }";
    for (function, held) in [
        (
            "fn f(s: &mut S) -> u8 { let p = s.p(); other::go(p); s.n }",
            "(other_go outside' p)",
        ),
        (
            "fn f(s: &mut S) -> u8 { let p = s.p().next(); other::go(p); s.n }",
            "(other_go outside' p)",
        ),
        (
            "fn f(s: &mut S) -> u8 { let p = s.o(); other::go(p); s.n }",
            "(other_go outside' p)",
        ),
    ] {
        let source = format!("{head} {function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
    }
    for function in [
        "fn f(s: &mut S) -> u8 { let p = s.l(); other::go(p); s.n }",
        "fn f(s: &mut S) -> u8 { let p = s.r(); other::go(p); s.n }",
    ] {
        let source = format!("{head} {function}");
        if let Ok(model) = open(&source, "f") {
            assert!(overwrites(&model), "{source}\n{model}");
        }
    }
}

#[test]
fn what_comes_from_a_value_of_another_crate_changes_no_value_of_the_code() {
    let head = "use other::{go, Term}; struct S { n: u8, v: Vec<u8> }";
    for (function, held) in [
        (
            "fn f(t: &mut Term, s: &mut S) -> u8 { let p = t.part(); go(p); s.n }",
            "(other_go outside' p)",
        ),
        (
            "fn f(t: &mut Term, r: &mut dyn R) { if let Some(k) = t.next() { let p = k.part(); r.open(p); } }",
            "(dyn_R_open outside' r p)",
        ),
    ] {
        let source = format!("{head} {function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
    }
    for function in [
        "fn f(t: &mut Term, s: &mut S) -> usize { let p = s.v.iter_mut(); go(p); s.v.len() }",
        "fn f(t: &mut Term, s: &mut S) -> usize { let p = t.part(&mut s.v); go(p); s.v.len() }",
        "fn f(t: &mut Term, s: &mut S) -> usize { let t = &mut s.v; go(t); s.v.len() }",
        "fn f(t: &mut Term, s: &mut S) -> usize { let k = s; let p = &mut k.v; go(p); k.v.len() }",
        "fn f(t: &mut Term, s: &mut S) -> usize { let p = t.part(s); go(p); s.v.len() }",
    ] {
        let source = format!("{head} {function}");
        if let Ok(model) = open(&source, "f") {
            assert!(overwrites(&model), "{source}\n{model}");
        }
    }
}

#[test]
fn a_default_of_an_unknown_type_is_never_taken_for_a_text() {
    let own = "#[derive(Clone, Copy)] struct Span { a: usize, b: usize } struct E { d: other::S, u: Option<Span> } impl E { fn new() -> Self { Self { d: other::x(), u: None } } fn with(mut self, u: Span) -> Self { self.u = Some(u); self } }";
    for (function, held) in [
        (
            "fn f(t: &other::T) -> E { let s = t.prev().find(|t| t.x()).map(|t| t.span()).unwrap_or_default(); E::new().with(s) }",
            "let s : Span := ",
        ),
        (
            "fn f(o: Option<other::T>) -> other::T { o.unwrap_or_default() }",
            "(other_T_or_default outside' o)",
        ),
        (
            "fn f(o: Option<Vec<other::T>>) -> usize { o.unwrap_or_default().len() }",
            "(Lang.orEmpty o)",
        ),
        (
            "fn f(t: &other::T, o: Option<u8>) -> u8 { t.go(); o.unwrap_or_default() }",
            "(Lang.orZero o)",
        ),
    ] {
        let source = format!("{own} {function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
        assert!(model.contains(held), "{source}\n{model}");
    }
}

#[test]
fn a_range_in_a_pattern_gives_its_two_ends() {
    let head = "use std::ops::Range; struct D { r: Range<usize> }";
    for (function, held) in [
        (
            "fn f(d: &D) -> usize { let Range { start, end } = d.r; end - start }",
            "let start : Int := v'1.start",
        ),
        (
            "fn f(r: Range<u8>) -> u8 { match r { Range { start: 3, .. } => 1, Range { start, end } => end / 2 } }",
            "((r.start == 3))",
        ),
    ] {
        let source = format!("{head} {function}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
    }
    let own = "struct Range { start: u8, end: u8 } fn f(r: Range) -> u8 { let Range { start, end } = r; end / 2 }";
    assert!(strict(own).is_ok());
    let other = "struct Range { start: u8, end: u8 } fn f(r: std::ops::Range<u8>) -> u8 { let Range { start, end } = r; end / 2 }";
    assert!(strict(other).is_err());
}

#[test]
fn a_closure_that_owns_its_values_calls_unknown_code_where_it_runs() {
    let head = "use other::{Layer, Route};";
    for (function, held) in [
        (
            "fn f(l: Layer, r: Route) -> Route { let g = move |r: Route| r.layer(l.clone()); g(r) }",
            "← (other_Route_layer outside' r'2 l)",
        ),
        (
            "fn f(mut n: u8, l: Layer) -> u8 { let g = move |k: u8| l.go(k, n); n = 5; let a: u8 = g(1); n }",
            "← (other_Layer_go outside' l k v'1)",
        ),
        (
            "fn f(l: Layer, v: Vec<u8>) -> Vec<u8> { v.into_iter().map(move |r: u8| -> u8 { l.go(r) }).collect() }",
            "    let v'3 ← (other_Layer_go outside' l r)",
        ),
    ] {
        let source = format!("{head} {function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
        assert!(model.contains(held), "{source}\n{model}");
    }
    let source = format!(
        "{head} fn f(mut n: u8, l: Layer) -> u8 {{ let mut g = move |k: u8| {{ n = n / 2; l.go(k, n) }}; let a: u8 = g(1); let b: u8 = g(2); n }}"
    );
    if let Ok(model) = open(&source, "f") {
        assert!(model.contains("with the code at"), "{model}");
    }
}

#[test]
fn a_later_use_of_a_lent_value_shows_that_the_answer_keeps_no_reference() {
    let head = "use other::go; struct S { v: Vec<u8>, n: u8 }";
    for (function, held) in [
        (
            "fn f(v: &mut Vec<u8>) -> usize { let r = go(v); let n = v.len(); r.push(1); n }",
            "v := v'1.2",
        ),
        (
            "fn f(v: &mut Vec<u8>) -> usize { let r = go(v); if v.len() > 2 { return 3; } 4 }",
            "v := v'1.2",
        ),
        (
            "fn f(mut v: Vec<u8>) -> u8 { let r = go(&mut v); let k = v[0]; if r.ok() { k } else { 3 } }",
            "v := v'1.2",
        ),
        (
            "fn f(s: &mut S) -> u8 { let r = go(&mut s.v).unwrap(); let k = s.v[0]; other::end(r); k }",
            "s := { s with v := v'1.2 }",
        ),
        (
            "fn f(t: &other::T, v: &mut Vec<u8>) -> u8 { while let Some(r) = t.next(v) { v.push(2); r.end(); } 1 }",
            "(other_T_next outside' t v)",
        ),
    ] {
        let source = format!("{head} {function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
        assert!(!model.contains("with the code at"), "{source}\n{model}");
        assert!(overwrites(&model), "{source}\n{model}");
    }
    for function in [
        "fn f(v: &mut Vec<u8>) -> usize { let r = go(v); r.push(1); v.len() }",
        "fn f(v: &mut Vec<u8>, b: bool) -> usize { let r = go(v); if b { return v.len(); } r.push(1); 4 }",
        "fn f(v: &mut Vec<u8>, b: bool) -> usize { let r = go(v); if b { v.len(); other::exit(3); } r.push(1); 4 }",
        "fn f(s: &mut S) -> usize { let r = go(&mut s.v); let k = s.n; r.push(1); s.v.len() }",
        "fn f(v: &mut Vec<u8>, w: &mut Vec<u8>) -> usize { let mut r = go(v); r.push(1); v.len(); r = go(w); r.push(2); v.len() }",
        "fn f(v: &mut Vec<u8>) -> usize { let r = go(v); { let v = vec![1u8]; v.len(); } r.push(1); 4 }",
        "fn f(v: &mut Vec<u8>) -> usize { { let r = go(v); r.push(1); } v.len() }",
    ] {
        let source = format!("{head} {function}");
        if let Ok(model) = open(&source, "f") {
            let known = model.contains("(other_go outside' v)")
                || model.contains("(other_go outside' s.v)");
            let place = if source.contains("s.v") { "s" } else { "v" };
            assert!(!known || renewed(&model, place) > 0, "{source}\n{model}");
        }
    }
}

#[test]
fn an_impl_inside_a_function_is_read_like_one_outside() {
    for (source, held) in [
        (
            "fn f(x: u8) -> u8 { struct B { n: u8 } impl B { fn x(&self) -> u8 { self.n / 2 } } let k = B { n: x }; k.x() }",
            "B_x (k)",
        ),
        (
            "fn f(x: u8) -> u8 { trait T { fn t(&self) -> u8; } impl T for u8 { fn t(&self) -> u8 { *self / 3 } } x.t() }",
            "u8_t (x)",
        ),
        (
            "fn f(x: u8) -> bool { struct E { n: u8 } impl PartialEq for E { fn eq(&self, o: &E) -> bool { self.n / 10 == o.n / 10 } } E { n: x } == E { n: 12 } }",
            "E_eq (({ n := x } : E), ({ n := 12 } : E))",
        ),
        (
            "struct O { n: u8 } impl O { fn q(&self) -> u8 { self.n / 2 } } fn f(x: u8) -> u8 { { struct O { n: u8 } impl O { fn q(&self) -> u8 { self.n / 5 } } let o = O { n: x }; if o.q() > 3 { return 7; } } let o = O { n: x }; o.q() }",
            "O_0_85_q",
        ),
    ] {
        let model = strict(source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
    }
    let source = "fn f(x: u8) -> u8 { struct G<'a>(&'a mut u8); impl Drop for G<'_> { fn drop(&mut self) { *self.0 = 3; } } let mut y = x; { let g = G(&mut y); } y }";
    if let Ok(model) = strict(source) {
        panic!("{source}\n{model}");
    }
}

#[test]
fn a_length_in_a_type_hides_no_reference_from_its_drop() {
    let types = "trait B { fn b(&mut self); }\nimpl B for &mut u8 { fn b(&mut self) { **self = 9; } }\nstruct Z<const N: usize>([u8; N]);\nimpl<const N: usize> Drop for Z<N> { fn drop(&mut self) { other::wipe(&mut self.0); } }\nstruct W<const N: usize, T: B>(T);\nimpl<const N: usize, T: B> Drop for W<N, T> { fn drop(&mut self) { self.0.b(); } }\n";
    let source = format!(
        "{types}fn f(z: Z<4>, o: &other::K) -> [u8; 8] {{ let mut k = [0u8; 8]; o.enc(&z.0, &mut k); k }}"
    );
    let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
    assert!(model.contains("← (Z_drop' outside')"), "{model}");
    assert!(overwrites(&model), "{model}");
    assert!(!model.contains("with the code at"), "{model}");
    let source =
        format!("{types}fn f(n: u8) -> u8 {{ let mut k = n; {{ let w = W::<3, _>(&mut k); }} k }}");
    let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
    assert!(model.contains("← (W_drop' outside')"), "{model}");
    assert!(renewed(&model, "k") > 0, "{model}");
}

#[test]
fn a_drop_can_change_each_value_that_the_function_lends() {
    let types = "struct G<'a> { v: &'a mut Vec<u8>, n: u8 }\nimpl<'a> G<'a> { fn new(v: &'a mut Vec<u8>) -> Self { G { v, n: 0 } } }\nimpl Drop for G<'_> { fn drop(&mut self) { if self.n > 3 { panic!(); } self.v.push(9); } }\nstruct A<T> { errors: Option<Vec<T>> }\nimpl<T> Drop for A<T> { fn drop(&mut self) { if self.errors.is_some() { panic!(); } } }\nfn acc<T>() -> A<T> { A { errors: Some(vec![]) } }\n";
    for (function, name, drop) in [
        (
            "fn f(v: &mut Vec<u8>) -> usize { { let g = G { v, n: 0 }; } v.len() }",
            "v",
            "G",
        ),
        (
            "fn f(n: u8) -> usize { let mut v = vec![n]; { let g = G::new(&mut v); } let k = v.len(); v.push(1); k }",
            "v",
            "G",
        ),
        (
            "fn f(n: u8) -> usize { let mut v = vec![n]; for i in 0..n { let g = G::new(&mut v); } v.len() }",
            "v",
            "G",
        ),
        (
            "fn f(v: &mut Vec<u8>, n: u8) -> usize { let g = G::new(v); if n > 3 { return 1; } 2 }",
            "v",
            "G",
        ),
        (
            "fn f(g: G, n: u8) -> u8 { let mut t = n; other::go(&mut t); t }",
            "t",
            "G",
        ),
        (
            "fn f(s: &[u8]) -> u8 { let mut t = 0u8; let a = acc::<u8>(); for k in s { t = *k / 2; other::go(&mut t); } t }",
            "t",
            "A",
        ),
    ] {
        let source = format!("{types}{function}");
        assert!(strict(&source).is_err(), "{source}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(renewed(&model, name) > 0, "{source}\n{model}");
        let step = format!("← ({drop}_drop' outside')");
        assert!(model.contains(&step), "{source}\n{model}");
    }
    for function in [
        "fn f(n: u8) -> usize { let mut v = vec![n]; let g = G::new(&mut v); 3 }",
        "fn f(n: u8) -> usize { let g = other::wrap(G::new(&mut vec![n])); 3 }",
        "fn f(n: u8) -> usize { let a = mine!(acc::<u8>()); 3 }",
    ] {
        let source = format!("{types}{function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("_drop' outside')"), "{source}\n{model}");
    }
}

#[test]
fn a_call_passes_the_counter_when_only_the_called_function_showed_that_it_counts() {
    let source = "fn show<A: Clone>(a: A, k: u8) { let b = a.clone(); other::log(k); }\nfn f(n: u8) -> u8 { other::start(n); let v = None; show(v, 3); let w: Option<u8> = v; n / 2 }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("← show'1 (v, 3, outside')"), "{model}");
}

#[test]
fn a_copy_of_a_closure_is_the_closure_in_code_with_a_clone_of_its_own() {
    let types = "enum End<E> { No, R(E) }\nstruct Q<E>(E);\nimpl<E> Clone for Q<E> { fn clone(&self) -> Self { other::copy(self) } }\nimpl<E> End<E> { fn map<F, N>(self, f: F) -> End<N> where F: FnOnce(E) -> N + Clone { match self { Self::No => End::No, Self::R(r) => End::R(f(r)) } } }\nstruct M { a: End<u8>, b: End<u8>, q: Q<u8> }\n";
    let source = format!(
        "{types}fn f(m: M, k: u8) -> M {{ let g = move |r: u8| r / 2 + k / 2; M {{ a: m.a.map(g.clone()), b: m.b.map(g), q: m.q }} }}"
    );
    let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
    assert!(!model.contains("gap:"), "{model}");
    assert_eq!(model.matches("← End_map").count(), 2, "{model}");
    let source = format!("{types}fn f(m: M) -> u8 {{ let a = m.q.clone(); a.0 }}");
    if let Ok(model) = strict(&source) {
        panic!("{source}\n{model}");
    }
}

#[test]
fn a_closure_that_changes_values_runs_each_time_that_unknown_code_calls_it() {
    let head = "use other::Attr;\nstruct S { v: Vec<u8>, n: u8 }\n";
    for (function, held) in [
        (
            "fn f(t: &Attr) -> u8 { let mut n = 0u8; t.nested(|m| { n += 1; }); n }",
            &[
                "let v'4 ← (u8 (n + 1))",
                "outside' := (Lang.afterCall v'8.2 \"other_Attr_nested_calls_back gets\" ())",
            ][..],
        ),
        (
            "fn f(t: &Attr) -> Result<u8, other::E> { let mut n = 0u8; t.nested(|m| { if m.path() != 3 { return Err(m.error(\"x\")); } n = 2; Ok(()) })?; Ok(n) }",
            &[
                "return ((Lang.Result.error v'6), n, outside')",
                "return ((Lang.Result.ok ()), n, outside')",
            ],
        ),
        (
            "fn f(t: &Attr) -> Vec<u8> { let mut v = Vec::new(); t.each(|k: u8| { if k > 3 { v.push(k); } }); v }",
            &["v := (v ++ [v'1])"],
        ),
        (
            "fn f(t: &Attr, s: &mut S) { t.each(|k: u8| { s.v.push(k); s.n = k; }); }",
            &["s := { s with n := v'1 }", "return (s, outside')"],
        ),
        (
            "fn f(t: &Attr) -> usize { let mut v = vec![1u8]; t.each(|k: u8| { v.push(k); let mut v = vec![k]; v.push(2); }); v.len() }",
            &["return (v, outside')"],
        ),
        (
            "fn f(t: &Attr) -> u8 { let mut n = 0u8; let mut o = 0u8; t.each(|k: u8| { t.each(|j: u8| { n += j; }); o = n / 2; }); o }",
            &["return (n, o, outside')"],
        ),
    ] {
        let source = format!("{head}{function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        for line in held
            .iter()
            .chain(&["for _ in Lang.Forever.forever do", "break"])
        {
            assert!(model.contains(line), "{line}\n{source}\n{model}");
        }
    }
    for function in [
        "fn f(t: &Attr) -> u8 { let mut n = 0u8; let r = std::panic::catch_unwind(|| { n += 1; other::go(); }); n }",
        "fn f(t: &Attr) -> u8 { let mut n = 0u8; std::thread::scope(|s| { s.spawn(|| { n += 1; other::go(); }).join().is_err(); }); n }",
        "fn f(t: &Attr) -> u8 { let mut n = 0u8; t.each(move |k: u8| { n += k; }); n }",
        "fn f(t: &Attr) -> u8 { let mut n = 0u8; t.each(&mut n, || { n += 1; }); n }",
    ] {
        let source = format!("{head}{function}");
        if let Ok(model) = open(&source, "f") {
            let loops = ["catch_unwind", "spawn", "each"].map(|name| format!("{name}_calls_back"));
            assert!(
                loops.iter().all(|name| !model.contains(name)),
                "{source}\n{model}"
            );
            assert!(overwrites(&model), "{source}\n{model}");
        }
    }
}

#[test]
fn a_crate_with_macros_of_its_own_names_hides_no_macro_of_the_library() {
    let source = "fn f(n: u8) -> Vec<u8> { if matches!(n, 1 | 2) { vec![n; 2] } else { vec![] } }";
    for name in ["log", "lazy_static", "bitflags"] {
        let source = format!("#[macro_use]\nextern crate {name};\n{source}");
        strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
    }
    for name in ["other", "serde_json"] {
        let source = format!("#[macro_use]\nextern crate {name};\n{source}");
        if let Ok(model) = strict(&source) {
            panic!("{source}\n{model}");
        }
    }
}

#[test]
fn an_answer_that_the_function_only_hands_out_keeps_the_value_that_it_changed() {
    let head = "struct X { r: Result<other::X, u8> }\n";
    for function in [
        "fn f(v: &mut Vec<u8>, b: &[u8]) -> std::io::Result<usize> { let w = other::write(v, b)?; Ok(w) }",
        "fn f(x: X, v: &mut Vec<u8>) -> Result<(), std::fmt::Error> { match x.r { Err(_) => { v.push(1); Ok(()) } Ok(ref e) => { e.fmt(v) } } }",
    ] {
        let source = format!("{head}{function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(overwrites(&model), "{source}\n{model}");
        assert!(!model.contains("with the code at"), "{source}\n{model}");
    }
}

#[test]
fn an_unknown_part_of_a_loop_can_end_it_or_go_to_its_next_round() {
    for (function, gap) in [
        (
            "fn f(v: &[u8]) -> u8 { let mut n = 0u8; for x in v { let k: u8 = other::pick!(x); n = k; } n }",
            "gap: other::pick!(x) -/",
        ),
        (
            "fn f(v: &[u8]) -> u8 { let mut n = 0u8; for x in v { if *x > 3 { let w = other::weird!(x); n = 2; } n /= 2; } n }",
            "gap: other::weird!(x) -/",
        ),
        (
            "fn f(v: &[u8]) -> u8 { let mut n = 0u8; loop { if n > 3 { return 1; } n += 1; if n == other::pick!(v) { return 2; } } }",
            "gap: n == other::pick!(v) -/",
        ),
    ] {
        let model = open(function, "f").unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains(gap), "{function}\n{model}");
        let (_, body) = model.split_once("\ndef f (").expect("a model");
        let lines: Vec<&str> = body.lines().map(str::trim).collect();
        for (test, step) in [
            ("== some true then", "break"),
            ("== some false then", "continue"),
        ] {
            let mut pairs = lines.windows(2);
            assert!(
                pairs.any(|pair| pair[0].ends_with(test) && pair[1] == step),
                "{model}"
            );
        }
        assert!(body.contains("if let some "), "{model}");
    }
    for function in [
        "fn f(v: &[u8]) -> u8 { let mut n = 0u8; 'a: for x in v { for y in v { let k: u8 = other::pick!('a, x); n = k; } } n }",
        "fn f(v: &[u8]) -> u8 { let mut n = 0u8; let r = loop { let k: u8 = other::pick!(v); if k > 3 { break 5u8; } n = k; }; r }",
        "fn f(v: &[u8]) -> u8 { let mut n = 0u8; for x in v { 'b: { let k: u8 = other::pick!(x); if k > 2 { break 'b; } n = k; } n /= 2; } n }",
    ] {
        if let Ok(model) = open(function, "f") {
            assert!(!model.contains("gap: other::pick!"), "{function}\n{model}");
        }
    }
    for (function, last) in [
        (
            "fn f(n: u8) -> u8 { let mut k = n; loop { other::go!(k); k += 1; } k / 2 }",
            "return ((Int.tdiv k 2), outside')",
        ),
        (
            "fn f(n: &mut u8) { loop { other::go!(n); *n += 1; } }",
            "return (n, outside')",
        ),
        (
            "fn f(n: u8) -> u8 { let mut k = n; loop { if k > 9 { return 1; } other::go!(k); k += 1; } }",
            "none",
        ),
    ] {
        let model = open(function, "f").unwrap_or_else(|why| panic!("{function}\n{why}"));
        let (_, body) = model.split_once("\ndef f (").expect("a model");
        let (body, _) = body.split_once("\n\n").unwrap_or((body, ""));
        assert_eq!(body.lines().last().map(str::trim), Some(last), "{model}");
    }
}

#[test]
fn a_value_that_unknown_code_can_still_hold_changes_before_each_use() {
    let head = "use other::go;\nstruct S { n: u8 }\nstruct H<'a> { v: &'a mut Vec<u8>, n: u8 }\nfn g(s: &mut S) -> other::Guard { hidden(s) }\n";
    for (function, held, times) in [
        (
            "fn f<'a>(w: &mut other::Scope<'a>, k: &'a mut u8) { w.add(k); w.run(); }",
            "k",
            1,
        ),
        (
            "fn f(s: &mut S) -> u8 { let x: other::Guard = g(s); x.set(3); s.n }",
            "s",
            2,
        ),
        (
            "fn f<'a>(p: &mut H<'a>, q: &'a mut S) -> u8 { hidden(p, q); p.n }",
            "p",
            2,
        ),
        (
            "fn f(v: &mut Vec<u8>, n: u8) -> &mut u8 { if n > 3 { return &mut v[0]; } let k = f(v, 2); *k = 1; &mut v[0] }",
            "v",
            2,
        ),
        (
            "fn f(n: u8, v: &mut Vec<u8>) -> &mut u8 { let m = n / 2; mine!(v); &mut v[m] }",
            "v",
            2,
        ),
        (
            "fn f(n: u8) -> u8 { let mut r = other::open(n); let mut b = vec![0u8; 3]; while n > 3 { other::go!(r, b); } r.put(1); b[0] }",
            "b",
            2,
        ),
        (
            "fn f<'a>(v: &'a mut Vec<u8>, r: &mut other::R<'a>) -> usize { r.close(v); v.len() }",
            "v",
            2,
        ),
        (
            "fn f(v: &mut Vec<u8>) -> usize { let mut r = other::make(); r.close(v); r.go(); v.len() }",
            "v",
            2,
        ),
        (
            "fn f(v: &mut Vec<u8>, mut r: other::R) -> usize { let mut q = r; q.close(v); q.go(); v.len() }",
            "v",
            2,
        ),
        (
            "fn f(v: &mut Vec<u8>, r: &mut other::R) -> usize { let k = r.close(v); k.go(); v.len() }",
            "v",
            2,
        ),
        (
            "fn f(v: &mut Vec<u8>) -> u8 { let k = go(v); k.push(3); v[0] }",
            "v",
            2,
        ),
        (
            "fn f(v: &mut Vec<u8>) -> u8 { let k = go(v); if k == 0 { k.push(3); } v[0] }",
            "v",
            2,
        ),
        (
            "fn f(v: &mut Vec<u8>) -> u8 { { let k = go(v); if k == other::last() { return 1; } } v[0] }",
            "v",
            3,
        ),
        (
            "fn f(v: &mut Vec<u8>) -> usize { let w = other::first(v); let x = Some(w); *x.unwrap() = 3u8; v.len() }",
            "v",
            2,
        ),
        (
            "fn f(v: &mut Vec<u8>, n: u8) -> usize { let w: &mut u8 = match n { 0 => other::first(v), _ => other::second(v) }; *w = 3; v.len() }",
            "v",
            2,
        ),
        (
            "fn f(v: &mut Vec<u8>, n: u8) -> u8 { let k = go(v); while v.len() < 9 { k.push(n); } n / 2 }",
            "v",
            2,
        ),
    ] {
        let source = format!("{head}{function}");
        assert!(strict(&source).is_err(), "{source}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(renewed(&model, held) >= times, "{source}\n{model}");
    }
    let raw = "struct T { r: *mut Vec<u8>, k: other::R }\nfn f(v: &mut Vec<u8>, r: &mut T) -> usize { go(r, v); v.len() }";
    let model = open(&format!("{head}{raw}"), "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(renewed(&model, "v") > 0, "{model}");
}

#[test]
fn a_write_through_a_reference_that_unknown_code_gives_is_never_lost() {
    for body in [
        "let w = o.get(); let a: u8 = *w; *w = 3; a == *w",
        "let w = o.get(); let a: u8 = *w; *w += 1; a == *w",
        "let w = o.get(); let a: u8 = *w; let y = &mut *w; *y = 3; a == *w",
        "let w = o.get(); let a: u8 = *w; let f = |n: u8| { *w = n; }; f(3); a == *w",
        "let w = o.get(); let a: u8 = w.at; w.at = 3; a == w.at",
        "if let Some(w) = o.get() { let a: u8 = *w; *w = 3; return a == *w; } false",
        "for w in o.all() { let a: u8 = *w; *w = 3; if a == *w { return true; } } false",
        "let w = o.list(); let k: u8 = w[0]; w[0] = 9; w[0] == k",
        "let w = o.list(); let k: u8 = w[0]; for x in w.iter_mut() { *x = 1; } w[0] == k",
        "let w = o.get(); let a: u8 = *w; other::go(w); a == *w",
        "let w = o.get(); let a: u8 = *w; other::mac!(w); a == *w",
    ] {
        let source = format!("fn f(o: &other::O) -> bool {{ {body} }}");
        if let Ok(model) = open(&source, "f") {
            let changed = model.lines().any(|line| {
                let set = line.trim().split_once(" := ");
                set.is_some_and(|(name, _)| ["w", "x"].contains(&name))
            });
            let unknown = model.contains("with the code at") && !model.contains("let w ");
            let asked = model.matches("_at outside'").count() > 1
                || model.matches("_index outside'").count() > 1;
            assert!(changed || unknown || asked, "{source}\n{model}");
        }
    }
}

#[test]
fn a_change_through_a_second_name_is_never_lost() {
    for function in [
        "fn f(p: &mut Vec<u8>, q: &mut Vec<u8>, n: u8) -> usize { let w = if n > 3 { p } else { q }; w.set(1); 1 }",
        "fn f(q: &mut Vec<u8>) -> usize { let w = q; w.set(1); 1 }",
        "fn f(q: &mut Vec<u8>, o: &other::O, n: u8) -> usize { let w = if n > 3 { o.list() } else { q }; w.set(1); 1 }",
        "fn f(q: &mut Vec<u8>, o: &other::O, n: u8) -> usize { let mut w = o.list(); w.push(1u8); if n > 3 { w = q; } w.push(2); 1 }",
        "fn f(q: &mut Vec<u8>, o: &other::O, n: u8) -> usize { let mut w = o.list(); if n > 3 { w = q; } go(w); 1 }",
    ] {
        if let Ok(model) = open(function, "f") {
            let end = model.lines().rfind(|line| line.contains("return ("));
            let answers = end.is_some_and(|end| end.contains(".2") || end.contains(" q, "));
            let fresh = overwrites(&model) || end.is_some_and(|end| end.contains(".2"));
            assert!(
                answers && (fresh || renewed(&model, "q") > 0),
                "{function}\n{model}"
            );
        }
    }
}

#[test]
fn a_write_into_an_outside_value_counts_for_each_later_answer() {
    for (body, told) in [
        ("let w = o.get(); *w = n; o.sum()", "\"w changes\" w"),
        (
            "for i in o.iter_mut() { *i = n; } o.sum()",
            "\"i changes\" i",
        ),
        (
            "let w: Vec<u8> = o.list(); w.push(n); w[0]",
            "\"w changes\" w",
        ),
        (
            "let w = o.list(); w.push(n); w[0]",
            "(other_O_list_answer_push outside' w n)",
        ),
        ("o.n = n; o.sum()", "\"n changes\" (o, "),
        ("*o.at() = n; o.sum()", "\"value changes\" ("),
        (
            "if let Some(w) = o.at() { w.k = n; } o.sum()",
            "\"k changes\" (w, ",
        ),
        (
            "let w = o.get(); let a = other::num(); if n > 3 { *w = a; } o.sum()",
            "\"w changes\" w",
        ),
        ("o[3] = n; o.sum()", "(other_O_index_mut outside' o 3)"),
        ("o.n += n; o.sum()", "\"n changes\" (o, (v'3 "),
    ] {
        let source = format!("fn f(o: &mut other::O, n: u8) -> u8 {{ {body} }}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(told), "{source}\n{model}");
    }
    let own = "fn f(o: &mut other::O, n: usize) -> usize { let mut t: usize = o.num(); t += n; o.sum(); t }";
    let model = open(own, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("changes\""), "{model}");
}

#[test]
fn a_label_inside_a_text_changes_no_variable() {
    let source = "fn f(o: &other::O, n: u8) -> String { let name = o.name(); let help = n.to_string(); let mut v = vec![]; for k in o.all() { let s = format!(\"{name}{help}{k}\", name = name, help = help, k = k); v.push(s); } v.join(\"\") }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("with the code at"), "{model}");
    assert!(!model.contains("let mut help"), "{model}");
    assert_eq!(renewed(&model, "help"), 0, "{model}");
}

#[test]
fn a_text_can_go_to_a_reference_written_in_the_call() {
    for (source, held) in [
        (
            "fn f(v: &[String]) -> String { let mut o = String::new(); for x in v { write!(&mut o, \"-{} \", x).unwrap(); } o }",
            "o := (o ++ ",
        ),
        (
            "fn f(w: &mut String, n: u8) -> std::fmt::Result { writeln!(&mut *w, \"a{n}\") }",
            "w := (w ++ ",
        ),
    ] {
        let model = strict(source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
    }
}

#[test]
fn a_cow_can_be_split_without_a_name_for_its_value() {
    for source in [
        "use std::borrow::Cow;\nfn f(s: &Cow<'_, str>) -> Option<usize> { match *s { Cow::Borrowed(s) => Some(s.len()), Cow::Owned(_) => None } }",
        "use alloc::borrow::Cow;\nfn f(i: Cow<'_, [u8]>) -> usize { match i { Cow::Borrowed(b) => b.len(), Cow::Owned(b) => b.len() + 1 } }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
        assert!(
            model.contains("std_borrow_Cow_Owned_matches outside'"),
            "{model}"
        );
    }
}

#[test]
fn a_value_of_an_unknown_type_is_made_from_what_calls_answer() {
    let source = "fn f<F: other::Fold>(f: &mut F, n: Item) -> Item { Item { /* a */ attrs: f.go(n.attrs), // b\n n: f.no(n.n) } }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("with the code at"), "{model}");
    assert!(model.contains("← (other_Fold_go outside' f "), "{model}");
    let kept =
        "fn f(n: u8) -> u8 { let mut k = n; { let h = other::Hold { at: &mut k }; h.go(); } k }";
    let model = open(kept, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(
        renewed(&model, "k") > 0 || overwrites(&model),
        "{kept}\n{model}"
    );
}

#[test]
fn a_loop_can_change_an_outside_value_through_its_items() {
    let types = "struct X { idx: other::Idx, n: u8 }\n";
    for function in [
        "fn f(x: &mut X, s: usize) -> bool { for i in &mut x.idx { if s <= *i { *i -= 1; } } x.idx.good() }",
        "fn f(x: &mut X, s: usize) -> bool { for i in x.idx.iter_mut() { if s <= *i { *i -= 1; } } x.idx.good() }",
    ] {
        let source = format!("{types}{function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
        assert!(model.contains("\"i changes\" i"), "{source}\n{model}");
    }
}

#[test]
fn a_constant_of_a_type_parameter_is_the_one_of_its_type() {
    let own = "trait Sz { const N: usize; const W: usize = 4; fn all() -> usize { Self::N * Self::W } }\nstruct A; struct B;\nimpl Sz for A { const N: usize = 3; }\nimpl Sz for B { const N: usize = 5; const W: usize = 2; }\nfn t<S: Sz>(k: usize) -> usize { k + S::N * S::W }\n";
    for (body, held) in [
        ("t::<A>(1)", ["(3 * 4)"].as_slice()),
        ("t::<B>(1)", &["(5 * 2)"]),
        ("A::all() + B::all()", &["(3 * 4)", "(5 * 2)"]),
    ] {
        let source = format!("{own}fn f() -> usize {{ {body} }}");
        let model = strict_of(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        for part in held {
            assert!(model.contains(part), "{source}\n{model}");
        }
    }
    let outside = "fn f<F: other::Fl>(k: u64) -> bool { F::go(k) == F::LOW }";
    let model = open(outside, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("(other_Fl_LOW outside')"), "{model}");
    assert!(!model.contains("with the code at"), "{model}");
}

#[test]
fn a_range_can_hold_its_end() {
    for (source, held) in [
        (
            "fn f(s: &str) -> &str { &s[1..=2] }",
            "(Lang.cutText s 1 (2 + 1))",
        ),
        (
            "fn f(v: &[u8], i: usize) -> &[u8] { &v[..=i] }",
            "(Lang.cut v 0 (i + 1))",
        ),
        (
            "fn f(n: u32) -> u32 { let mut t = 0; for i in 1..=n { t += i; } t }",
            "in (Lang.range 1 (n + 1)) do",
        ),
        (
            "fn f(n: u8) -> Vec<u8> { (0..=n).rev().collect() }",
            "(Lang.range 0 (n + 1))",
        ),
        (
            "fn f(v: &mut [u8], i: usize) { v[..=i].reverse(); }",
            "(Lang.putBack v 0 ",
        ),
    ] {
        let model = strict(source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
    }
    let kept = "fn f(n: u8) -> bool { let r = 1..=n; other::go(r.clone()); r.contains(&3) }";
    let model = open(kept, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("with the code at"), "{model}");
    assert!(model.contains("(a_range outside' 1 n)"), "{model}");
}

#[test]
fn an_index_has_the_width_of_an_index() {
    for source in [
        "fn f(v: &[u8]) -> u8 { let mut t = 0; for i in 0..3 { t ^= v[i * 2]; } t }",
        "fn f(v: &[u8]) -> Vec<u8> { (0..3).map(|i| v[i * 2]).collect() }",
        "fn f(v: &mut [u8]) { let mut i = 0; while i < 3 { v[i] = 1; i += 1; } }",
        "fn f(v: &[u8]) -> usize { let i = 1; v[i + 1..].len() }",
    ] {
        let model = strict(source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("(i32 "), "{source}\n{model}");
        assert!(model.contains("(usize ("), "{source}\n{model}");
    }
}

#[test]
fn an_unknown_index_that_can_be_a_range_gives_no_item() {
    for body in ["v[r].len()", "(&v[r]).len()", "{ let s = &v[r]; s.len() }"] {
        let source = format!("fn f(v: &[u8]) -> usize {{ let r = other::r(); {body} }}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("Lang.item"), "{source}\n{model}");
    }
    let item = "fn f(v: &[u8]) -> u8 { let r = other::r(); let k = v[r]; k + 1 }";
    let model = open(item, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("(Lang.item v r)"), "{model}");
}

#[test]
fn a_raw_borrow_can_change_its_value() {
    for body in [
        "other::go(&raw mut v); v",
        "unsafe { std::ptr::write(&raw mut v, 9); } v",
        "other::mac!(&raw mut v); v",
    ] {
        let source = format!("fn f(n: u8) -> u8 {{ let mut v = n; {body} }}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("  v := v'"), "{source}\n{model}");
        assert!(renewed(&model, "v") > 0, "{source}\n{model}");
    }
}

#[test]
fn a_drop_through_a_pointer_changes_what_the_function_lends() {
    let types = "pub struct P { p: *mut u8, n: u8 }\nimpl Drop for P { fn drop(&mut self) { unsafe { *self.p = 9; } } }\nimpl P { fn new(p: &mut u8) -> P { P { p, n: 1 } } fn n(&self) -> u8 { self.n } }\n";
    for (function, name) in [
        (
            "fn f(mut x: u8) -> u8 { let g = P::new(&mut x); drop(g); x }",
            "x",
        ),
        ("fn f(x: &mut u8) -> u8 { let g = P::new(x); g.n() }", "x"),
        (
            "fn f(n: u8) -> u8 { let mut v = n; let g = P { p: &raw mut v, n }; drop(g); v }",
            "v",
        ),
        (
            "fn f(n: u8) -> u8 { let mut v = n; let g = P { p: std::ptr::addr_of_mut!(v), n }; drop(g); v }",
            "v",
        ),
    ] {
        let source = format!("{types}{function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(renewed(&model, name) > 0, "{source}\n{model}");
        assert!(model.contains("(P_drop' outside')"), "{source}\n{model}");
    }
}

#[test]
fn a_callback_can_give_its_own_variable_a_new_value() {
    let start = "use std::collections::HashSet;\nconst A: &str = \"x\";\nfn f(d: other::K, n: u8) -> Result<(), other::E> { let mut s: HashSet<&'static str> = HashSet::new(); d.each(|m| { let key = if m.n() > n { A } else { ";
    let end = " }; if !s.insert(key) { return Err(m.error(format_args!(\"bad `{}`\", key))); } Ok(()) })?; Ok(()) }";
    let source = format!("{start}m.name(){end}");
    let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
    assert!(model.contains("let mut key : "), "{model}");
    assert!(model.contains("      key := v'"), "{model}");
    let source = format!("{start}\"y\"{end}");
    let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
    assert!(model.contains("let key : "), "{model}");
    assert!(!model.contains("key := v'1"), "{model}");
}

#[test]
fn a_part_of_an_outside_value_can_be_lent() {
    let own = "fn own(v: &mut u8) { *v = 9; }\nfn owns(v: &mut Vec<u8>) { v.push(9); }\n";
    for (body, told) in [
        ("own(&mut x.n); x.sum()", "\"n changes\" (x, (v'2 : Int))"),
        (
            "owns(&mut x.l); x.sum()",
            "\"l changes\" (x, (v'2 : (List Int)))",
        ),
        (
            "other::go(&mut x.n); x.sum()",
            "\"n changes\" (x, (v'2.2 : ",
        ),
        (
            "let y: &mut u8 = &mut x.n; *y = k; x.sum()",
            "\"y changes\" y",
        ),
        (
            "let (a, b) = (&mut x.n, &mut x.m); *a = k; *b = 3; x.sum()",
            "\"a changes\" a",
        ),
        ("for i in &mut x.l { *i = k; } x.sum()", "\"i changes\" i"),
        (
            "other::go(&mut x.l[2]); x.sum()",
            "\"index changes\" ((v'1, 2), ",
        ),
    ] {
        let source = format!("{own}fn f(x: &mut other::X, k: u8) -> u8 {{ {body} }}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
        assert!(model.contains(told), "{source}\n{model}");
    }
}

#[test]
fn a_moved_mutable_reference_still_changes_what_the_caller_holds() {
    for (source, back) in [
        (
            "fn f(n: &mut i64) -> i64 { let m = n; *m = 1; 2 }",
            "  n := m",
        ),
        (
            "fn f(n: &mut u8, k: u8) -> u8 { let m: &mut u8 = n; *m = k; *m }",
            "  n := m",
        ),
        (
            "struct P { x: i64 }\nfn f(p: &mut P) -> i64 { let q = p; q.x = 1; q.x }",
            "  p := q",
        ),
        (
            "fn f(k: u8) -> u8 { let mut v = k; let y: &mut u8 = &mut v; *y = 3; v }",
            "  v := y",
        ),
    ] {
        let model = strict(source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(back), "{source}\n{model}");
    }
}

#[test]
fn an_operator_of_an_unknown_type_is_a_question() {
    for (body, asked) in [
        (
            "o.n += k; o.sum()",
            "(other_O_n_answer_add_assign outside' v'1 v'2)",
        ),
        (
            "let w = o.list(); w[0]",
            "(other_O_list_answer_index outside' w 0)",
        ),
        (
            "let mut t = 0u8; for i in 0..o.len() { t += o.at(i); } t",
            "(other_O_at outside' o i)",
        ),
    ] {
        let source = format!("fn f(o: &mut other::O, k: u8) -> u8 {{ {body} }}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
        assert!(model.contains(asked), "{source}\n{model}");
    }
}

#[test]
fn a_call_a_slice_and_a_pattern_of_an_unknown_value_are_questions() {
    for (body, asked) in [
        (
            "let g = o.table; g(k, 2)",
            "(other_O_table_answer_call outside' g k 2)",
        ),
        ("(o.f)(k)", "_answer_call outside' "),
        ("let s = &o[1..]; s.go(k)", "(other_O_index outside' v'1 1)"),
        ("let s = &o.v[..=2]; s.go(k)", "_index outside' v'1 2)"),
        (
            "other::go(&mut o[1..]); o.sum()",
            "\"index changes\" ((o, 1), ",
        ),
        (
            "let mut v = vec![k]; let g = o.f; g(&mut v); v[0]",
            "  v := v'",
        ),
        (
            "let other::Item(p, q) = o.item(); let r: u8 = p; r",
            "(other_Item_holds_p outside' ",
        ),
        (
            "let other::Item { p, .. } = o.item(); let r: u8 = p; r",
            "(other_Item_holds_p outside' ",
        ),
        (
            "match o.item() { other::E::B { n, .. } => n, _ => 0 }",
            "(other_E_B_holds_n' outside' ",
        ),
        (
            "match o.item() { other::E::A(K) => K, _ => 0 }",
            "    pure 7",
        ),
    ] {
        let source = format!("const K: u8 = 7;\nfn f(o: &mut other::O, k: u8) -> u8 {{ {body} }}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
        assert!(model.contains(asked), "{source}\n{model}");
    }
}

#[test]
fn a_loop_over_a_type_with_its_own_next_calls_it_until_it_answers_nothing() {
    let head = "struct P { n: u8 }\nimpl Iterator for P { type Item = u8; fn next(&mut self) -> Option<u8> { if self.n == 0 { return None; } self.n -= 1; Some(self.n) } }\nstruct H { p: P, t: u8 }\n";
    for (source, rest) in [
        (
            "fn f(p: P) -> u8 { let mut t = 0; for k in p { t = k; } t }",
            "    v'1 := v'",
        ),
        (
            "fn f(n: u8) -> u8 { let mut t = 0; for k in (P { n }) { t = k; } t }",
            "    v'1 := v'",
        ),
        (
            "fn f(p: &mut P) -> u8 { let mut t = 0; for k in p { t = k; } t }",
            "    p := v'",
        ),
        (
            "fn f(p: &mut P) -> u8 { let mut t = 0; for k in p.by_ref() { t = k; } t }",
            "    p := v'",
        ),
        (
            "fn f(p: &mut P) -> u8 { let mut t = 0; for k in &mut *p { t = k; } t }",
            "    p := v'",
        ),
        (
            "fn f(h: &mut H) { for k in &mut h.p { h.t = k; } }",
            "    h := { h with p := v'",
        ),
    ] {
        let model = strict(&format!("{head}{source}"));
        let model = model.unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("← P_next ("), "{source}\n{model}");
        assert!(model.contains(") then\n      break"), "{source}\n{model}");
        assert!(model.contains(rest), "{source}\n{model}");
    }
}

#[test]
fn a_type_that_no_line_tells_makes_a_question_of_the_call() {
    for (source, asked) in [
        (
            "fn f(p: &str) -> other::Date { let d = p.parse().unwrap(); other::keep(3); let e: other::Date = d; e }",
            "(text_parse outside' p)",
        ),
        (
            "fn f(k: u64) -> other::Small { let d = k.try_into().unwrap(); let e: other::Small = d; e }",
            "(u64_try_into outside' k)",
        ),
        (
            "fn f(p: &str) -> usize { let v: Vec<_> = p.split(',').map(|k| k.parse().unwrap()).collect(); other::all(v) }",
            "(text_parse outside' k)",
        ),
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
        assert!(model.contains(asked), "{source}\n{model}");
    }
    let taken = "fn f(x: &mut other::X, k: u8) -> u8 { let z = std::mem::take(&mut x.n); let w = z; w.go() + k }";
    let model = open(taken, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("with the code at"), "{model}");
    assert!(model.contains("← (Default_default outside')"), "{model}");
}

#[test]
fn code_that_nests_very_deep_does_not_stop_formal() {
    let sum = vec!["a"; 1000].join(" + ");
    let model = strict(&format!("fn f(a: u64) -> u64 {{ {sum} }}"));
    assert!(model.expect("a model").contains("def f ("));
}

#[test]
fn a_macro_of_the_library_can_have_its_path() {
    for (path, plain) in [
        (
            "fn f(n: usize) -> Vec<u8> { std::vec![0; n] }",
            "fn f(n: usize) -> Vec<u8> { vec![0; n] }",
        ),
        (
            "fn f(n: u8) -> u8 { ::core::assert!(n > 3); n }",
            "fn f(n: u8) -> u8 { assert!(n > 3); n }",
        ),
        (
            "fn f(n: u8) -> String { alloc::format!(\"{n}\") }",
            "fn f(n: u8) -> String { format!(\"{n}\") }",
        ),
        (
            "fn f(n: u8) -> u8 { if core::matches!(n, 3 | 4) { 1 } else { std::unreachable!() } }",
            "fn f(n: u8) -> u8 { if matches!(n, 3 | 4) { 1 } else { unreachable!() } }",
        ),
    ] {
        let body = |source: &str| {
            let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
            let body = model
                .split_once("\ndef f (")
                .map(|(_, body)| body.to_string());
            body.expect("a model")
        };
        assert_eq!(body(path), body(plain));
    }
    let own = "mod std { macro_rules! two { () => { 2 } } pub(crate) use two as vec; }\nfn f() -> u8 { std::vec!() }";
    let model = open(own, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("with the code at"), "{model}");
}

#[test]
fn a_static_that_formal_cannot_read_is_an_unknown_value_of_its_type() {
    let head = "struct Lock { n: other::Cell }\nstatic LOCKS: [Lock; 4] = [const { Lock { n: other::Cell::new(0) } }; 4];\nstatic TABLE: [u8; 4] = include!(\"t.rs\");\nstatic mut COUNT: u8 = other::first();\n";
    for (body, held) in [
        ("LOCKS.len()", ": (List Lock) := (LOCKS outside')"),
        ("TABLE[k] as usize", ": (List Int) := (TABLE outside')"),
        ("unsafe { COUNT as usize }", " := (COUNT outside')"),
        ("NOWHERE.go(k)", ": NOWHERE_answer := (NOWHERE outside')"),
    ] {
        let source = format!("{head}fn f(k: usize) -> usize {{ {body} }}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
        assert!(model.contains(held), "{source}\n{model}");
    }
    let lost = open("fn f(k: u8) -> u8 { k + nowhere }", "f");
    assert!(lost.is_ok_and(|model| model.contains("what `nowhere` holds")));
}

#[test]
fn a_function_of_other_code_can_be_given_by_its_path() {
    let head = "use other::{helper, Kind};\n";
    for (body, called) in [
        ("v.map(other::make); 0", "(other_make outside' "),
        ("v.map(helper); 0", "(other_helper outside' "),
        ("v.map(Kind::One); 0", "(other_Kind_One outside' "),
        ("v.ok_or_else(other::none); 0", "(other_none outside')"),
        ("v.ok_or(3).map_err(helper); 0", "(other_helper outside' "),
        (
            "let k: Vec<other::T> = v.into_iter().map(helper).collect(); 0",
            "(other_helper outside' ",
        ),
        ("v.map(u32::from).unwrap_or(0) as u8", "u32"),
    ] {
        let source = format!("{head}fn f(v: Option<u8>) -> u8 {{ {body} }}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
        assert!(model.contains(called), "{source}\n{model}");
    }
}

#[test]
fn two_functions_of_one_name_in_two_modules_stay_apart() {
    let source = "mod a { pub fn all(k: u8) -> u8 { k / 2 } pub fn twice(k: u8) -> u8 { all(k) } }\nmod b { pub fn all(k: u8) -> u8 { crate::a::all(k) / 3 } }\nfn all(k: u8) -> u8 { a::all(k) + b::all(k) + a::twice(k) }\nfn f(k: u8) -> u8 { all(k) }";
    let model = strict(source).unwrap_or_else(|why| panic!("{why}"));
    let of = |name: &str| {
        let start = format!("\ndef {name} (");
        let body = model.split_once(&start).map(|(_, rest)| rest);
        body.and_then(|rest| rest.split("\n\n").next())
            .unwrap_or_default()
    };
    assert!(of("all").contains("← all_2 (k)"), "{model}");
    assert!(of("all").contains("← all_3 (k)"), "{model}");
    assert!(of("all_2").contains("Int.tdiv k 2"), "{model}");
    assert!(of("all_3").contains("← all_2 (k)"), "{model}");
    assert!(of("twice").contains("← all_2 (k)"), "{model}");
}

#[test]
fn a_field_can_hold_a_range_and_texts_can_be_joined() {
    let head = "struct R { r: std::ops::Range<usize>, n: usize }\n";
    for (source, wanted) in [
        (
            "fn f(r: &mut R, k: usize) { r.r = k..r.n; }",
            "r with r := (Range.mk k r.n",
        ),
        (
            "fn f(r: &mut R) { r.r = r.r.end..r.n; }",
            "(Range.mk r.r.«end» r.n",
        ),
        (
            "fn f(a: String, b: String) -> String { [a, b].concat() }",
            "(Lang.flat [a, b])",
        ),
        (
            "fn f(a: Vec<String>) -> usize { a.concat().len() }",
            "(Lang.size (Lang.flat a))",
        ),
        (
            "fn f(a: &str) -> usize { let mut c = a.chars(); c.next(); c.as_str().len() }",
            "(Lang.size c)",
        ),
    ] {
        let model = strict(&format!("{head}{source}"));
        let model = model.unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(wanted), "{source}\n{model}");
    }
}

#[test]
fn a_part_of_a_list_can_be_taken_out_or_lent() {
    for (source, wanted) in [
        (
            "fn f(v: &mut Vec<u8>, n: usize) { v.drain(..n); }",
            "← (Lang.withoutPart v'2 0 n)",
        ),
        (
            "fn f(v: &mut Vec<u8>, n: usize) -> Vec<u8> { v.drain(1..=n).collect() }",
            "Int := (n + 1)",
        ),
        (
            "fn f(v: &mut Vec<u8>) -> u8 { let mut t = 0; for k in v.drain(..) { t ^= k; } t }",
            "← (Lang.withoutPart v'",
        ),
        (
            "fn f(s: &mut String, n: usize) { s.drain(..n); }",
            "← (Lang.withoutLetters v'2 0 n)",
        ),
        ("fn f(v: &mut Vec<u8>) { v.resize(9, 7); }", " 9 7)"),
        (
            "fn f(v: &mut Vec<u8>) { v.reserve(9); v.push(1); }",
            "(Lang.roomFor ",
        ),
        (
            "fn f(v: &mut [u8], n: usize) -> Option<usize> { let w = v.get_mut(1..n)?; w[0] = 1; Some(w.len()) }",
            "v := (Lang.putBack v v'2 w)",
        ),
        (
            "fn f(v: &[u8]) -> Vec<u8> { let mut r = v.to_owned(); r[0] = 1; r }",
            "r := (List.set r (Int.toNat 0) 1)",
        ),
    ] {
        let model = strict(source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(wanted), "{source}\n{model}");
    }
    let source = "fn f(v: &mut Vec<u8>, n: usize) { v.resize(n, 7); }";
    assert!(strict(source).is_err());
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("room for so many items"), "{model}");
}

#[test]
fn a_function_that_a_macro_makes_for_an_own_type_is_a_question() {
    let head = "struct A { n: u8 }\nstruct W { a: A }\nmake_all! { A }\n";
    for (source, wanted) in [
        (
            "fn f(k: u8) -> A { A::new_unchecked(k + 1) }",
            "← (A_new_unchecked outside' v'1)",
        ),
        ("fn f(k: A) -> u8 { k.size() + 1 }", "← (A_size outside' k)"),
        ("fn f(k: &mut A) -> u8 { k.grow(3); k.n }", "k := v'1.2"),
        (
            "fn f(n: u8) -> u8 { let mut k = A { n }; k.grow(3); k.n }",
            "k := v'1.2",
        ),
        (
            "fn f(w: &mut W) -> u8 { w.a.grow(3); w.a.n }",
            "w := { w with a := v'1.2 }",
        ),
    ] {
        let source = format!("{head}{source}");
        assert!(strict(&source).is_err(), "{source}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
        assert!(model.contains(wanted), "{source}\n{model}");
    }
    let two = "struct A { n: u8 }\nimpl A { #[cfg(some_name)] fn g(&self) -> u8 { 1 } #[cfg(not(some_name))] fn g(&self) -> u8 { 2 } }\nfn f(a: &A) -> u8 { a.g() }";
    let model = open(two, "f").unwrap_or_else(|why| panic!("{two}\n{why}"));
    assert!(model.contains("gap: a.g() -/"), "{model}");
}

#[test]
fn a_method_is_found_through_the_deref_of_the_code() {
    let head = "struct D { v: Vec<u8> }\nimpl std::ops::Deref for D { type Target = Vec<u8>; fn deref(&self) -> &Vec<u8> { &self.v } }\n";
    for (source, wanted) in [
        ("fn f(d: &D) -> usize { d.len() }", "← D_deref (d)"),
        ("fn f(d: &D) -> bool { d.contains(&1) }", "← D_deref (d)"),
        (
            "impl D { fn len(&self) -> usize { 7 } }\nfn f(d: &D) -> usize { d.len() }",
            "← D_len (d)",
        ),
    ] {
        let source = format!("{head}{source}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("gap: "), "{source}\n{model}");
        assert!(model.contains(wanted), "{source}\n{model}");
    }
    let source = format!("{head}fn f(d: &mut D) {{ d.push(1); }}");
    let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
    assert!(model.contains("d := v'1"), "{model}");
}

#[test]
fn a_raw_pointer_changes_its_variable_at_any_time() {
    for (function, name, times) in [
        (
            "unsafe fn f(b: u8) -> u8 { let mut v = b; let r = other::ffi(&mut v as *mut u8, 3); if r == 0 { return 0; } v }",
            "v",
            2,
        ),
        (
            "fn f(b: &mut u8) -> u8 { let r = unsafe { other::ffi(b as *mut u8, 3) }; if r == 0 { return 0; } *b }",
            "b",
            2,
        ),
        (
            "fn f(b: u8) -> u8 { let mut v = b; let p = &raw mut v; v = 5; let r = unsafe { other::read(p) }; r }",
            "v",
            3,
        ),
        (
            "fn f(b: u8) -> u8 { let mut v = b; let p = std::ptr::addr_of_mut!(v); other::go(p); v }",
            "v",
            1,
        ),
    ] {
        let model = open(function, "f").unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(renewed(&model, name) >= times, "{function}\n{model}");
    }
}

#[test]
fn two_variables_of_one_name_keep_their_own_references() {
    let source = "fn f(b: u8) -> u8 { let mut v = b; let p = other::P::new(&mut v); let r = { let v = 5u8; p.go(); v }; r / 2 + v }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(renewed(&model, "v") > 0, "{model}");
    assert!(!model.contains("(f_v outside' v_'"), "{model}");
    let arms = "fn f(b: u8, k: other::K) -> u8 { let mut v = b; let p = other::P::new(&mut v); match k.n() { Some(w) if w > v => p.go(), _ => {} } v }";
    if let Ok(model) = open(arms, "f") {
        assert!(renewed(&model, "v") > 1, "{model}");
    }
}

#[test]
fn a_receiver_with_a_type_is_the_value_in_it() {
    let head = "use std::{pin::Pin, rc::Rc, sync::Arc};\nstruct A { n: u8 }\n";
    for (receiver, body) in [
        ("self: Box<Self>", "self.n"),
        ("self: Rc<Self>", "self.n"),
        ("self: Arc<Self>", "self.n"),
        ("self: &std::sync::Arc<Self>", "self.n"),
        ("self: &Self", "self.n"),
        ("self: Self", "self.n"),
    ] {
        let source = format!("{head}impl A {{ fn f({receiver}) -> u8 {{ {body} }} }}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("return self.n"), "{source}\n{model}");
    }
    for (receiver, body) in [
        ("self: &mut Self", "self.n = 3;"),
        ("mut self: Pin<&mut Self>", "self.n = 3;"),
        (
            "self: Pin<&mut Self>",
            "let t = Pin::get_mut(self); t.n = 3;",
        ),
    ] {
        let source = format!("{head}impl A {{ fn f({receiver}) {{ {body} }} }}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("with n := 3"), "{source}\n{model}");
    }
    let own =
        "struct Arc<T>(T);\nstruct A { n: u8 }\nimpl A { fn f(self: Arc<Self>) -> u8 { self.n } }";
    assert!(strict(own).is_err());
    let copies = "struct A { n: u8 }\nimpl Clone for A { fn clone(&self) -> A { A { n: 9 } } }\nimpl A { fn f(self: std::sync::Arc<Self>) -> u8 { let t = self.clone(); t.n } }";
    assert!(strict(copies).is_err());
}

#[test]
fn a_closure_that_answers_nothing_changes_its_variables() {
    for (body, changed) in [
        ("k.map(|a| n = a); n", "n := "),
        ("k.map(|a| { n = a; }); n", "n := "),
        ("k.map(|a| n = a).unwrap_or_else(|| n = 4); n", "n := 4"),
        ("k.map(|a| n += a).is_some() as u8 + n", "n := "),
    ] {
        let source = format!("fn f(k: Option<u8>) -> u8 {{ let mut n = 0; {body} }}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(changed), "{source}\n{model}");
    }
}

#[test]
fn append_empties_the_list_that_it_takes() {
    let source = "struct S { a: Vec<u8>, b: Vec<u8> }\nimpl S { fn f(&mut self) { self.a.append(&mut self.b); } }";
    let model = strict(source).unwrap_or_else(|why| panic!("{why}"));
    assert!(
        model.contains("List.append") && model.contains("b := []"),
        "{model}"
    );
}

#[test]
fn a_local_of_an_unknown_type_can_keep_what_a_call_lends_it() {
    let body = "let mut b = [0u8; 8]; c.go(&mut b); b[0] = 3; c.stop(); b[0]";
    let local = format!("fn f(n: u8) -> u8 {{ let mut c = other::P::new(n); {body} }}");
    let model = open(&local, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("with the code at"), "{model}");
    assert!(renewed(&model, "b") > 1, "{model}");
    assert_eq!(renewed(&model, "c"), 0, "{model}");
    let given = format!("fn f(c: &mut other::P) -> u8 {{ {body} }}");
    let model = open(&given, "f").unwrap_or_else(|why| panic!("{why}"));
    assert_eq!(renewed(&model, "b"), 0, "{model}");
}

#[test]
fn an_arm_without_braces_is_a_step_of_its_own() {
    let source = "struct A { v: Vec<u8> }\nimpl A { fn f(&mut self) -> u8 { match self.v.weird() { 3 => self.v.len() as u8, _ => { self.v.push(3); self.v[0] } } } }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("(List.length self.v)"), "{model}");
    assert!(model.contains("(Lang.item self.v 0)"), "{model}");
    let asked = model.lines().filter(|line| line.contains("← (A_f_self "));
    assert!(asked.count() > 3, "{model}");
}

#[test]
fn a_reference_that_each_branch_got_from_unknown_code_can_change() {
    let source = "fn f(v: &mut Vec<u8>, n: u8) -> usize { let w: &mut u8 = if n == 0 { other::first(v) } else { other::second(v) }; *w = 3; v.len() }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("  w := 3"), "{model}");
    assert!(renewed(&model, "v") > 1, "{model}");
    let own = "fn f(v: &mut Vec<u8>, k: &mut u8, n: u8) -> u8 { let w: &mut u8 = if n == 0 { other::first(v) } else { &mut *k }; *w = 3; *k }";
    let model = open(own, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(renewed(&model, "k") > 1, "{model}");
}

#[test]
fn code_outside_the_file_can_decide_the_type_of_a_number() {
    let source = "fn f(h: other::H) -> usize { let mut b = 0; loop { other::get(h, &mut b); if b == 3 { break; } b += 1; } b as usize }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("(the_whole_number_0 outside')"), "{model}");
    assert!(!model.contains("with the code at"), "{model}");
    let told = "fn f(h: other::H) -> usize { let mut b = 0; other::get(h, &mut b); let k: u16 = b; k as usize }";
    let model = open(told, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("let mut b : Int := 0"), "{model}");
}

#[test]
fn a_type_whose_shape_lean_cannot_hold_is_a_type_of_outside_code() {
    let source = "enum E { B(u8), A(Box<(E, E)>), N } fn f(n: u8, e: E) -> u8 { let k = match e { E::B(k) => k, _ => 7 }; k / 2 + n / 2 }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("(E_B_matches outside' e)"), "{model}");
    assert!(strict(source).is_err());
}

#[test]
fn an_attribute_about_coverage_changes_nothing() {
    let source = "#[cfg_attr(coverage_nightly, coverage(off))] fn f(n: u8) -> u8 { n / 2 }";
    assert_eq!(strict(source).map(|_| ()), Ok(()));
}

#[test]
fn a_case_of_a_type_that_lean_cannot_hold_is_a_question() {
    let types =
        "enum E { B(u8), A(Box<(E, E)>), N } enum L<'a> { M(&'a mut u8), A(Box<(L<'a>, u8)>) }";
    let source = format!(
        "{types} fn f(v: &mut Vec<u8>, n: u8) -> (E, E) {{ let k = g(v); (E::A(Box::new((k, E::B(n)))), E::N) }} fn g(v: &mut Vec<u8>) -> E {{ v.push(1); E::B(1) }}"
    );
    let model = open(&source, "f").unwrap_or_else(|why| panic!("{why}"));
    for wanted in ["E_A outside'", "E_B outside'", "E_N outside'"] {
        assert!(model.contains(wanted), "{wanted}\n{model}");
    }
    assert!(!model.contains("with the code at"), "{model}");
    for body in [
        "let k = L::M(&mut n); other::go(k); n",
        "let k = L::M(&mut (n)); other::go(k); n",
        "use L::*; let k = M(&mut n); other::go(k); n",
        "let k = L::A(Box::new((L::M(&mut n), 3))); other::go(k); n",
    ] {
        let source = format!("{types} fn f(mut n: u8) -> u8 {{ {body} }}");
        if let Ok(model) = open(&source, "f") {
            assert!(renewed(&model, "n") > 0, "{body}\n{model}");
        }
    }
}

#[test]
fn a_tuple_of_names_without_a_value_declares_each_of_them() {
    let source = "fn f(n: u8) -> u8 { let (mut a, b); if n > 3 { a = 1; b = 2; } else { a = 3; b = 4; } a += b; a }";
    assert_eq!(strict(source).map(|_| ()), Ok(()));
}

#[test]
fn an_outside_type_keeps_apart_from_an_own_one_that_lean_names_differently() {
    let source = "struct Type { n: u8 } mod m { fn g(k: other::Type) -> u8 { k.go() } pub fn f(t: super::Type, k: other::Type) -> u8 { g(k) / 2 + t.n / 2 } }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert_eq!(model.matches("structure Type' where").count(), 1, "{model}");
}

#[test]
fn an_answer_gets_the_outside_type_that_later_code_gives_it() {
    let source = "use other::Event; fn f(c: &mut other::C) -> u8 { let mut last: Option<Event> = None; let mut all = Vec::new(); loop { match c.poll() { Ok(Some(e)) => { if e.on() { last = Some(e); } else { if let Some(l) = last.take() { all.push(l); } all.push(e); } } _ => break, } } for e in all.into_iter() { other::go(e); } 1 }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("with the code at"), "{model}");
    assert!(
        model.contains("let mut all : (List other_Event)"),
        "{model}"
    );
    let guessed = "fn f(o: &mut other::O, n: u8) -> u8 { let w = o.list(); w.push(n); w[0] }";
    let model = open(guessed, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("let mut w : other_O_list_answer"), "{model}");
}

#[test]
fn an_answer_whose_type_later_code_tells_can_still_hold_a_reference() {
    let source = "use other::W; fn f(v: &mut Vec<u8>) -> usize { let e = other::wrap(v); if e.on() { return 0; } let mut all: Vec<W> = Vec::new(); all.push(e); other::go(all); v.len() }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("let e : other_W"), "{model}");
    assert!(renewed(&model, "v") > 1, "{model}");
}

#[test]
fn an_answer_moved_into_a_literal_can_still_hold_a_reference() {
    for body in [
        "let ks = other::kf(v); let k = other::KeyDown { ks, held: false }; other::go(k); v.len()",
        "let ks = other::kf(v); other::go(other::Event::Key(ks)); v.len()",
        "let k = other::KeyDown { ks: v, held: false }; other::go(k); 3",
    ] {
        let source = format!("fn f(v: &mut Vec<u8>) -> usize {{ {body} }}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{body}\n{why}"));
        assert!(renewed(&model, "v") > 0, "{body}\n{model}");
    }
}

#[test]
fn a_pattern_and_a_parameter_tell_the_type_of_an_answer() {
    for (source, wanted) in [
        (
            "use other::{C, X}; enum E { A(X), B(other::Y) } impl From<X> for E { fn from(x: X) -> E { E::A(x) } } impl From<other::Y> for E { fn from(y: other::Y) -> E { E::B(y) } } fn f(c: &C) -> Result<u8, E> { match c.poll() { Err(e @ X::Io(..)) => Err(E::from(e)), _ => Ok(1) } }",
            "E.A",
        ),
        (
            "use other::Held; struct S { n: u8 } fn f(s: &other::Place<S>) { let mut g = s.hold(); g.up(3); h(g); } fn h(mut g: Held<'_, S>) { g.up(4); }",
            "let g : other_Held_S",
        ),
        (
            "use other::Point; fn f(p: Point<f32>, m: other::M) -> Point<f32> { if m.shift { Point { x: p.y, y: 0.0 } } else { p } }",
            "structure other_Point_f32 where",
        ),
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{model}");
        assert!(model.contains(wanted), "{wanted}\n{model}");
    }
}

#[test]
fn a_constant_can_change_its_own_variables() {
    let source = "const T: [u8; 4] = { let mut t = [0u8; 4]; let mut i = 0; while i < 4 { t[i] = 2 * i as u8; i += 1; } t }; fn f(k: usize) -> u8 { T[k % 4] }";
    let model = model("a.rs", source, "f", None).unwrap_or_else(|why| panic!("{why}"));
    assert!(
        model.contains("let mut t : ") && model.contains("let mut i : "),
        "{model}"
    );
}

#[test]
fn a_lock_gives_a_value_of_the_type_that_it_holds() {
    let held = "struct S { n: u8, m: BTreeMap<u64, u64> }";
    for (uses, ty, take, gives) in [
        (
            "std::sync::Mutex",
            "Mutex",
            "lock().unwrap()",
            "Lang.Result S",
        ),
        (
            "std::sync::RwLock",
            "RwLock",
            "write().unwrap()",
            "Lang.Result S",
        ),
        ("std::cell::RefCell", "RefCell", "borrow_mut()", "Option S"),
        ("parking_lot::RwLock", "RwLock", "write()", "Option S"),
        (
            "parking_lot::Mutex",
            "Mutex",
            "try_lock().unwrap()",
            "Option (Option S)",
        ),
    ] {
        let source = format!(
            "use std::collections::BTreeMap; use {uses}; {held} fn f(s: &{ty}<S>, k: u64) -> u8 {{ let mut g = s.{take}; g.m.remove(&k); g.n }}"
        );
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(gives), "{gives}\n{model}");
        assert!(model.contains("S.fits"), "{model}");
        assert!(model.contains("return (g.n, outside')"), "{model}");
        assert_eq!(model.matches("gap: ").count(), 1, "{model}");
    }
}

#[test]
fn a_lock_that_a_static_makes_at_its_first_use_is_a_lock_too() {
    let source = "use std::sync::{LazyLock, Mutex}; static T: LazyLock<Mutex<Vec<u8>>> = LazyLock::new(|| Mutex::new(Vec::new())); fn f(k: u8) -> usize { let mut t = T.lock().unwrap(); t.push(k); t.len() }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("Lang.Result (List Int)"), "{model}");
    assert_eq!(model.matches("gap: ").count(), 2, "{model}");
}

#[test]
fn two_equal_definitions_of_a_macro_mean_the_same() {
    let twice = |second: &str| {
        let source = format!(
            "fn f(k: u8) -> u8 {{ up!(k) }} mod a {{ macro_rules! up {{ ($n:expr) => {{ $n + 1 }}; }} }} mod b {{ macro_rules! up {{\n  // the same\n  ($n:expr) => {{ {second} }}; }} }}"
        );
        model("a.rs", &source, "f", None)
    };
    assert!(twice("$n + 1").is_ok_and(|text| text.contains("(u8 (k + 1))")));
    assert!(twice("$n + 2").is_err());
}

#[test]
fn bytes_that_are_read_as_text_give_a_text_or_an_error() {
    for (body, gives, error) in [
        ("std::str::from_utf8(b)", "&str", "std::str::Utf8Error"),
        ("core::str::from_utf8(b)", "&str", "Utf8Error"),
        ("str::from_utf8(b)", "&str", "Utf8Error"),
        ("String::from_utf8(b.to_vec())", "String", "FromUtf8Error"),
    ] {
        let source = format!(
            "use std::str::Utf8Error; use std::string::FromUtf8Error; fn f(b: &[u8]) -> Result<{gives}, {error}> {{ {body} }}"
        );
        let text = model("a.rs", &source, "f", None).unwrap_or_else(|why| panic!("{body}: {why}"));
        assert!(text.contains("(Lang.fromUtf8 b)"), "{text}");
    }
    let places = "fn f(b: &[u8]) -> usize { match std::str::from_utf8(b) { Ok(t) => t.len(), Err(e) => e.valid_up_to() } }";
    assert!(model("a.rs", places, "f", None).is_err());
    let text = open(places, "f").unwrap_or_else(|why| panic!("{why}"));
    assert_eq!(text.matches("gap: ").count(), 1, "{text}");
}

#[test]
fn a_lock_that_the_code_takes_for_one_statement_keeps_what_the_statement_writes() {
    let source = |body: &str| {
        format!(
            "use std::sync::Mutex; use std::collections::BTreeMap; struct S {{ p: Option<u8>, q: Vec<u8>, m: BTreeMap<u8, u8> }} fn f(s: &Mutex<S>, k: u8) {{ {body} }}"
        )
    };
    for (body, wanted) in [
        (
            "s.lock().unwrap().q.push(k);",
            "q := (formal_guard.q ++ [k])",
        ),
        ("s.lock().unwrap().p = Some(k);", "p := (some k)"),
        ("s.lock().expect(\"free\").q.clear();", "q := (Lang.nothing"),
        ("s.lock().unwrap().p.take();", "p := (Lang.nothing"),
        (
            "if let Some(n) = s.lock().unwrap().m.get_mut(&k) { *n = 1; }",
            "m := (Lang.withEntry formal_guard.m",
        ),
        (
            "*s.lock().unwrap().m.entry(k).or_insert(0) += 1;",
            "m := (Lang.withEntry formal_guard.m",
        ),
    ] {
        let source = source(body);
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(wanted), "{wanted}\n{model}");
        assert!(model.contains("(Outside'.leaves_"), "{model}");
        assert_eq!(model.matches("gap: ").count(), 1, "{model}");
    }
}

#[test]
fn the_state_holds_what_the_code_leaves_in_each_lock() {
    let kept = |body: &str| {
        let source =
            format!("use std::sync::Mutex; fn f(a: &Mutex<u8>, b: &Mutex<u8>) {{ {body} }}");
        open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"))
    };
    let model = kept("*a.lock().unwrap() = 1; *b.lock().unwrap() = 2;");
    assert!(model.contains("structure Outside'"), "{model}");
    assert_eq!(
        model.matches("(Outside'.took outside'").count(),
        2,
        "{model}"
    );
    let places: Vec<&str> = model
        .lines()
        .filter(|line| line.contains("(Outside'.leaves_"))
        .filter_map(|line| line.split_whitespace().rev().nth(1))
        .collect();
    assert_eq!(places.len(), 2, "{model}");
    assert_ne!(places[0], places[1], "{model}");
    let model = kept("let g = a.lock().unwrap(); drop(g); let _ = 1;");
    assert!(!model.contains("gap: drop"), "{model}");
}

#[test]
fn the_state_says_nothing_of_a_lock_that_unknown_code_can_still_change() {
    let last = |body: &str| {
        let source = format!(
            "use std::sync::{{Mutex, MutexGuard}}; fn eat(mut g: MutexGuard<'_, Vec<u8>>) {{ g.push(2); }} fn f(m: &Mutex<Vec<u8>>, a: &mut other::T) {{ let mut g = m.lock().unwrap(); g.push(1); {body} }}"
        );
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        let mut state = model.lines().filter_map(|line| {
            let names = [
                "Outside'.leaves_",
                "Outside'.loses_",
                "held none",
                "(some held)",
            ];
            names
                .into_iter()
                .find(|name| line.contains(name) && line.contains(" := ("))
        });
        state
            .next_back()
            .unwrap_or_else(|| panic!("{model}"))
            .to_string()
    };
    for body in [
        "g.push(2);",
        "std::mem::swap(&mut *g, &mut vec![1]);",
        "let r = &mut *g; other::set(r);",
        "other::set(&mut *g);",
    ] {
        assert_eq!(last(body), "Outside'.leaves_", "{body}");
    }
    for body in [
        "let mut w = other::wrap(&mut *g); w.go();",
        "let mut w = g.iter_mut(); other::step(&mut w);",
        "other::keep(a, &mut *g); a.go();",
    ] {
        assert_eq!(last(body), "Outside'.loses_", "{body}");
    }
    for body in [
        "eat(g);",
        "let mut h = g; h.push(2);",
        "other::go!(g);",
        "other::set(&mut g);",
        "other::keep(a, &mut g); a.go();",
    ] {
        assert_eq!(last(body), "held none", "{body}");
    }
}

/// The model of `f`, whose locks `a` and `b` hold a number and `v` a list.
fn locked(body: &str) -> String {
    let source = format!(
        "use std::sync::{{Mutex, MutexGuard}}; fn swaps<'a>(g: &mut MutexGuard<'a, u8>, h: MutexGuard<'a, u8>) {{ *g = h; }} fn adds(v: &mut Vec<u8>) {{ v.push(1); }} fn f(a: &Mutex<u8>, b: &Mutex<u8>, v: &Mutex<Vec<u8>>, c: &std::cell::RefCell<u8>, p: &parking_lot::Mutex<Option<u8>>) {{ {body} }}"
    );
    open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"))
}

/// The part of `model` that formal writes for the asked function.
fn asked_part(model: &str) -> &str {
    let at = model.find("\ndef f (").unwrap_or_else(|| panic!("{model}"));
    &model[at..]
}

#[test]
fn a_guard_that_another_guard_can_replace_says_nothing_of_its_lock() {
    for body in [
        "let mut x = a.lock().unwrap(); let mut y = b.lock().unwrap(); std::mem::swap(&mut x, &mut y);",
        "let mut x = a.lock().unwrap(); let y = b.lock().unwrap(); swaps(&mut x, y); *x = 5;",
        "let mut x = a.lock().unwrap(); let r = &mut x; *r = b.lock().unwrap(); **r = 5;",
        "let mut x = p.lock().unwrap(); x = 5;",
        "let mut x = a.lock(); x = b.lock();",
    ] {
        let model = locked(body);
        assert!(
            !asked_part(&model).contains("(some held)"),
            "{body}\n{model}"
        );
    }
    let model = locked("let mut g = v.lock().unwrap(); adds(&mut g);");
    assert!(asked_part(&model).contains("Outside'.leaves_"), "{model}");
}

#[test]
fn a_function_of_the_code_named_drop_can_write_a_guard() {
    let source = "use std::sync::{Mutex, MutexGuard}; fn drop(mut g: MutexGuard<'_, u8>) { *g = 9; } fn f(a: &Mutex<u8>) { let mut x = a.lock().unwrap(); *x = 3; drop(x); }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("(some held)"), "{model}");
}

#[test]
fn a_lock_that_formal_cannot_follow_has_an_entry_of_its_own() {
    for body in [
        "c.replace(5); *a.lock().unwrap() = 1;",
        "let mut g = c.try_borrow_mut().unwrap(); *g = 4; *a.lock().unwrap() = 1;",
        "if let Ok(mut g) = b.try_lock() { *g = 5; } *a.lock().unwrap() = 1;",
        "*Mutex::lock(b).unwrap() = 1; *a.lock().unwrap() = 1;",
    ] {
        let model = locked(body);
        assert!(
            asked_part(&model).contains("(Outside'.missed outside')"),
            "{body}\n{model}"
        );
    }
    let model = locked("c.replace(5);");
    assert!(!model.contains("Left'"), "{model}");
    let model = locked("let mut g = a.lock().unwrap_or_else(|e| e.into_inner()); *g = 2;");
    assert!(
        asked_part(&model).contains(".getD Left'.unknown"),
        "{model}"
    );
}

#[test]
fn a_lock_in_generic_code_or_on_several_lines_has_an_entry() {
    let first = "use std::sync::Mutex; struct W<T> { m: Mutex<T> } impl<T> W<T> { fn set(&self, t: T) { *self.m.lock().unwrap() = t; } } fn f(x: &W<u8>, b: &Mutex<u8>) { x.set(4); *b.lock().unwrap() = 1; }";
    let second = "use std::sync::Mutex; fn f<T: Clone>(m: &Mutex<Vec<u8>>, t: T) { let mut g = m.lock().unwrap(); g.push(1); }";
    let third = "use std::sync::Mutex; use std::collections::BTreeMap; struct Q { s: Mutex<\n  BTreeMap<u8, u8>,\n> }\nfn f(q: &Q) { q.s.lock().unwrap().insert(1, 2); }";
    let fourth = "use std::sync::Mutex; fn f(a: &Mutex<&'static str>, b: &Mutex<u8>) { *a.lock().unwrap() = \"x\"; *b.lock().unwrap() = 1; }";
    for (source, count) in [(first, 2), (second, 1), (third, 1), (fourth, 2)] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        let entries = ["(Outside'.took outside'", "(Outside'.missed outside')"];
        let entries: usize = entries
            .iter()
            .map(|entry| model.matches(entry).count())
            .sum();
        assert_eq!(entries, count, "{model}");
    }
}

#[test]
fn a_write_of_a_callback_through_a_guard_reaches_the_state() {
    let model = locked("let mut g = v.lock().unwrap(); other::each(|x: u8| g.push(x));");
    let part = asked_part(&model);
    let (gets, leaves) = (part.find(" gets\""), part.find("(Outside'.leaves_"));
    assert!(gets.is_some() && gets < leaves, "{model}");
    let model = locked(
        "let mut g = v.lock().unwrap(); let mut w = other::wrap(|x: u8| g.push(x)); w.go();",
    );
    assert!(asked_part(&model).contains("(Outside'.loses_"), "{model}");
}

#[test]
fn the_right_side_of_an_update_through_a_lock_runs_in_the_order_of_rust() {
    let source = |body: &str| {
        let source = format!(
            "use std::sync::Mutex; fn f(a: &Mutex<String>, b: &Mutex<String>, n: &Mutex<usize>, v: &[u8]) {{ {body} }}"
        );
        open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"))
    };
    let model = source("*a.lock().unwrap() += b.lock().unwrap().as_str();");
    let first = asked_part(&model)
        .lines()
        .find(|line| line.contains("_lock outside' "));
    assert!(first.is_none_or(|line| line.ends_with(" a)")), "{model}");
    let model = source("*n.lock().unwrap() += v.len();");
    assert!(model.contains("(Outside'.leaves_"), "{model}");
}

#[test]
fn two_blocks_that_declare_one_name_give_it_two() {
    let model = locked("v.lock().unwrap().push(1); v.lock().unwrap().push(2);");
    assert_eq!(
        model.matches("let mut formal_guard :").count(),
        1,
        "{model}"
    );
    assert_eq!(model.matches("let mut formal_guard'").count(), 1, "{model}");
    let model =
        locked("{ let mut g = a.lock().unwrap(); *g = 1; } let (mut g, h) = (1u8, 2u8); g = h;");
    let part = asked_part(&model);
    assert_eq!(part.matches("(Outside'.leaves_").count(), 1, "{model}");
}

#[test]
fn a_type_of_the_code_named_like_an_error_of_the_library_is_its_own() {
    for name in ["Utf8Error", "FromUtf8Error", "ParseIntError"] {
        let source = format!(
            "enum {name} {{ Short, Bad(usize) }} fn f(n: usize) -> Result<usize, {name}> {{ if n == 0 {{ Err({name}::Short) }} else {{ Ok(n) }} }}"
        );
        let text = model("a.rs", &source, "f", None).unwrap_or_else(|why| panic!("{why}"));
        assert!(text.contains(&format!("inductive {name}")), "{text}");
    }
}

#[test]
fn a_loop_over_a_closure_that_leaves_or_owns_its_values_is_not_rewritten() {
    for source in [
        "fn f(v: &[Option<u8>]) -> Option<u32> { let mut n = 0u32; for r in v.iter().map(|x| Some(vec![(*x)?])) { if r.is_none() { n = 7; } } Some(n) }",
        "macro_rules! z { ($x:expr) => { if $x == 0 { return 9 } } } fn f(v: &[u8]) -> u8 { let mut n = 0; for r in v.iter().map(|x| { z!(*x); 10 / *x }) { n = r; } n }",
        "fn f(v: &[i64], k0: i64) -> i64 { let mut k = k0; let mut t = 0; for y in v.iter().map(move |x| *x / k) { k = 7; t = y; } t + k }",
        "struct S { n: u8 } impl S { fn keys(&self) -> [u8; 2] { [1, self.n] } } fn f(s: &S) -> u8 { let mut t = 0; for y in s.keys().map(|k| 10 / k) { t = y; break; } t }",
        "type K = [u8; 2]; struct S { n: u8 } impl S { fn keys(&self) -> K { [1, self.n] } } fn f(s: &S) -> u8 { let mut t = 0; for y in s.keys().map(|k| 10 / k) { t = y; break; } t }",
        "struct L { v: Vec<u8> } impl L { fn iter(&self) -> L { L { v: self.v.clone() } } fn map(self, g: impl Fn(u8) -> u8) -> Vec<u8> { self.v.into_iter().map(g).collect() } } fn f(s: &L) -> u8 { let mut t = 0; for y in s.iter().map(|k| 10 / k) { t = y; break; } t }",
    ] {
        let text = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!text.contains("formal_item"), "{text}");
    }
    let source = "struct S { v: Vec<u8> } impl S { fn map(n: u8) -> u8 { n } fn iter(&self) -> std::slice::Iter<'_, u8> { self.v.iter() } } fn f(s: &S) -> u8 { let mut t = 0; for y in s.v.iter().map(|k| 10 / k) { t = y; } t }";
    let text = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(text.contains("formal_item"), "{text}");
}

#[test]
fn a_large_model_closes_no_type_that_code_can_compare_or_run() {
    let source = large("fn f(b: &Big, c: &Big) -> bool { b.p7 == c.p7 }");
    let text = model("a.rs", &source, "f", None).unwrap_or_else(|why| panic!("{why}"));
    assert!(!text.contains("id : Nat"), "{text}");
    let source = large(
        "#[derive(PartialEq)] struct Un; #[derive(PartialEq)] enum One { Only } #[derive(PartialEq)] struct Two { o: One, t: bool } struct W { u: Un, o: One, t: Two } fn f(b: &Big, c: &W, d: &W) -> bool { other::go(b.p7.clone()); c.u == d.u && c.o == d.o && c.t == d.t }",
    );
    let text = open(&source, "f").unwrap_or_else(|why| panic!("{why}"));
    for name in ["Un", "One", "Two"] {
        assert!(
            !text.contains(&format!("structure {name} where\n  id")),
            "{text}"
        );
    }
}

#[test]
fn the_end_of_a_value_does_nothing_without_code_of_its_own() {
    let ends = |body: &str| {
        let source = format!(
            "struct D {{ n: u8 }} impl Drop for D {{ fn drop(&mut self) {{ println!(\"x\"); }} }} struct P {{ n: u8 }} fn f(d: D, p: P, v: Vec<u8>, o: other::T) -> u8 {{ {body} 1 }}"
        );
        open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"))
    };
    let (plain, twice) = (
        ends("std::mem::forget(o);"),
        ends("drop(p); std::mem::drop(v); std::mem::forget(o);"),
    );
    let gaps = |model: &str| model.matches("gap: ").count();
    assert_eq!(gaps(&plain), gaps(&twice), "{twice}");
    assert!(ends("drop(o);").contains("gap: drop"));
}

#[test]
fn a_lock_that_is_taken_twice_can_hold_another_value() {
    let source = "use std::cell::RefCell; fn f(s: &RefCell<u8>) -> bool { let a = *s.borrow(); let b = *s.borrow(); a == b }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert_eq!(
        model.matches("RefCell_u8_borrow outside'").count(),
        2,
        "{model}"
    );
    let after = "outside' := (Lang.afterCall outside' \"std_cell_RefCell_u8_borrow\"";
    assert_eq!(model.matches(after).count(), 2, "{model}");
}

#[test]
fn a_type_named_like_a_lock_is_no_lock() {
    let source =
        "use other::Mutex; struct S { n: u8 } fn f(s: &Mutex<S>) -> u8 { let g = s.lock(); g.n }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(
        !model.contains("Option S\n") && !model.contains("S.fits"),
        "{model}"
    );
}

/// The types of a large structure, and a function that reads one field of it.
fn large(reads: &str) -> String {
    let types =
        (0..50).map(|at| format!("#[derive(PartialEq, Clone)] struct P{at} {{ a{at}: u8 }}\n"));
    let fields = (0..50).map(|at| format!("p{at}: P{at}, "));
    let (types, fields): (String, String) = (types.collect(), fields.collect());
    format!("{types}#[derive(Clone)] struct Big {{ {fields} n: u8 }}\n{reads}")
}

#[test]
fn a_large_model_keeps_an_enum_whose_case_the_code_reads() {
    for (cases, reader) in [("A(u8), B", "def V.getA"), ("A(u8), List", "def V'getA")] {
        let reads = format!(
            "enum V {{ {cases} }} struct W {{ v: Vec<V> }}\nfn f(b: &mut Big, w: &W) -> u8 {{ if let Some(V::A(n)) = w.v.first() {{ return *n; }} b.n }}"
        );
        let model = open(&large(&reads), "f").unwrap_or_else(|why| panic!("{why}"));
        assert!(model.contains(reader), "{model}");
        assert!(model.contains("inductive V where"), "{model}");
    }
}

#[test]
fn a_large_model_leaves_out_what_nothing_reads() {
    let read = |body: &str| {
        let source = large(&format!(
            "fn f(b: &mut Big, c: P3) -> bool {{ other::go(); {body} }}"
        ));
        open(&source, "f").unwrap_or_else(|why| panic!("{why}"))
    };
    let closed =
        |model: &str, at: usize| model.contains(&format!("structure P{at} where\n  id : Nat"));
    let model = read("b.p7.a7 > b.n");
    assert!(model.contains("p8 : P8") && closed(&model, 8), "{model}");
    assert!(!closed(&model, 7) && !closed(&model, 3), "{model}");
    let model = read("b.p7 = P7 { a7: 3 }; true");
    assert!(!closed(&model, 7) && closed(&model, 8), "{model}");
    let model = read("let P7 { a7: x } = b.p7.clone(); x > 3");
    assert!(!closed(&model, 7) && closed(&model, 8), "{model}");
    let model = read("let d = b.clone(); d.p7 == b.p7");
    assert!(closed(&model, 7), "{model}");
    let source = "#[derive(Default)] struct In { a7: u8 } #[derive(Default)] struct Out { i: In, k: u8 } struct Empty {} fn e(_: Empty) -> u8 { 1 } fn f(b: &mut Big, c: Out) -> Out { let mut o = Out::default(); o.k = b.n + e(Empty {}); o }";
    let model = open(&large(source), "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(
        model.contains("⟨⟨") && model.contains("{  } : Empty)"),
        "{model}"
    );
    assert!(!model.contains("structure In where\n  id"), "{model}");
    assert!(!model.contains("structure Empty where\n  id"), "{model}");
}

#[test]
fn a_function_by_name_runs_like_a_closure_that_calls_it() {
    for body in [
        "r.map_err(h).is_ok()",
        "r.map_err(|e| h(e)).is_ok()",
        "r.ok().unwrap_or_else(n).is_x()",
    ] {
        let source = format!(
            "use other::{{X, Y, Z}}; fn h(x: X) -> Y {{ Y::new(x) }} fn n() -> Z {{ Z::new() }} fn f(r: Result<Z, X>) -> bool {{ {body} }}"
        );
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{body}\n{why}"));
        assert!(!model.contains("with the code at"), "{body}\n{model}");
    }
}

#[test]
fn a_map_takes_the_pairs_of_another_collection() {
    let source = "use std::collections::BTreeMap; fn f(v: &[u8]) -> usize { let mut m = BTreeMap::new(); m.extend(v.iter().map(|i| (*i, 3u8))); let o = m.clone(); m.extend(o); m.len() }";
    let model = strict(source).unwrap_or_else(|why| panic!("{why}"));
    assert_eq!(
        model.matches("m := (Lang.withEntries ").count(),
        2,
        "{model}"
    );
}

#[test]
fn an_outside_value_becomes_a_number_through_a_question() {
    let source =
        "fn f(e: other::E) -> u32 { let k = u32::from(e.group); if k > 3 { 1 } else { k / 2 } }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("← (u32_from outside' "), "{model}");
}

#[test]
fn a_macro_of_a_known_crate_expands_to_its_own_rules() {
    for (source, wanted) in [
        (
            "fn f(i: other::T) -> other::T { let k = syn::parse_macro_input!(i as syn::ItemFn); k.go() }",
            "_ItemFn outside' i",
        ),
        (
            "use syn::{ItemFn, parse_macro_input}; fn f(i: other::T) -> other::T { let k = parse_macro_input!(i as ItemFn); k.go() }",
            "_ItemFn outside' i",
        ),
        (
            "use std::task::{Poll, ready}; fn f(p: Poll<u8>, n: u8) -> Poll<u8> { let t = n; let v = ready!(p); Poll::Ready(v / t) }",
            "← (Lang.nonzero t)",
        ),
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{model}");
        assert!(model.contains(wanted), "{wanted}\n{model}");
    }
}

#[test]
fn a_macro_of_another_crate_with_a_known_name_stays_a_gap() {
    for source in [
        "fn f(p: other::P) -> other::P { let v = mine::ready!(p); v.go() }",
        "use mine::ready; fn f(p: other::P) -> other::P { let v = ready!(p); v.go() }",
        "fn f(p: other::P) -> other::P { let v = ready!(p); v.go() }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains("with the code at"), "{source}\n{model}");
    }
}

#[test]
fn a_macro_of_the_file_wins_over_a_known_one() {
    let source = "macro_rules! ready { ($e:expr) => { $e + 1 }; } fn f(p: u8) -> u8 { ready!(p) }";
    let model = strict(source).unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("p + 1"), "{model}");
}

#[test]
fn what_outside_code_hands_to_a_callback_has_a_type_of_its_own() {
    for body in [
        "if m.on() { n = 1; }",
        "if m.path.on() { n = 1; }",
        "let r = m; r.go(&mut n);",
        "m.k = 3; if m.k == 3 { n = 1; }",
        "x.each(|q| { if q.on() && m.z.on() { n = 1; } });",
    ] {
        let source =
            format!("fn f(x: &other::A) -> u8 {{ let mut n = 0; x.each(|m| {{ {body} }}); n }}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{body}\n{why}"));
        assert!(!model.contains("with the code at"), "{body}\n{model}");
        assert!(
            model.contains("other_A_each_calls_back_answer → "),
            "{model}"
        );
    }
}

#[test]
fn two_values_that_a_callback_gets_have_two_types() {
    let source = "fn f(x: &other::A) -> u8 { let mut n = 0; x.each(|m, k| { if m.on() && k.on() { n = 1; } }); n }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    let wanted = "other_A_each_calls_back_answer → other_A_each_calls_back_answer' → ";
    assert!(model.contains(wanted), "{model}");
}

#[test]
fn a_write_to_what_a_callback_gets_moves_the_count_of_the_outside() {
    let source = "fn f(x: &other::A) -> u8 { let mut n = 0; x.each(|m| { m.k = 3; if m.k == 3 { n = 1; } }); n }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    let write = model.find("\"k changes\"").expect("the write counts");
    let read = model.find("_answer_answer := ").expect("the read asks");
    assert!(write < read, "{model}");
}

const ORDERED: &str = "use std::collections::*; #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)] struct J { a: u8, b: u8 } ";

#[test]
fn a_list_of_any_type_with_a_derived_order_can_be_sorted() {
    for (code, wanted) in [
        (
            "fn f(mut v: Vec<J>) -> Vec<J> { v.sort(); v }",
            "(Lang.sortedUp ",
        ),
        (
            "fn f(mut v: Vec<(u8, u8)>) -> Vec<(u8, u8)> { v.sort_unstable(); v }",
            "(Lang.sortedUp ",
        ),
        (
            "fn f(mut v: Vec<String>) -> Vec<String> { v.sort(); v }",
            "(Lang.sortedUp ",
        ),
        (
            "fn f(mut v: Vec<J>) -> Vec<J> { v.sort_by_key(|j| (j.b, j.a)); v }",
            "(Lang.sortedUpBy ",
        ),
        (
            "fn f(v: Vec<J>) -> Option<J> { v.into_iter().max() }",
            "(Lang.highestUp ",
        ),
        (
            "fn f(v: Vec<J>) -> Option<J> { v.into_iter().min_by_key(|j| (j.b, j.a)) }",
            "(Lang.lowestUpBy ",
        ),
        (
            "fn f(mut v: Vec<u8>) -> Vec<u8> { v.sort(); v }",
            "(Lang.sorted ",
        ),
    ] {
        let model =
            strict(&format!("{ORDERED}{code}")).unwrap_or_else(|why| panic!("{code}\n{why}"));
        assert!(model.contains(wanted), "{wanted}\n{model}");
    }
}

#[test]
fn an_own_type_can_be_a_key() {
    for code in [
        "fn f(v: Vec<J>, k: J) -> bool { let mut s = HashSet::new(); for x in v { s.insert(x); } s.contains(&k) }",
        "fn f(v: Vec<J>) -> usize { let mut m = BTreeMap::new(); for x in v { *m.entry((x, 1u8)).or_insert(0u8) = 1; } m.len() }",
    ] {
        let model =
            strict(&format!("{ORDERED}{code}")).unwrap_or_else(|why| panic!("{code}\n{why}"));
        assert!(model.contains("structure J where\n  a : Int\n  b : Int\n  deriving DecidableEq, Repr, Inhabited, Ord"), "{model}");
    }
}

#[test]
fn only_a_type_that_needs_an_order_gets_one() {
    let source = format!("{ORDERED}fn f(j: J) -> u8 {{ j.a }}");
    let model = strict(&source).unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("Ord"), "{model}");
}

#[test]
fn an_order_that_the_code_writes_itself_is_not_the_derived_one() {
    let own = "#[derive(PartialEq, Eq, Clone)] struct S { n: u8 } impl PartialOrd for S { fn partial_cmp(&self, o: &S) -> Option<std::cmp::Ordering> { Some(self.cmp(o)) } } impl Ord for S { fn cmp(&self, o: &S) -> std::cmp::Ordering { o.n.cmp(&self.n) } } ";
    for code in [
        "fn f(mut v: Vec<S>) -> Vec<S> { v.sort(); v }",
        "fn f(v: Vec<S>) -> Option<S> { v.into_iter().max() }",
        "fn f(mut v: Vec<(S, u8)>) -> Vec<(S, u8)> { v.sort(); v }",
    ] {
        assert!(strict(&format!("{own}{code}")).is_err(), "{code}");
    }
}

#[test]
fn a_closure_that_outside_code_can_keep_changes_its_values_later_too() {
    for (function, times) in [
        (
            "fn f(t: &other::A) -> u8 { let mut n = 0u8; let r = t.lazy(|k: u8| { n += k; }); r.run(); n }",
            1,
        ),
        (
            "fn f(mut t: other::A) -> u8 { let mut n = 0u8; t.on(|k: u8| { n = k; }); t.run(); let m = n; t.run(); m / 2 + n / 2 }",
            2,
        ),
        (
            "fn f(mut t: other::A, v: &[u8]) -> u8 { let mut n = 0u8; for x in v { t.on(|a| { n = *x; }); n = n / 2; } n }",
            3,
        ),
        (
            "fn f(mut t: other::A, n: &mut u8) { t.on(|a| { *n = 3; }); }",
            1,
        ),
    ] {
        let model = open(function, "f").unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains("_calls_back outside' t"), "{model}");
        assert!(!model.contains("with the code at"), "{model}");
        assert_eq!(renewed(&model, "n"), times, "{function}\n{model}");
    }
}

#[test]
fn a_test_that_changes_a_value_around_it_runs_for_each_item_that_a_list_keeps() {
    let source = "fn f(x: &[u8]) -> usize { let mut x = x.to_vec(); let mut n = 0; x.retain(|m| { n += 1; *m > n }); x.len() }";
    let model = strict(source).unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("← (u8 (n + 1))"), "{model}");
    assert!(model.contains("continue"), "{model}");
    let early = "fn f(mut v: Vec<u8>) -> bool { let mut g = 0u8; v.retain(|&a| { if a == 7 { return true; } g += 1; a > g }); g > 3 }";
    let model = strict(early).unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("for _ in [()] do"), "{model}");
}

#[test]
fn unknown_code_changes_a_value_through_a_local_reference() {
    let held = "struct S { a: u8, b: Vec<u8> }\n";
    for (source, written) in [
        (
            "fn f(n: u8) -> u8 { let mut a = n; let r = &mut a; other::go(r); a }",
            "a := r",
        ),
        (
            "fn f(n: u8) -> u8 { let mut a = n; let r = &mut a; let s = &mut *r; other::go(s); *r += 1; a }",
            "r := s",
        ),
        (
            "fn f(v: &mut Vec<u8>) { let r = &mut v[0]; other::go(r); }",
            "v := (List.set v ",
        ),
        (
            "fn f(s: &mut S) -> usize { let r = &mut s.b; r.weird(); s.b.len() }",
            "s := { s with b := r }",
        ),
        (
            "fn f(n: u8) -> u8 { let mut a = n; let r = &mut a; asm!(\"{}\", in(reg) r); a }",
            "a := r",
        ),
    ] {
        let source = format!("{held}{source}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(written), "{source}\n{model}");
    }
}

#[test]
fn a_local_reference_that_outside_code_keeps_leaves_its_value_unknown() {
    for source in [
        "fn f(n: u8) -> u8 { let mut a = n; let r = &mut a; let g = other::go(r); other::stop(g); a }",
        "fn f(n: u8) -> u8 { let mut a = n; let r = &mut a; let s = &mut *r; let g = other::go(s); other::stop(g); a }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(
            model.contains("f::a with each change through a reference"),
            "{model}"
        );
    }
}

#[test]
fn a_function_with_a_path_is_a_value() {
    let head = "struct P { n: u8 } impl P { fn new(n: u8) -> Self { Self { n } } fn get(&self) -> u8 { self.n } }\nmod m { pub fn one(n: u8) -> u8 { n / 2 } }\nfn half<T: Into<u8>>(t: T) -> u8 { let k: u8 = t.into(); k / 2 }\n";
    for source in [
        "fn f(o: Option<u8>) -> Option<P> { o.map(P::new) }",
        "fn f(o: &[P]) -> Vec<u8> { o.iter().map(P::get).collect() }",
        "fn f(o: Option<u8>) -> Option<u8> { o.map(m::one) }",
        "fn f(o: Option<u8>) -> Option<u8> { o.map(half::<u8>) }",
        "fn f(o: Option<[u8; 2]>) -> Option<u16> { o.map(u16::from_be_bytes) }",
        "fn f(n: u8) -> u8 { half::<u8>(n) }",
        "fn f(a: u8, b: u8) -> u8 { u8::max(a, b) }",
        "fn f(a: u8, b: u8) -> std::cmp::Ordering { u8::cmp(&a, &b) }",
        "fn f(a: u8) -> u8 { let mut a = a; let mut b = 2; let r = &mut a; let s = &mut b; std::mem::swap(r, s); a }",
        "fn f(a: u8) -> u8 { let r = &mut (a / 2); *r += 1; *r }",
    ] {
        let source = format!("{head}{source}");
        strict_of(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
    }
}

#[test]
fn constants_and_functions_of_outside_types_are_questions() {
    for source in [
        "fn f() -> f32 { f32::MAX }",
        "fn f(x: f64) -> bool { x > f64::EPSILON && x != f64::MIN }",
        "fn f(t: other::T) -> bool { t < other::T::MAX }",
        "fn f(d: &[u8]) -> Option<u16> { u16::parse(d) }",
        "fn f(n: u8) -> f64 { let mut c = 0f64; for i in 0..n { c += 255f64 / 2f64; } c }",
        "fn f(p: other::Pool) -> other::R { p.many(1.., 0..) }",
        "fn f(a: &other::G) -> other::P { (a.x(), a.y()).into() }",
        "fn f(p: &other::W) -> u8 { extern \"C\" { fn go(p: &other::W) -> u8; } unsafe { go(p) } }",
        "struct P { x: f32 } impl std::ops::MulAssign<f32> for P { fn mul_assign(&mut self, s: f32) { self.x *= s; } } impl P { fn g(mut self, s: f32) -> P { self *= s; self } } fn f(p: P) -> P { p.g(2.0) }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
    }
}

#[test]
fn the_drop_of_a_value_with_a_pointer_is_an_unknown_step() {
    let types = "struct G { p: *mut u8 }\nimpl Drop for G { fn drop(&mut self) { unsafe { *self.p = 0; } } }\nimpl G { fn new(n: &mut u8) -> G { G { p: n as *mut u8 } } const fn none() -> G { G { p: std::ptr::null_mut() } } fn clear(&mut self) { *self = EMPTY; } }\nconst EMPTY: G = G::none();\nfn hold(a: &mut u8) { let g = G::new(a); }\nfn end(g: G) {}\n";
    for (function, held) in [
        (
            "fn f(n: u8) -> u8 { let mut a = n; { let g = G::new(&mut a); } a }",
            "f::a with each change",
        ),
        (
            "fn f(n: u8) -> u8 { let mut a = n; hold(&mut a); a }",
            "hold::a with each change",
        ),
        (
            "fn f(n: u8) -> u8 { let mut a = n; let g = G::new(&mut a); end(g); a }",
            "f::a with each change",
        ),
        ("fn f(g: &mut G) { g.clear(); }", "G::drop with the code"),
    ] {
        let source = format!("{types}{function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains(held), "{function}\n{model}");
        assert!(strict(&source).is_err(), "{function}");
    }
}

#[test]
fn a_macro_can_wrap_whole_declarations() {
    let head = "struct E { r: u8 }\nmacro_rules! cfg_net { ($($item:item)*) => { $( #[cfg(unix)] #[cfg_attr(docsrs, doc(cfg(unix)))] $item )* } }\nmacro_rules! made { ($(#[$meta:meta])* $v:vis struct $n:ident;) => { $(#[$meta])* $v struct $n { r: u8 } } }\nmade! { #[derive(Clone, Copy)] pub struct M; }\n";
    for call in [
        "cfg_net!(\n    use other::W;\n    impl E {\n        pub(crate) fn f(&self, r: u8) -> u8 {\n            self.r / r\n        }\n    }\n);",
        "cfg_net! {\n    const K: [u8; 2] = [1, 2];\n    fn f(e: E, r: u8) -> u8 {\n        // half\n\n        e.r / r + K[0]\n    }\n}",
        "cfg_net! {\n    fn f(e: M, r: u8) -> u8 {\n\n\n        let k = e;\n        e.r / r + k.r\n    }\n}",
    ] {
        let source = format!("{head}{call}");
        strict(&source).unwrap_or_else(|why| panic!("{call}\n{why}"));
    }
    let gap = format!(
        "{head}cfg_net! {{\n    fn f(v: &mut Vec<u8>) {{\n        let n = 1;\n        mine!(v);\n    }}\n}}"
    );
    let model = open(&gap, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("line 8` with the code at 8:"), "{model}");
}

#[test]
fn a_variable_of_the_whole_program_is_read_and_written_by_unknown_steps() {
    let head = "static mut P: u8 = 0;\n";
    let source = format!("{head}fn f(k: u8) -> u8 {{ unsafe {{ P = k; P += 1; P }} }}");
    let model = open(&source, "f").unwrap_or_else(|why| panic!("{why}"));
    let steps = [
        "(set_P outside' k)",
        "← (update_P outside' 1)",
        "(P outside')",
    ];
    let places: Vec<usize> = steps
        .iter()
        .map(|step| {
            model
                .find(step)
                .unwrap_or_else(|| panic!("{step}\n{model}"))
        })
        .collect();
    assert!(places.is_sorted(), "{model}");
    assert_eq!(
        model.matches("outside' := (Lang.afterCall").count(),
        3,
        "{model}"
    );
    let inside = "fn f(k: u8) -> u8 { static mut H: u8 = 0; unsafe { H -= k; H } }";
    let model = open(inside, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("with the code at"), "{model}");
    let own = format!("{head}fn f(k: u8) -> u8 {{ let mut P = 1; P += k; P }}");
    strict(&own).unwrap_or_else(|why| panic!("{why}"));
}

#[test]
fn a_default_value_of_an_outside_type_is_a_question() {
    for source in [
        "fn f() -> other::T { Default::default() }",
        "fn f(m: &mut other::M) { m.set(Default::default()); }",
        "fn f(x: other::T) -> other::T { let y: other::T = x.a().unwrap_or(Default::default()); y }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
        assert!(model.contains("default outside')"), "{source}\n{model}");
    }
}

#[test]
fn the_place_of_an_answer_tells_which_function_of_a_trait_runs() {
    let head = "trait Tr { fn mk(n: u8) -> Self where Self: Sized; fn fr(n: u8) -> Result<Self, u8> where Self: Sized; fn up(&mut self, k: u8); }\nstruct A { n: u8 }\nstruct B { n: u8 }\nstruct W { a: A, b: B }\nimpl Tr for A { fn mk(n: u8) -> A { A { n: n / 2 } } fn fr(n: u8) -> Result<A, u8> { Err(n) } fn up(&mut self, k: u8) { self.n = k; } }\nimpl Tr for B { fn mk(n: u8) -> B { B { n } } fn fr(n: u8) -> Result<B, u8> { Ok(B { n }) } fn up(&mut self, k: u8) { self.n = k / 2; } }\n";
    for (source, wanted) in [
        ("fn f(n: u8) -> A { Tr::mk(n) }", vec!["← A_mk"]),
        (
            "fn f(n: u8) -> u8 { let k: B = Tr::mk(n); k.n }",
            vec!["← B_mk"],
        ),
        (
            "fn f(n: u8) -> Option<W> { Some(W { a: Tr::mk(n), b: Tr::mk(3) }) }",
            vec!["← A_mk (n)", "← B_mk (3)"],
        ),
        (
            "fn f(n: u8) -> Result<W, u8> { let a: A = Tr::fr(n)?; Ok(W { a, b: Tr::fr(n)? }) }",
            vec!["← A_fr", "← B_fr"],
        ),
        (
            "fn f(mut n: B) -> B { Tr::up(&mut n, 3); n }",
            vec!["← B_up"],
        ),
    ] {
        let source = format!("{head}{source}");
        let model = strict_of(&source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        for wanted in wanted {
            assert!(model.contains(wanted), "{wanted}\n{model}");
        }
    }
}

#[test]
fn a_list_split_in_two_gives_a_slice_for_each_part() {
    for (source, wanted) in [
        (
            "fn f(v: &mut [u8], n: usize) { let (a, b) = v.split_at_mut(n); a[0] = b[1]; b[0] = a[1]; }",
            vec!["(Lang.putBack v 0 a)", "(Lang.putBack v a_cut b)"],
        ),
        (
            "struct S { v: Vec<u8> }\nfn f(s: &mut S) { let (_, b) = s.v.split_at_mut(2); b.fill(1); }",
            vec!["(Lang.putBack s.v b_cut b)"],
        ),
        (
            "fn f(v: &mut [u8]) { for c in v.chunks_exact_mut(4) { let (a, b) = c.split_at_mut(2); a.copy_from_slice(b); } }",
            vec!["(Lang.putBack "],
        ),
        (
            "fn f(v: &mut [u8]) { let (a, b) = v.split_at_mut(2); for (x, y) in a.iter_mut().zip(b.iter()) { *x = *y; } }",
            vec!["(Lang.putBack v 0 a)"],
        ),
        (
            "fn f(x: &[u8]) -> Vec<u8> { let mut x = x.to_vec(); let (a, b) = x.split_at_mut(1); a[0] = b[0]; x }",
            vec!["x'1 := (Lang.putBack x'1 0 a)"],
        ),
        (
            "fn f(v: &mut Vec<u8>) { for (i, c) in v[1..].chunks_mut(3).enumerate() { c[0] = i as u8; } }",
            vec!["(Lang.putBack v 1 c_list)"],
        ),
        (
            "fn f(v: &mut [u8]) { let k = &mut v[1..]; for x in k { *x = 1; } }",
            vec!["(Lang.putBack v 1 k)"],
        ),
    ] {
        let model = strict_of(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        for wanted in wanted {
            assert!(model.contains(wanted), "{wanted}\n{model}");
        }
    }
}

#[test]
fn a_closure_that_runs_in_place_hides_no_name_of_the_function_around() {
    for source in [
        "fn h<F: Fn(u8) -> u8>(d: F, c: u8) -> u8 { let k = d(c / 2); k / 2 + c / 7 }\nfn f(c: u8) -> u8 { h(|c| other::q(c), c) }",
        "fn h(d: fn(a: u8, c: u8) -> u8, c: u8) -> u8 { let k = c / 2; d(k, k) / 2 + c / 7 }\nfn f(c: u8) -> u8 { h(|a, c| other::q(a, c), c) }",
        "fn h<F: Fn(u8) -> u8>(d: F, c: u8) -> u8 { let k = d(c / 2); k / 2 + c / 7 }\nfn f(c: u8) -> u8 { h(|x| { let c = x / 3; other::q(c) }, c) }",
    ] {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        let body = model.split("\ndef h").nth(1).expect("the function h");
        let body = body.split("\n\n").next().unwrap_or(body);
        let made = body.matches("let c : Int :=").count();
        assert_eq!(made, 1, "{source}\n{body}");
        assert!(body.contains("(Int.tdiv c 7)"), "{source}\n{body}");
    }
}

#[test]
fn a_closure_with_values_around_it_and_an_unknown_call_goes_to_an_own_function() {
    let source = "fn two<F: Fn(u8) -> u8, G: Fn(u8) -> bool>(d: F, v: &mut Vec<u8>, g: G) { for k in v.iter_mut() { if g(*k) { *k = d(*k); } } }\nfn f(v: &mut Vec<u8>, e: u8, w: u8, s: &other::S) { two(|x| s.at(x) + e, v, |y| y > w && s.is(y)) }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(!model.contains("with the code at"), "{model}");
    let call = model.lines().find(|line| line.contains("← two"));
    let call = call.unwrap_or_else(|| panic!("{model}"));
    assert!(call.ends_with("(v, s, e, s, w, outside')"), "{call}");
}

#[test]
fn a_range_in_a_variable_names_a_part_of_a_list_that_the_code_changes() {
    let cases = [
        "fn f(v: &mut Vec<u8>, r: std::ops::Range<usize>, n: u8) { let part = &mut v[r]; part[0] = n; }",
        "fn f(v: &mut Vec<u8>, r: std::ops::Range<usize>, n: u8) { set(&mut v[r], n); }\nfn set(k: &mut [u8], n: u8) { k[0] = n; }",
        "fn f(v: &mut Vec<u8>, r: std::ops::Range<usize>, n: u8) { let part = &mut v[r.clone()]; set(part, n); }\nfn set(k: &mut [u8], n: u8) { k[0] = n; }",
    ];
    for source in cases {
        let model = strict(source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(
            model.contains("(Lang.putBack v r.start "),
            "{source}\n{model}"
        );
    }
}

#[test]
fn a_part_of_a_buffer_that_code_only_reads_can_go_to_outside_code() {
    let cases = [
        "fn f(b: &mut [u8]) -> Option<&str> { let s = b.get(..3)?; std::str::from_utf8(s).ok() }",
        "fn f(b: &mut [u8]) -> Option<&str> { let n = hidden(b); let s = b.get(..n)?; std::str::from_utf8(s).ok() }",
        "fn f(b: &mut [u8]) -> usize { let s = b.first(); let n = hidden(s); b[0] = 1; n }",
    ];
    for source in cases {
        let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(!model.contains("with the code at"), "{source}\n{model}");
    }
    let source =
        "fn f(b: &mut [u8]) -> Option<u8> { let s = b.get_mut(0)?; hidden(s); Some(b[0]) }";
    let model = open(source, "f").unwrap_or_else(|why| panic!("{source}\n{why}"));
    assert!(model.contains("b := (List.set b "), "{model}");
}

#[test]
fn a_word_that_lean_keeps_for_itself_names_no_outside_value() {
    let source = "use other::decode;\nenum Type { Ptr(Box<Type>), Many(std::collections::HashMap<String, Type>) }\nimpl Type { fn is_p(&self) -> bool { hidden(self) } }\nfn f(t: &Type) -> bool { t.is_p() }\nfn d<const W: bool>(n: u8) -> u8 { decode::run::<true, W>(n, false) }\nfn g(n: u8) -> u8 { d::<true>(n) + d::<false>(n) }";
    for name in ["f", "g"] {
        let model = open(source, name).unwrap_or_else(|why| panic!("{why}"));
        for word in ["Type", "true", "false"] {
            for kind in ["structure", "opaque"] {
                let line = format!("{kind} {word} ");
                assert!(!model.contains(&line), "{line}\n{model}");
            }
        }
    }
}

#[test]
fn a_result_of_one_type_that_lends_a_place_leaves_the_file_readable() {
    let head = "type Result<T> = std::result::Result<T, u8>;\nstruct S { v: Vec<u8> }\n";
    let lent = "impl S { fn at(&mut self, k: usize) -> Result<&mut u8> { if k > 3 { return Err(1); } Ok(&mut self.v[k]) } }\n";
    for function in [
        "fn f(n: u8) -> u8 { n }",
        "fn f(s: &mut S) -> Result<()> { let k = s.at(1)?; *k = 2; Ok(()) }",
        "fn f(s: &mut S) { if let Ok(k) = s.at(1) { *k = 2; } }",
    ] {
        let source = format!("{head}{lent}{function}");
        strict(&source).unwrap_or_else(|why| panic!("{function}\n{why}"));
    }
}

#[test]
fn a_change_through_the_own_index_or_the_own_deref_of_a_type_goes_into_the_value() {
    let head = "struct S { n: u8, v: Vec<u8> }\nimpl std::ops::DerefMut for S { fn deref_mut(&mut self) -> &mut Vec<u8> { self.n = 9; &mut self.v } }\nimpl std::ops::Deref for S { type Target = Vec<u8>; fn deref(&self) -> &Vec<u8> { &self.v } }\nstruct T { v: Vec<u8> }\nimpl std::ops::IndexMut<usize> for T { fn index_mut(&mut self, i: usize) -> &mut u8 { &mut self.v[i] } }\nimpl std::ops::Index<usize> for T { type Output = u8; fn index(&self, i: usize) -> &u8 { &self.v[i] } }\n";
    let cases = [
        ("fn f(s: &mut S) { s.push(3); }", "S_deref_mut_puts_ ("),
        ("fn f(s: &mut S) { s[0] = 3; }", "S_deref_mut_puts_ ("),
        ("fn f(t: &mut T) { t[1] = 4; }", "T_index_mut_puts_ ("),
        ("fn f(t: &mut T) { t[1] += 4; }", "T_index_mut_puts_ ("),
        (
            "fn f(t: &mut T) { set(&mut t[2]); }\nfn set(k: &mut u8) { *k = 2; }",
            "T_index_mut_puts_ (",
        ),
        (
            "fn f(s: &mut S, x: &u8) -> u64 { s.push(3); *x as u64 }",
            "S_deref_mut_puts_ (",
        ),
    ];
    for (function, held) in cases {
        let source = format!("{head}{function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains(held), "{function}\n{model}");
        assert!(!model.contains("outside'"), "{function}\n{model}");
    }
    let source = format!("{head}fn f(s: &S) -> Vec<u8> {{ (**s).clone() }}");
    let model = open(&source, "f").unwrap_or_else(|why| panic!("{why}"));
    assert!(model.contains("outside'"), "{model}");
}

#[test]
fn an_inner_variable_with_the_name_of_a_changed_one_hides_no_change() {
    let head = "use other::halves;\nstruct P { d: u8, e: u8 }\n";
    for function in [
        "fn f(d: &mut [u8], n: usize) { let y = halves(d, n); for d in y.chunks_exact_mut(n) { d[0] = 1; } }",
        "fn f(d: &mut Vec<u8>) { let c = d.clone(); for d in c.iter() { let p = P { d: *d, e: 1 }; hid(p.d); } d.push(1); }",
        "fn f(d: &mut [u8], n: usize) { let y = halves(d, n); if let Some(d) = y.first_mut() { *d = 1; } }",
        "fn f(d: &mut [u8], d_in_3: usize) { let y = halves(d, d_in_3); for d in y { hid(d); } }",
    ] {
        let source = format!("{head}{function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(!model.contains("with the code at"), "{function}\n{model}");
        assert!(model.contains("  d := "), "{function}\n{model}");
    }
}

#[test]
fn a_range_can_end_in_a_reference_and_a_tuple_can_lend_each_part() {
    let cases = [
        (
            "fn f(n: &u8) -> u8 { let mut t = 0u8; for i in 0..*n { t ^= i; } t }",
            "Lang.range 0 n",
        ),
        (
            "fn f(v: &[u8], n: &usize) -> u8 { let mut t = 0u8; for i in 1..*n - 1 { t ^= v[i]; } t }",
            "Lang.range 1 v'",
        ),
        (
            "fn f(v: &[u8], n: &usize) -> usize { v[..*n].len() }",
            "Lang.cut v 0 n",
        ),
        (
            "fn f(p: &mut (u8, u8)) { let (a, b) = (&mut p.0, &mut p.1); *a = 1; *b = 2; }",
            "p := (p.1, (b))",
        ),
        (
            "fn f(a: &mut u8, b: &mut u8) { let (x, y) = (b, a); *x = 1; *y = 2; }",
            "b := x",
        ),
    ];
    for (source, held) in cases {
        let model = strict(source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        assert!(model.contains(held), "{source}\n{model}");
    }
}

#[test]
fn a_closure_that_changes_a_value_can_answer_early() {
    let own = "struct J { q: Vec<u8>, s: u8 }\nfn h<F>(d: &mut J, c: u8, f: F) -> Result<u8, u8> where F: FnOnce(&mut J, u8) -> Result<u8, u8> { let r = f(d, c); d.s = 1; r }\n";
    let cases = [
        (
            "fn h(f: impl Fn(&mut u8), n: &mut u8) { f(n); }\nfn f(n: u8) -> u8 { let mut k = n; h(|i| { if *i > 3 { return; } *i += 1; }, &mut k); k }".to_string(),
            vec![":= some (())\n      break", "return n"],
        ),
        (
            "fn f(n: u8) -> u8 { let mut s = 0; let mut g = |x: u8| { if x > 3 { return 1; } s += x; 2 }; g(n) + g(2) }".to_string(),
            vec![":= some (1)\n      break", ":= some (2)\n    break"],
        ),
        (
            format!("{own}fn f(j: &mut J, o: Option<u8>) -> Result<u8, u8> {{ h(j, 3, |k, c| {{ let x = o.ok_or(2u8)?; k.q.push(x); Ok(c) }}) }}"),
            vec!["(Lang.isBad ", ":= some ((Lang.Result.error "],
        ),
        (
            format!("{own}fn f(j: &mut J, v: &[u8]) -> Result<u8, u8> {{ h(j, 3, |k, c| {{ for x in v {{ if *x > 7 {{ return Err(*x); }} k.q.push(c); }} Ok(c) }}) }}"),
            vec!["if (Option.isSome v'"],
        ),
    ];
    for (source, held) in cases {
        let model = strict(&source).unwrap_or_else(|why| panic!("{source}\n{why}"));
        for held in held {
            assert!(model.contains(held), "{source}\n{held}\n{model}");
        }
    }
}

#[test]
fn a_function_gives_back_what_the_closure_of_its_caller_changes() {
    let own = "struct J { q: Vec<u8>, s: u8 }\nfn each<F>(v: &[u8], mut f: F) -> usize where F: FnMut(u8) { for r in v { f(*r); } v.len() }\nfn outer<F: FnMut(u8)>(v: &[u8], f: F) -> usize { each(v, f) + 1 }\nfn rows<F>(v: &mut [u8], mut f: F) where F: FnMut(&mut [u8]) { for r in v.chunks_mut(2) { f(r); } }\n";
    for (function, held) in [
        (
            "fn f(v: &[u8]) -> Vec<u8> { let mut o = vec![]; each(v, |k| o.push(k)); o }",
            "o := v'",
        ),
        (
            "fn f(v: &[u8]) -> u8 { let mut n = 0; outer(v, |k| { if k > 3 { return; } n ^= k; }); n }",
            "n := v'",
        ),
        (
            "fn f(v: &mut [u8]) -> u8 { let mut n = 0; rows(v, |k| { n ^= 1; k[0] = n; }); n }",
            "n := v'",
        ),
        (
            "fn f(j: &mut J, v: &[u8]) { each(v, |k| { if k > 2 { j.q.push(k); } j.s = 1; }); }",
            "j := v'",
        ),
        (
            "fn f(v: &[u8]) -> u8 { let mut n = 0; let mut g = |k: u8| n ^= k; each(v, &mut g); g(1); n }",
            "n := v'",
        ),
        (
            "fn f(j: &mut J) { let g = |k: &mut Vec<u8>, n: u8| k.push(n); g(&mut j.q, 1); }",
            "j := { j with q := v'",
        ),
        (
            "fn f(v: &mut [u8]) { let g = |k: &mut [u8]| { k[0] = 1; }; g(&mut v[1..]); }",
            "v := (Lang.putBack v 1 ",
        ),
    ] {
        let source = format!("{own}{function}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains(held), "{function}\n{model}");
    }
    let refused = refusal(
        "a.rs",
        &format!("{own}fn f(v: &[u8]) -> u8 {{ let mut n = 0u8; each(v, move |k| n ^= k); n }}"),
        "f",
    );
    assert!(
        refused.contains("changes a variable of the function around it"),
        "{refused}"
    );
}

#[test]
fn a_function_that_a_condition_chooses_runs_after_the_condition() {
    let own = "fn x(a: u8) -> u8 { a / 2 }\nfn y(a: u8) -> u8 { a / 3 }\n";
    for (function, held) in [
        (
            "fn f(a: bool, n: u8) -> u8 { let g = if a { x } else { y }; g(n) }",
            "let g_chosen : Int := v'",
        ),
        (
            "fn f(a: u8, n: u8) -> u8 { let g: fn(u8) -> u8 = match a { 1 => x, 2 => return 3, _ => y }; g(n) / 2 + g(1) }",
            "return 3",
        ),
        (
            "fn f(a: u8, n: u8) -> u8 { (if a > 1 { x } else { y })(n) }",
            "_chosen : Int := v'",
        ),
        (
            "fn f(v: &mut Vec<u8>) -> Result<u8, u8> { let r = (|| { if v.len() > 3 { return Err(1); } v.push(1); Ok(2) })(); r }",
            ":= some ((Lang.Result.error 1))",
        ),
    ] {
        let source = format!("{own}{function}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains(held), "{function}\n{model}");
    }
}

#[test]
fn a_generic_trait_gives_methods_to_the_types_of_the_library() {
    let own = "trait R<T> { fn read_all(self, m: &'static str) -> Result<T, u8>; }\nimpl<T> R<T> for Option<T> { fn read_all(self, m: &'static str) -> Result<T, u8> { self.ok_or(1) } }\nimpl<T> R<T> for Result<T, ()> { fn read_all(self, m: &'static str) -> Result<T, u8> { self.map_err(|_| 2) } }\n";
    for (function, held) in [
        (
            "fn f(o: Option<u16>) -> Result<u16, u8> { let y = o.read_all(\"a\")?; Ok(y / 2) }",
            "Lang.orBad self 1",
        ),
        (
            "fn f(o: Result<u16, ()>) -> Result<u16, u8> { o.read_all(\"a\") }",
            "Lang.mappedBad self",
        ),
        (
            "fn f(n: i8) -> String { format!(\"{n:x}\") }",
            "(Lang.inBase 16 false (n % 2 ^ 8))",
        ),
        (
            "fn f(n: usize) -> bool { u8::try_from(n) == Ok(3) }",
            "((Lang.fitting 0 255 n) == (Lang.Result.ok 3))",
        ),
    ] {
        let source = format!("{own}{function}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains(held), "{function}\n{model}");
    }
}

#[test]
fn outside_code_in_a_passed_closure_changes_what_the_caller_lends() {
    let own = "fn pool<R>(f: impl FnOnce(u8) -> R) -> R { let r = f(3); r }\n";
    for (function, held) in [
        (
            "fn f(v: &mut Vec<u8>) -> u8 { pool(|p| { other::go(p, v) }) }",
            "held'0'0 := v'3.2",
        ),
        (
            "fn f(v: &mut Vec<u8>) -> u8 { pool(|p| { other::go(p, v); v.push(p); 1 }) }",
            "held'0'0 := v'3.2",
        ),
        (
            "fn f() -> u8 { let mut v = vec![1u8]; pool(|p| { other::go(p, &mut v); 1 }); v[0] }",
            "held'0'0 := v'",
        ),
        (
            "fn f(v: &mut Vec<u8>) { let g = |p: u8| { other::go(p, v); }; g(1); g(2); }",
            "v := v'",
        ),
    ] {
        let source = format!("{own}{function}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(!model.contains("with the code at"), "{function}\n{model}");
        assert!(model.contains(held), "{function}\n{model}");
    }
}

#[test]
fn an_import_in_an_inner_block_names_what_it_names_there() {
    let own = "mod m { pub const K: u8 = 3; pub fn helper(n: u8) -> u8 { n / 3 } pub fn other(n: u8) -> u8 { n / 7 } pub fn only(n: u8) -> u8 { n } }\nfn helper(n: u8) -> u8 { n / 2 }\nfn other(n: u8) -> u8 { n / 5 }\nconst K: u8 = 5;\n";
    for (function, held) in [
        (
            "fn f(n: u8) -> u8 { use m::helper; helper(n) }",
            "Int.tdiv n 3",
        ),
        (
            "fn f(n: u8) -> u8 { if n > 100 { use m::helper; helper(n) } else { helper(n) } }",
            "Int.tdiv n 3",
        ),
        (
            "fn f(n: u8) -> u8 { let a = { use m::{only, K}; only(n) / K }; a / 2 + n / K / 2 }",
            "only (n)",
        ),
    ] {
        let model = in_crate(&[("k", &format!("{own}{function}"))], "f");
        let model = model.unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains(held), "{function}\n{model}");
    }
    let shared = "fn f(n: u8) -> u8 { let a = { use m::*; only(n) }; a / K }";
    let refused = in_crate(&[("k", &format!("{own}{shared}"))], "f").expect_err(shared);
    assert!(
        refused.to_string().contains("in an inner block"),
        "{refused}"
    );
}

#[test]
fn a_parameter_can_be_a_pattern_that_changes() {
    let own = "struct P { x: u8, y: u8 }\ntype C = (u8, u8);\n";
    for function in [
        "fn f((mut x, y): C) -> u8 { x /= 2; x + y }",
        "fn f(P { mut x, y }: P) -> u8 { x /= 2; x + y }",
        "fn f(p: P) -> u8 { let P { mut x, y } = p; x /= 2; x + y }",
        "fn f(n: u8) -> u8 { let mut t = 0; let mut h = |(a, b): C| { t += a / 4 + b; }; h((n, 3)); h((n, 9)); t }",
    ] {
        if let Err(why) = strict(&format!("{own}{function}")) {
            panic!("{function}\n{why}");
        }
    }
}

#[test]
fn an_answer_can_name_its_types() {
    for (function, held) in [
        (
            "fn f(n: u8) -> Result<u8, u8> { let r = Ok::<u8, u8>(n); r }",
            "Lang.Result.ok n",
        ),
        (
            "fn f(n: u8) -> u8 { let r = Err::<u8, _>(n); match r { Ok(a) => a, Err(b) => b / 2 } }",
            "Lang.Result.error n",
        ),
        (
            "fn f(n: u8) -> bool { let r = Some::<u8>(n); r.is_some() }",
            "some n",
        ),
    ] {
        let model = strict(function).unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains(held), "{function}\n{model}");
    }
}

#[test]
fn a_type_with_an_own_function_of_the_same_name_does_not_stand_in() {
    let own = "struct A(u8);\nimpl A { fn mix(&self, k: u8) -> u8 { self.0 / 9 + k } }\nstruct B(u8);\ntrait M { fn mix(&self, k: u8) -> u8; }\nimpl M for A { fn mix(&self, k: u8) -> u8 { self.0 / 2 + k } }\nimpl M for B { fn mix(&self, k: u8) -> u8 { self.0 / 3 + k } }\n";
    for (function, held) in [
        ("fn f<T: M>(t: T) -> u8 { t.mix(1) }", "T = B"),
        (
            "impl A { fn f<T: M>(&self, t: T) -> u8 { self.mix(1) } }",
            "T = A",
        ),
        ("fn f<T: M>(a: &A, t: T) -> u8 { a.mix(1) }", "T = A"),
    ] {
        let model = in_crate(&[("k", &format!("{own}{function}"))], "f");
        let model = model.unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(model.contains(held), "{function}\n{model}");
        assert!(!model.contains("with the code at"), "{function}\n{model}");
    }
}

#[test]
fn a_call_means_the_function_of_a_trait_where_rust_takes_that_one() {
    let own = "struct A(u8);\nimpl A { fn mix(&self, k: u8) -> u8 { self.0 / 9 + k } fn by(&mut self) -> u8 { 1 } }\ntrait M { fn mix(&self, k: u8) -> u8; fn by(&self) -> u8 { 2 } fn go(&self) -> u8 { self.mix(3) } }\nimpl M for A { fn mix(&self, k: u8) -> u8 { self.0 / 2 + k } }\n";
    let of = |function: &str| in_crate(&[("k", &format!("{own}{function}"))], "f");
    let model = of("fn f(a: A) -> u8 { a.mix(1) }").expect("a model");
    assert!(model.contains("Int.tdiv self.x0 9"), "{model}");
    for function in [
        "fn f(a: A) -> u8 { a.go() }",
        "fn f(mut a: A) -> u8 { a.by() }",
    ] {
        let refused = of(function).expect_err(function);
        assert!(
            refused.to_string().contains("one plain function"),
            "{refused}"
        );
    }
}

#[test]
fn two_types_of_one_name_have_names_of_their_own_in_the_model() {
    let own = "pub mod a { pub enum Error { Low, High(u8) } pub fn go(n: u8) -> Error { if n > 3 { Error::High(n) } else { Error::Low } } }\npub mod b { pub struct Error { pub n: u8 } impl Error { pub fn half(&self) -> u8 { self.n / 2 } } }\n";
    for function in [
        "use a::Error;\nfn f(n: u8) -> u8 { let e = b::Error { n }; match a::go(n) { Error::High(k) => k / 2, Error::Low => e.half() } }",
        "fn f(n: u8) -> u8 { use b::Error; let e = Error { n }; match a::go(n) { a::Error::High(k) => k / 2, _ => e.half() } }",
        "use b::*;\nfn f(n: u8) -> u8 { let e = Error { n }; match a::go(n) { a::Error::High(k) => k / 2, _ => e.half() } }",
        "use b::{self, Error as Own};\nfn f(n: u8) -> u8 { let e = Own { n }; let g = b::Error { n }; match a::go(n) { a::Error::High(k) => k / 2 + g.n / 2, _ => e.half() } }",
    ] {
        let model = in_crate(&[("k", &format!("{own}{function}"))], "f");
        let model = model.unwrap_or_else(|why| panic!("{function}\n{why}"));
        let types = ["\nstructure Error", "\ninductive Error"].map(|ty| model.matches(ty).count());
        assert_eq!(types, [1, 1], "{function}\n{model}");
        assert!(model.contains("Error_2"), "{function}\n{model}");
    }
}

#[test]
fn a_loop_ends_only_through_a_jump_that_leaves_it() {
    for body in [
        "loop { 'x: loop { if n > 5 { break 'x; } if v[n] == 3 { return Ok(4); } n += 1; } n += 1; }",
        "loop { for x in v { if *x > 5 { break; } if v[n] == 3 { return Ok(4); } n += 1; } return Err(3); }",
        "'t: loop { for x in v { if *x > 5 { continue 't; } n += 1; } return Err(3); }",
        "'t: loop { loop { if n > 5 { break 't; } n += 1; } } Ok(3)",
    ] {
        let source = format!("fn f(v: &[u8]) -> Result<u8, u8> {{ let mut n = 0usize; {body} }}");
        if let Err(why) = strict(&source) {
            panic!("{body}\n{why}");
        }
    }
    let ends = "fn f(v: &[u8]) -> u8 { let mut n = 0usize; loop { if n > 5 { break; } n += 1; } }";
    assert!(strict(ends).is_err());
}

#[test]
fn a_new_value_can_be_lent_where_it_is_made() {
    let own = "fn mk(n: u8) -> Vec<u8> { vec![n; 3] }\nfn go(v: &mut Vec<u8>) { v.push(3); }\n";
    for function in [
        "fn f(n: u8) -> usize { let v = &mut Vec::new(); v.push(n); v.len() }",
        "fn f(n: u8) -> usize { let v: &mut Vec<u8> = &mut mk(n); go(v); v.len() }",
        "fn f(n: u8) -> usize { let mut v = &mut vec![n]; v.push(n); v.len() }",
    ] {
        if let Err(why) = strict(&format!("{own}{function}")) {
            panic!("{function}\n{why}");
        }
    }
    let pinned = "use std::pin::pin;\nfn f() -> usize { let g = pin!(other::go()); g.len() }";
    let model = open(pinned, "f").expect("a model");
    assert!(!model.contains("with the code at"), "{model}");
}

#[test]
fn a_number_is_read_in_the_base_that_the_code_names() {
    let model = strict("fn f(s: &str) -> Option<i8> { i8::from_str_radix(s, 16).ok() }");
    let model = model.expect("a model");
    assert!(model.contains("(Lang.parsedIn (-128) 127 16 s)"), "{model}");
    let base = "fn f(s: &str, b: u32) -> Option<i8> { i8::from_str_radix(s, b).ok() }";
    assert!(strict(base).is_err());
}

#[test]
fn a_name_carries_only_what_a_value_can_give_it() {
    for function in [
        "fn f(s: &str) -> usize { let mut state = s; fn g<'a>(state: &mut &'a str) -> &'a str { *state } other::go(state); state.len() }",
        "fn f(s: &mut Option<u8>, n: Option<u8>) -> Result<u8, u8> { let line = if let Some(line) = n { line } else { return match s.take() { Some(_) => Err(1), None => Ok(2) }; }; if let Some(l) = s.as_ref() { if other::ends(l, line) { return Ok(3); } } Ok(4) }",
    ] {
        let model = open(function, "f").unwrap_or_else(|why| panic!("{function}\n{why}"));
        assert!(!model.contains("with the code at"), "{function}\n{model}");
    }
}

#[test]
fn an_answer_that_ends_as_a_count_keeps_no_reference() {
    for body in [
        "let n = other::dec(b, &mut d).map_err(|e| 3u8)?.len(); d.push(1); Ok(n + d.len())",
        "let n = match b.len() { 3 => other::a(b, &mut d), _ => other::b(b, &mut d) }?.len(); d.truncate(n); Ok(d.len())",
        "let r = other::dec(b, &mut d); let n: usize = r.map_err(|e| 3u8)?; Ok(n)",
    ] {
        let source =
            format!("fn f(b: &[u8]) -> Result<usize, u8> {{ let mut d = vec![1u8]; {body} }}");
        let model = open(&source, "f").unwrap_or_else(|why| panic!("{body}\n{why}"));
        assert!(!model.contains("with the code at"), "{body}\n{model}");
    }
    let writes = "fn f(b: &[u8]) -> Result<usize, u8> { let mut d = 1u8; let n = other::dec(b, &mut d).map_err(|e| { *e = 4; 3u8 })?.len(); Ok(n + d as usize) }";
    let model = open(writes, "f").expect("a model");
    assert!(
        renewed(&model, "d") > 0 || model.contains("with the code at"),
        "{model}"
    );
}

#[test]
fn a_closure_in_a_chain_can_answer_early() {
    let own = "fn go(n: u8) -> Option<(u8, u8)> { if n > 3 { Some((n / 2, n)) } else { None } }\n";
    for body in [
        "let r = go(n).and_then(|(v, k)| { t = k; if v > 40 { return None; } Some(v) });",
        "let r = go(n).ok_or(3u8).map(|(v, k)| { if v > 90 { return 5u8; } t += v; v / 2 });",
        "let r: Option<u8> = go(n).and_then(|(v, k)| { let (a, b) = go(v)?; t += a; Some(b) });",
        "[n, 3].iter().for_each(|x| { if *x > 8 { return; } t += *x; });",
        "let r = [n, 3].iter().any(|i| { t += 1; if t > 3 { return true; } *i > 20 });",
        "let w: Vec<u8> = [n, 3].iter().map(|x| { if *x > 8 { return 1; } t += *x; t }).collect();",
    ] {
        let source = format!("{own}fn f(n: u8) -> u8 {{ let mut t = 0u8; {body} t }}");
        let model = strict(&source).unwrap_or_else(|why| panic!("{body}\n{why}"));
        assert!(model.contains("for _ in [()] do"), "{body}\n{model}");
    }
}

const IMPORTS: &str = "use std::{sync::{Arc, Mutex, atomic::{AtomicU8, Ordering}, mpsc}, thread};";

fn machine_of(body: &str) -> Result<String, String> {
    let source =
        format!("{IMPORTS}\nfn g(x: u8) -> u8 {{ x }}\nstruct S {{ m: Mutex<u8> }}\n{body}");
    let model = model_in(std::path::Path::new("a.rs"), &source, "f", None);
    let model = model.map_err(|why| why.to_string())?;
    if model.contains("inductive Action where") {
        return Ok(model);
    }
    let (_, why) = model
        .split_once("It is no state machine of its tasks: ")
        .ok_or(model.clone())?;
    Err(why.split(" -/").next().unwrap_or_default().to_string())
}

#[test]
fn a_function_that_starts_a_task_is_a_state_machine() {
    let source = "fn f() -> u8 { let m = Arc::new(Mutex::new(1u8)); let k = m.clone(); \
        let h = thread::spawn(move || { *k.lock().unwrap() += 1; }); h.join().unwrap(); \
        let r = *m.lock().unwrap(); r }";
    let model = machine_of(source).unwrap();
    for wanted in [
        "namespace F\n",
        "inductive Action where\n  | main\n  | task_1\n",
        "structure State where\n  tasks : Option Tasks\n",
        "def init : State := ⟨turn (none, 0)⟩",
        "| .task_1 => ⟨s.tasks.bind fun s => turn (some s, 1)⟩",
        "def no_task_panics (s : State) : Prop",
        "def no_deadlock (s : State) : Prop",
    ] {
        assert!(model.contains(wanted), "{wanted}\n{model}");
    }
    assert!(!model.contains("/-- code: "), "{model}");
}

#[test]
fn formal_says_why_a_function_that_starts_tasks_is_no_state_machine() {
    each_is_no_machine(&[
        (
            "fn f() -> u8 { let m = Arc::new(Mutex::new(1u8)); let k = m.clone(); let h = thread::spawn(move || {}); h.join().unwrap(); let x = if g(1) > 0 { let g = m.lock().unwrap(); g.rotate_left(1) } else { 3 }; x }",
            "formal needs the type of each value that `x` can get",
        ),
        (
            "fn f() -> u8 { let m = Arc::new(Mutex::new(1u8)); let k = m.clone(); let h = thread::spawn(move || { if g(1) > 1 { let g = k.lock().unwrap(); g.rotate_left(1) } else { 3 } }); let r = h.join().unwrap(); r }",
            "formal needs the type of what this task answers",
        ),
        (
            "fn f() -> u8 { let mut x = 1u8; thread::scope(move |s| { x += 1; s.spawn(|| {}); }); x }",
            "formal does not follow a `thread::scope` whose closure takes its values",
        ),
        (
            "fn f() -> u8 { let h = thread::spawn(|| -> u8 { 200 }); let r = h.join().unwrap(); r }",
            "formal needs the type in the code of the task",
        ),
        (
            "fn f() -> u8 { let mut hs = Vec::new(); let h = thread::spawn(|| {}); if g(1) > 5 { hs.push(h); } for h in hs { h.join().unwrap(); } 1 }",
            "formal cannot follow `hs.push(h)`",
        ),
        (
            "fn f() -> u8 { let (tx, rx) = mpsc::channel::<u8>(); let h = thread::spawn(move || { let (tx, back) = mpsc::channel::<u8>(); tx.send(4).unwrap(); let v = back.recv().unwrap(); v }); let r = h.join().unwrap(); r }",
            "formal needs another name for the inner `tx`",
        ),
        (
            "fn f() -> u8 { let (tx, rx) = mpsc::channel::<u8>(); tokio::spawn(async move { tx.send(1).unwrap(); }); let v = rx.recv().unwrap(); v }",
            "formal does not follow a wait that stops the thread of an async task",
        ),
        (
            "fn f() -> u8 { let m = Arc::new(Mutex::new(1u8)); let h = thread::spawn(|| { return; }); h.join().unwrap(); 1 }",
            "formal cannot follow `return` in a task",
        ),
        (
            "fn f(n: u8) { for i in 0..n { thread::spawn(|| {}); } }",
            "formal needs a fixed count of tasks",
        ),
        (
            "fn f() { for i in 0..20 { thread::spawn(|| {}); } }",
            "formal follows at most 8 tasks",
        ),
        (
            "fn f() -> u8 { let a = Arc::new(AtomicU8::new(0)); let b = Arc::new(AtomicU8::new(0)); let c = a.clone(); let d = b.clone(); \
             thread::spawn(move || { c.store(1, Ordering::Relaxed); d.store(1, Ordering::Relaxed); }); let x = b.load(Ordering::Relaxed); x }",
            "formal follows an ordering other than `SeqCst` only where",
        ),
        (
            "fn f() -> u8 { let m = Arc::new(Mutex::new(1u8)); let k = m.clone(); thread::spawn(move || { *k.lock().unwrap() += 1; }); \
             let r = *m.lock().unwrap() + *m.lock().unwrap(); r }",
            "formal needs one lock, channel, atomic or join in a statement",
        ),
        (
            "fn f() -> u8 { let m = Arc::new(Mutex::new(1u8)); let g = m.lock().unwrap(); thread::spawn(|| {}); if *g > 0 { drop(g); } 1 }",
            "formal cannot follow `g` in a task",
        ),
    ]);
}

#[test]
fn formal_says_what_it_cannot_follow_in_a_task() {
    each_is_no_machine(&[
        (
            "fn f() -> u8 { let s: Arc<S> = Arc::new(S { m: Mutex::new(1) }); let t: Arc<S> = s.clone(); \
             thread::spawn(move || { *t.m.lock().unwrap() += 1; }); 1 }",
            "",
        ),
        (
            "fn f() { thread::spawn(work); }",
            "formal follows a task only where its code stands",
        ),
        (
            "fn f() -> u8 { let m = Arc::new(Mutex::new(1u8)); let k = m.clone(); let h = thread::spawn(move || { let g = { k.lock().unwrap() }; }); h.join().unwrap(); 1 }",
            "formal cannot follow `k.lock().unwrap()`",
        ),
        (
            "fn f() -> u8 { let m = Arc::new(Mutex::new(1u8)); let k = m.clone(); thread::spawn(move || {}); #[cfg(windows)] { *m.lock().unwrap() += 1; } 1 }",
            "formal does not follow a condition of the build",
        ),
        (
            "fn f() -> u8 { let m = Arc::new(Mutex::new(1u8)); let k = m.clone(); thread::spawn(move || {}); println!(\"{} {}\", m.lock().unwrap(), k.lock().unwrap()); 1 }",
            "formal needs one lock, channel, atomic or join in a statement",
        ),
        (
            "fn f() -> u8 { let m = Arc::new(Mutex::new(1u8)); let k = m.clone(); thread::spawn(move || {}); let v = 1u8; println!(\"{v}\", v = *m.lock().unwrap()); 1 }",
            "formal cannot follow `println!",
        ),
        (
            "fn f() -> u8 { let m = Arc::new(Mutex::new(1u8)); let k = m.clone(); thread::spawn(move || {}); for _ in 0..*k.lock().unwrap() { *k.lock().unwrap() += 1; } 1 }",
            "formal cannot follow `for _ in",
        ),
        (
            "fn f() -> u8 { let m = Arc::new(Mutex::new(1u8)); let k = m.clone(); if g(1) > 0 { thread::spawn(move || { *k.lock().unwrap() += 1; }); } 1 }",
            "formal does not follow a task that only one branch starts",
        ),
        (
            "fn f() -> u8 { let n = g(1); thread::spawn(|| {}); thread::sleep(std::time::Duration::from_millis(1 - n as u64)); 1 }",
            "formal cannot follow `thread::sleep",
        ),
        (
            "fn f() -> u8 { const N: usize = 2; { const N: usize = 3; } for _ in 0..N { thread::spawn(|| {}); } 1 }",
            "formal cannot follow `const N",
        ),
        (
            "fn f() -> u8 { let (t, r) = tokio::sync::broadcast::channel::<u8>(1); thread::spawn(|| {}); 1 }",
            "formal cannot follow `let (t, r)",
        ),
        (
            "fn f() -> u8 { let h: thread::JoinHandle<u8> = thread::spawn(|| 200); let x = h.join().unwrap(); x }",
            "formal needs the type of the answer",
        ),
    ]);
}

fn each_is_no_machine(cases: &[(&str, &str)]) {
    for (source, wanted) in cases {
        let why = machine_of(source).expect_err(source);
        assert!(why.contains(wanted), "{source}\n{why}");
    }
}

#[test]
fn a_name_of_the_library_counts_only_when_the_file_imports_it() {
    let own = "struct AtomicU8 { n: u8 }\nimpl AtomicU8 { fn new(n: u8) -> Self { AtomicU8 { n: 9 } } fn load(&self, o: u8) -> u8 { self.n } }\n\
        fn f() -> u8 { let a = AtomicU8::new(1); let h = std::thread::spawn(|| {}); h.join().unwrap(); let r = a.load(0); r }";
    let other = "use loom::sync::Mutex;\nfn f() -> u8 { let a = Mutex::new(1u8); let h = std::thread::spawn(|| {}); h.join().unwrap(); let r = *a.lock().unwrap(); r }";
    for source in [own, other] {
        let model = model_in(std::path::Path::new("a.rs"), source, "f", None);
        let is_machine = model.is_ok_and(|model| model.contains("inductive Action where"));
        assert!(!is_machine, "{source}");
    }
}

#[test]
fn a_machine_and_the_code_never_share_a_name() {
    let machine = |source: &str, name: &str| {
        let source = format!("{IMPORTS}\n{source}");
        model_in(std::path::Path::new("a.rs"), &source, name, None).unwrap()
    };
    let own = "#[derive(Clone, PartialEq, Default)] struct State { n: u8 }\nfn f() { let m = Mutex::new(State { n: 1 }); let h = thread::spawn(|| {}); h.join().unwrap(); m.lock().unwrap().n = 2; }";
    let text = machine(own, "f");
    assert!(
        text.contains("formal needs the name `State` for the state machine"),
        "{text}"
    );
    let words = "fn état(end: u8) -> u8 { let h = thread::spawn(move || end); h.join().unwrap() }";
    let text = machine(words, "état");
    for wanted in [
        "namespace État\n",
        "def input_end : Int := 2",
        "turn (none, 0, input_end)",
    ] {
        assert!(text.contains(wanted), "{wanted}\n{text}");
    }
}

#[test]
fn an_iterator_that_a_changing_closure_uses_up_is_refused() {
    let source = "fn f(n: u32) -> u32 { let v = vec![n]; let mut c = 0u32; let mut w = v.iter(); \
        let a = w.any(|x| { c += 1; *x > 7 }); let b = w.any(|x| { c += 1; *x < 9 }); c * 10 + a as u32 * 2 + b as u32 }";
    let why = strict(source).unwrap_err().to_string();
    assert!(
        why.contains("an iterator that a call moves forward"),
        "{why}"
    );
}

#[test]
fn a_removal_from_a_queue_is_not_read_as_one_from_a_list() {
    let source = "use std::collections::VecDeque;\nfn f(n: usize) -> usize { let mut q: VecDeque<u32> = VecDeque::new(); q.push_back(4); q.remove(n); q.len() }";
    let why = strict(source).unwrap_err().to_string();
    assert!(why.contains("`remove` of a `VecDeque`"), "{why}");
    assert!(
        strict("fn f(n: usize) -> usize { let mut q = vec![4u32]; q.remove(n); q.len() }").is_ok()
    );
}

#[test]
fn the_tasks_of_a_function_in_a_module_use_the_names_of_that_module() {
    let source = format!(
        "{IMPORTS}\nconst N: u8 = 1;\nfn helper() -> u8 {{ 10 }}\nmod a {{\n use super::*;\n const N: u8 = 5;\n fn helper() -> u8 {{ 20 }}\n \
         fn f() -> u8 {{ let h = thread::spawn(|| 1u8); let r = h.join().unwrap(); r + helper() }}\n}}\nstruct K;\n\
         impl K {{ fn h() -> u8 {{ let h = thread::spawn(|| 1u8); h.join().unwrap() }} }}"
    );
    let file = std::path::Path::new("a.rs");
    let text = model_in(file, &source, "f", None).unwrap();
    assert!(text.contains("inductive Action where"), "{text}");
    assert!(
        text.contains("return 20") && !text.contains("return 10"),
        "{text}"
    );
    let text = model_in(file, &source, "h", None).unwrap();
    assert!(
        text.contains("outside of an `impl` and of another function"),
        "{text}"
    );
}
