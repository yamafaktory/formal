//! What formal writes a model from, what it refuses, and the version it reads a file as.

use std::path::Path;

use formal_code::model::{
    declared,
    model,
};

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
            "async fn f(x: i64) -> i64 { x }",
            "same time or later",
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
    assert!(refusal("a.go", method, "f").contains("cannot parse all of it"));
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
