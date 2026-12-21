//! What formal reads from a sample in each language it has a grammar for.

use std::{
    fs,
    path::PathBuf,
};

use formal_code::{
    Unread,
    language,
    languages,
    read,
};

#[derive(serde::Deserialize)]
struct Expected {
    read: Vec<Read>,
}

#[derive(serde::Deserialize)]
struct Read {
    file: String,
    function: String,
    uses: Vec<String>,
    numbers: Vec<i128>,
    strings: Vec<String>,
    integers: Vec<String>,
}

fn samples() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/code")
}

fn expected() -> Expected {
    toml::from_str(&fs::read_to_string(samples().join("expected.toml")).expect("readable"))
        .expect("the expected facts parse")
}

#[test]
fn each_sample_gives_its_uses_and_constants() {
    let mut wrong = Vec::new();
    for expected in expected().read {
        let source = fs::read_to_string(samples().join(&expected.file)).expect("readable");
        match read(&expected.file, &source, &expected.function) {
            Ok(function)
                if (
                    function.uses.as_slice(),
                    function.numbers.as_slice(),
                    function.strings.as_slice(),
                    function.integers.as_slice(),
                ) == (
                    expected.uses.as_slice(),
                    expected.numbers.as_slice(),
                    expected.strings.as_slice(),
                    expected
                        .integers
                        .iter()
                        .map(String::as_str)
                        .collect::<Vec<_>>()
                        .as_slice(),
                ) => {}
            found => wrong.push(format!(
                "{} {}: {found:?}",
                expected.file, expected.function
            )),
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[test]
fn every_language_has_a_sample() {
    let read = expected().read;
    let missing: Vec<&str> = languages()
        .into_iter()
        .filter(|name| !read.iter().any(|read| language(&read.file) == Some(*name)))
        .collect();
    assert!(missing.is_empty(), "{missing:?}");
}

#[test]
fn a_file_without_a_grammar_or_without_the_function_is_unread() {
    assert_eq!(read("model.xyz", "", "f"), Err(Unread::Language));
    assert_eq!(
        read("sample.py", "def g():\n    return 1\n", "f"),
        Err(Unread::Name)
    );
}

#[test]
fn a_literal_with_a_leading_zero_seeds_its_octal_and_its_decimal_reading() {
    let read = read(
        "mask.c",
        "int mask(int m) { return m & 0755 & 0x1F & 09 & 0; }\n",
        "mask",
    )
    .expect("it reads");
    assert_eq!(read.numbers, [493, 755, 31, 9, 0]);
}

#[test]
fn a_function_passed_as_a_value_is_a_use() {
    let source =
        "def half(n):\n    return n // 2\n\n\ndef halves(xs):\n    return list(map(half, xs))\n";
    assert_eq!(
        read("m.py", source, "m.halves").expect("it reads").uses,
        ["half"]
    );
}
