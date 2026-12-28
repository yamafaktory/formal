//! The tables of `Formal.Unicode` are the ones of the Rust that runs this test.

use std::{
    env,
    fmt::Write,
    fs,
    path::Path,
};

const FIRST: &str = "def alphabeticRuns";
const AFTER: &str = "def numbers";

fn letters() -> impl Iterator<Item = char> {
    (0..=0x0010_FFFF).filter_map(char::from_u32)
}

fn runs(changes: impl Fn(char) -> Option<i64>) -> String {
    let mut held: Vec<[i64; 4]> = Vec::new();
    for (letter, change) in letters().filter_map(|letter| Some((letter, changes(letter)?))) {
        let at = i64::from(u32::from(letter));
        if let Some([_, end, step, before]) = held.last_mut() {
            let gap = at - *end;
            if *before == change && ((*step == 0 && gap <= 2) || gap == *step) {
                (*end, *step) = (at, gap);
                continue;
            }
        }
        held.push([at, at, 0, change]);
    }
    let mut last = 0;
    let mut text = String::new();
    for [start, end, step, change] in held {
        write!(
            text,
            "{} {} {} {change} ",
            start - last,
            end - start,
            step.max(1)
        )
        .expect("a text");
        last = end;
    }
    text.trim_end().to_string()
}

fn kind(is: impl Fn(char) -> bool) -> String {
    runs(|letter| is(letter).then_some(0))
}

fn change(of: impl Fn(char) -> Vec<char>) -> (String, String) {
    let code = |letter: char| i64::from(u32::from(letter));
    let one = runs(|letter| match of(letter).as_slice() {
        [only] if *only != letter => Some(code(*only) - code(letter)),
        _ => None,
    });
    let mut many = String::new();
    for letter in letters() {
        let held = of(letter);
        if held.len() > 1 {
            write!(many, "{} {} ", code(letter), held.len()).expect("a text");
            for letter in held {
                write!(many, "{} ", code(letter)).expect("a text");
            }
        }
    }
    (one, many.trim_end().to_string())
}

fn table(name: &str, numbers: &str) -> String {
    let mut lines = vec![String::new()];
    for number in numbers.split(' ') {
        let line = lines.last_mut().expect("a line");
        if line.len() + number.len() > 92 {
            lines.push(format!("{number} "));
        } else {
            line.push_str(number);
            line.push(' ');
        }
    }
    let text = lines.join("\\\n    ");
    format!("def {name} : String :=\n  \"{}\"\n\n", text.trim_end())
}

fn tables() -> String {
    let final_after = |text: String| text.to_lowercase().ends_with('ς');
    let cased = |letter: char| final_after(format!("{letter}Σ"));
    let passed = |letter: char| !cased(letter) && final_after(format!("a{letter}Σ"));
    let (lower, lower_many) = change(|letter| letter.to_lowercase().collect());
    let (upper, upper_many) = change(|letter| letter.to_uppercase().collect());
    [
        table("alphabeticRuns", &kind(char::is_alphabetic)),
        table("numericRuns", &kind(char::is_numeric)),
        table("lowercaseRuns", &kind(char::is_lowercase)),
        table("uppercaseRuns", &kind(char::is_uppercase)),
        table("casedRuns", &kind(cased)),
        table("passedRuns", &kind(passed)),
        table("lowerRuns", &lower),
        table("lowerMany", &lower_many),
        table("upperRuns", &upper),
        table("upperMany", &upper_many),
    ]
    .concat()
}

#[test]
fn the_tables_are_the_ones_of_rust() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("lean/Unicode.lean");
    let held = fs::read_to_string(&path).expect("the module");
    let start = held.find(FIRST).expect("the first table");
    let end = held.find(AFTER).expect("the functions");
    let tables = tables();
    if env::var_os("FORMAL_RECORD_UNICODE").is_some() {
        let new = format!("{}{tables}{}", &held[..start], &held[end..]);
        fs::write(&path, new).expect("a writable module");
        return;
    }
    assert!(
        held[start..end] == tables,
        "Rust now follows Unicode {:?}: record the tables again with FORMAL_RECORD_UNICODE=1",
        char::UNICODE_VERSION
    );
}
