//! `formal check` refuses some words in a spec. A model of code that uses them never holds one.

use formal_code::model::{
    Part,
    model,
};
use formal_core::lean_text::{
    screened,
    states_only,
};

const WORDS: [&str; 27] = [
    "run_twice",
    "elab",
    "by_elab",
    "elab_rules",
    "macro_rules",
    "syntax",
    "initialize",
    "reinitialize",
    "simproc",
    "dsimproc_decl",
    "unsafe_part",
    "implemented_by",
    "term_elab",
    "delab",
    "IO",
    "EIO",
    "BaseIO",
    "Lean",
    "Elab",
    "Qq",
    "timeit",
    "dbg_trace_if",
    "include_str",
    "theorem_wanted",
    "formal_maybe",
    "attribute",
    "Meta",
];

fn written(source: &str, name: &str) -> String {
    let part = Part {
        file: "a.rs".to_string(),
        text: source.to_string(),
        ..Part::default()
    };
    model(&[part], name, None).unwrap_or_else(|why| panic!("{source}: {why}"))
}

#[test]
fn a_name_or_a_text_that_the_screen_refuses_is_written_in_another_way() {
    let mut sources = Vec::new();
    for word in WORDS {
        assert!(
            screened(word).or_else(|| states_only(word)).is_some()
                || ["Meta", "attribute"].contains(&word),
            "{word}"
        );
        sources.push((format!("fn {word}({word}: u8) -> u8 {{ {word} }}"), word));
        sources.push((
            format!("struct {word} {{ {word}: u8 }}\nfn f(x: {word}) -> u8 {{ x.{word} }}"),
            "f",
        ));
        sources.push((
            format!("enum E {{ {word}, B }}\nfn f() -> E {{ E::{word} }}"),
            "f",
        ));
        sources.push((
            format!("fn f() -> &'static str {{ \"a {word}: 3{word} #eval @[x]\" }}"),
            "f",
        ));
        let lower = word.to_lowercase();
        sources.push((format!("fn {lower}(x: u8) -> u8 {{ x }}"), ""));
    }
    for (source, name) in sources {
        let name = if name.is_empty() {
            source[3..].split('(').next().expect("a name").to_string()
        } else {
            name.to_string()
        };
        let model = written(&source, &name);
        let found = screened(&model).or_else(|| states_only(&model));
        assert_eq!(found, None, "{source}\n{model}");
    }
}
