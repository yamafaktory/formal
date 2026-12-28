//! Prints the model that formal writes for one function: `model <file> <function> [version]`.

use std::{
    env,
    fs,
    path::Path,
};

use formal_code::model::{
    declared,
    model,
    open_model,
    project,
};

fn main() {
    let words: Vec<String> = env::args().collect();
    let source = fs::read_to_string(&words[1]).expect("a readable file");
    let path = fs::canonicalize(&words[1]).expect("a readable file");
    let found = declared(&path, |manifest: &Path| fs::read_to_string(manifest).ok());
    let version = words.get(3).cloned().or(found.map(|(_, version)| version));
    let parts = project(Path::new(&words[1]), &source);
    let version = version.as_deref();
    let strict = model(&parts, &words[2], version);
    match strict.or_else(|_| open_model(&parts, &words[2], version)) {
        Ok(text) => print!("{text}"),
        Err(refusal) => println!("refused: {refusal}"),
    }
}
