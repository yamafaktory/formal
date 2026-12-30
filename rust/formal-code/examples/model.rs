//! Prints the model that formal writes for one function: `model <file> <function> [version]`.
//! After a refusal comes the spec that leaves the refused part unknown, when there is one.

use std::{
    env,
    fs,
    path::Path,
};

use formal_code::model::{
    declared,
    gap_in,
    model_in,
};

fn main() {
    let words: Vec<String> = env::args().collect();
    let source = fs::read_to_string(&words[1]).expect("a readable file");
    let path = fs::canonicalize(&words[1]).expect("a readable file");
    let found = declared(&path, |manifest: &Path| fs::read_to_string(manifest).ok());
    let version = words.get(3).cloned().or(found.map(|(_, version)| version));
    let version = version.as_deref();
    let file = Path::new(&words[1]);
    match model_in(file, &source, &words[2], version) {
        Ok(text) => print!("{text}"),
        Err(refusal) => {
            println!("refused: {refusal}");
            match gap_in(file, &source, &words[2], version, &refusal) {
                Ok(text) => print!("{text}"),
                Err(why) => println!("no spec: {why}"),
            }
        }
    }
}
