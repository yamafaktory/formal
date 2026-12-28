//! Prints the model that formal writes for one function: `model <file> <function> [version]`.

use std::{
    env,
    fs,
    path::Path,
};

use formal_code::model::{
    declared,
    model,
    together,
};

fn main() {
    let words: Vec<String> = env::args().collect();
    let source = fs::read_to_string(&words[1]).expect("a readable file");
    let path = fs::canonicalize(&words[1]).expect("a readable file");
    let found = declared(&path, |manifest: &Path| fs::read_to_string(manifest).ok());
    let version = words.get(3).cloned().or(found.map(|(_, version)| version));
    let shown = path.to_string_lossy().into_owned();
    let mut package = Vec::new();
    for other in fs::read_dir(path.parent().expect("a folder")).expect("a readable folder") {
        let other = other.expect("a readable folder").path();
        let name = other.to_string_lossy().into_owned();
        if let Ok(text) = fs::read_to_string(&other)
            && together(&shown, &source, &name, &text)
        {
            package.push((name, text));
        }
    }
    match model(&words[1], &source, &package, &words[2], version.as_deref()) {
        Ok(text) => print!("{text}"),
        Err(refusal) => println!("refused: {refusal}"),
    }
}
