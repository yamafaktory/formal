use std::{
    env,
    fs,
};

fn main() {
    let words: Vec<String> = env::args().collect();
    let source = fs::read_to_string(&words[1]).expect("a readable file");
    match formal_code::model::model(
        &words[1],
        &source,
        &words[2],
        words.get(3).map(String::as_str),
    ) {
        Ok(text) => print!("{text}"),
        Err(refusal) => println!("refused: {refusal}"),
    }
}
