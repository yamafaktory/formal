use std::{env, fs};

use serde_json::{json, Value};

fn pair(value: &Value) -> (i64, i64) {
    serde_json::from_value(value.clone()).expect("an input is two i64")
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let (function, inputs, answers, name) = (&args[1], &args[2], &args[3], &args[4]);
    let given: Value = serde_json::from_str(&fs::read_to_string(inputs).expect("the inputs"))
        .expect("the inputs are JSON");
    let found: Vec<i64> = given[name.as_str()]
        .as_array()
        .expect("a list of inputs")
        .iter()
        .map(pair)
        .map(|(a, b)| match function.as_str() {
            "div_floor" => num_integer::div_floor(a, b),
            "mod_floor" => num_integer::mod_floor(a, b),
            "gcd" => num_integer::gcd(a, b),
            other => panic!("no function {other}"),
        })
        .collect();
    fs::write(answers, json!({ name.as_str(): found }).to_string()).expect("the answers");
}
