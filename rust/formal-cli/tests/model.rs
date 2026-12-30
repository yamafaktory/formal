//! Each model that formal writes gives the answers of the code, which this test compiles and runs.

use std::{
    fs,
    io::Write as _,
    panic::{
        self,
        catch_unwind,
    },
    path::{
        Path,
        PathBuf,
    },
    process::{
        Command,
        Stdio,
    },
    sync::{
        Mutex,
        atomic::{
            AtomicUsize,
            Ordering,
        },
    },
    thread,
};

const WORKERS: usize = 4;

static TURN: Mutex<()> = Mutex::new(());

use formal_lean::paths::Paths;
use serde_json::{
    Value,
    json,
};

#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/again/code.rs"]
mod again;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/asked/code.rs"]
mod asked;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/awaited/code.rs"]
mod awaited;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/basics/code.rs"]
mod basics;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/bits/code.rs"]
mod bits;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/blanket/code.rs"]
mod blanket;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/blanks/code.rs"]
mod blanks;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/bounds/code.rs"]
mod bounds;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/broad/code.rs"]
mod broad;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/called/code.rs"]
mod called;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/changes/code.rs"]
mod changes;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/circles/code.rs"]
mod circles;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/closures/code.rs"]
mod closures;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/counted/code.rs"]
mod counted;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/expanded/code.rs"]
mod expanded;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/failing/code.rs"]
mod failing;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/fared/code.rs"]
mod fared;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/finds/code.rs"]
mod finds;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/generic/code.rs"]
mod generic;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/given/code.rs"]
mod given;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/holding/code.rs"]
mod holding;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/inner/code.rs"]
mod inner;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/kept/code.rs"]
mod kept;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/keyed/code.rs"]
mod keyed;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/laid/code.rs"]
mod laid;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/lending/code.rs"]
mod lending;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/letters/code.rs"]
mod letters;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/lists/code.rs"]
mod lists;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/loops/code.rs"]
mod loops;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/marks/code.rs"]
mod marks;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/memory/code.rs"]
mod memory;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/meters/code.rs"]
mod meters;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/outcomes/code.rs"]
mod outcomes;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/passed/code.rs"]
mod passed;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/pathed/code.rs"]
mod pathed;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/paths/code.rs"]
mod paths;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/patterns/code.rs"]
mod patterns;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/phrases/code.rs"]
mod phrases;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/printed/code.rs"]
mod printed;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/ranges/code.rs"]
mod ranges;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/ranked/code.rs"]
mod ranked;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/reached/code.rs"]
mod reached;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/readings/code.rs"]
mod readings;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/redefined/code.rs"]
mod redefined;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/searches/code.rs"]
mod searches;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/snaked/code.rs"]
mod snaked;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/spans/code.rs"]
mod spans;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/structures/code.rs"]
mod structures;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/taken/code.rs"]
mod taken;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/text/code.rs"]
mod text;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/through/code.rs"]
mod through;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/traits/code.rs"]
mod traits;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/turned/code.rs"]
mod turned;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/views/code.rs"]
mod views;

#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/order/code.rs"]
mod order;
#[allow(warnings, clippy::all, clippy::pedantic)]
#[path = "../../../tests/fixtures/model/wide/code.rs"]
mod wide;

use changes::Meter;
use outcomes::Wrong;
use structures::{
    Point,
    Shape,
};

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures/model")
}

fn whole(value: &Value) -> i64 {
    value.as_i64().expect("a whole number of 64 bits")
}

fn small(value: &Value) -> i32 {
    i32::try_from(whole(value)).expect("a whole number of 32 bits")
}

fn point(value: &Value) -> Point {
    Point {
        x: whole(&value["x"]),
        y: small(&value["y"]),
    }
}

fn shape(value: &Value) -> Shape {
    let Some((name, held)) = value.as_object().and_then(|object| object.iter().next()) else {
        return Shape::Round;
    };
    match name.as_str() {
        "Box" => Shape::Box {
            w: whole(&held["w"]),
            h: whole(&held["h"]),
        },
        "Line" => Shape::Line(whole(&held["x0"]), point(&held["x1"])),
        _ => Shape::One(small(&held["x0"])),
    }
}

fn shown(shape: &Shape) -> Value {
    match shape {
        Shape::Round => json!("Round"),
        Shape::Box { w, h } => json!({"Box": {"w": w, "h": h}}),
        Shape::Line(a, p) => json!({"Line": {"x0": a, "x1": {"x": p.x, "y": p.y}}}),
        Shape::One(v) => json!({"One": {"x0": v}}),
    }
}

fn numbers(value: &Value) -> Vec<i64> {
    value
        .as_array()
        .expect("a list")
        .iter()
        .map(whole)
        .collect()
}

fn fitted<T: TryFrom<i128>>(value: &Value) -> T {
    let number = value.as_i64().map(i128::from);
    let number = number.or_else(|| value.as_u64().map(i128::from));
    let fitted = number.and_then(|number| T::try_from(number).ok());
    fitted.expect("a number that fits")
}

fn octets(value: &Value) -> Vec<u8> {
    let bytes = value.as_array().expect("a list");
    bytes.iter().map(fitted).collect()
}

fn result<T: Into<Value>, E>(held: Result<T, E>, bad: impl Fn(E) -> Value) -> Value {
    match held {
        Ok(good) => json!({"ok": {"x0": good.into()}}),
        Err(error) => json!({"error": {"x0": bad(error)}}),
    }
}

fn wrong(held: &Wrong) -> Value {
    match held {
        Wrong::Empty => json!("Empty"),
        Wrong::Digit(byte) => json!({"Digit": {"x0": byte}}),
    }
}

fn meter(value: &Value) -> Meter {
    Meter {
        total: small(&value["total"]),
        seen: numbers(&value["seen"]),
    }
}

fn metered(meter: &Meter) -> Value {
    json!({"total": meter.total, "seen": meter.seen})
}

fn words(value: &Value) -> &str {
    value.as_str().expect("a text")
}

fn size(value: &Value) -> usize {
    usize::try_from(value.as_u64().expect("a size")).expect("a size of 64 bits")
}

fn listed(answer: Result<Option<i64>, Box<dyn std::any::Any + Send>>) -> Value {
    answer.map_or_else(|_| json!([]), |answer| json!([answer]))
}

fn in_list(run: impl FnOnce() -> Value + panic::UnwindSafe) -> Value {
    catch_unwind(run).map_or_else(|_| json!([]), |answer| json!([answer]))
}

fn caught(answer: std::thread::Result<Value>) -> Value {
    answer.unwrap_or(Value::Null)
}

fn changing(function: &str, x: &Value) -> Option<Value> {
    Some(match function {
        "Meter::twice" => {
            let (mut held, n) = (meter(&x[0]), small(&x[1]));
            caught(catch_unwind(move || {
                let answer = held.twice(n);
                json!([answer, metered(&held)])
            }))
        }
        "Meter::settle" => {
            let (held, most) = (meter(&x[0]), small(&x[1]));
            caught(catch_unwind(|| metered(&held.settle(most))))
        }
        "drain" => {
            let (mut xs, mut n) = (numbers(&x[0]), small(&x[1]));
            caught(catch_unwind(move || {
                let answer = changes::drain(&mut xs, &mut n);
                json!([answer, [xs, n]])
            }))
        }
        "decimal" => {
            let bytes = octets(x);
            caught(catch_unwind(|| {
                result(outcomes::decimal(&bytes), |held| wrong(&held))
            }))
        }
        "either" => {
            let held = &x[0];
            let given = match held.get("ok") {
                Some(good) => Ok(fitted(&good["x0"])),
                None => Err(fitted(&held["error"]["x0"])),
            };
            let other = (!x[1].is_null()).then(|| fitted(&x[1]));
            caught(catch_unwind(|| {
                result(outcomes::either(given, other), |bad| json!(bad))
            }))
        }
        "count" => {
            let (mut bytes, mut seen) = (octets(&x[0]), fitted(&x[1]));
            caught(catch_unwind(move || {
                let answer = result(
                    outcomes::count(&mut bytes, &mut seen).map(|()| Value::Null),
                    |held| wrong(&held),
                );
                json!([answer, [bytes, seen]])
            }))
        }
        _ => return None,
    })
}

fn four(value: &Value) -> [u8; 4] {
    octets(value).try_into().expect("four bytes")
}

type Run = Box<dyn FnOnce() -> Value + std::panic::UnwindSafe>;

fn keyed_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "climbed" => {
            let n = whole(x);
            Box::new(move || json!(inner::climbed(n)))
        }
        "level" => {
            let n = whole(x);
            Box::new(move || json!(inner::level(n)))
        }
        "repeated" => {
            let xs = numbers(x);
            Box::new(move || json!(keyed::repeated(&xs)))
        }
        "merged" => {
            let (left, xs) = (numbers(&x[0]).into_iter().collect(), numbers(&x[1]));
            Box::new(move || json!(keyed::merged(&left, &xs)))
        }
        "renamed" => {
            let held = x[0].as_array().expect("a list").iter();
            let held = held.map(|pair| (words(&pair[0]).to_string(), whole(&pair[1])));
            let held = held.collect();
            let (name, n) = (words(&x[1][0]).to_string(), whole(&x[1][1]));
            Box::new(move || {
                let made = keyed::renamed(&held, &name, n);
                json!(made.into_iter().collect::<Vec<_>>())
            })
        }
        "priced" => {
            let held = x.as_array().expect("a list").iter();
            let held: Vec<String> = held.map(|name| words(name).to_string()).collect();
            Box::new(move || {
                let held: Vec<&str> = held.iter().map(String::as_str).collect();
                json!(keyed::priced(&held))
            })
        }
        "letters_held" => {
            let text = words(x).to_string();
            Box::new(move || json!(keyed::letters_held(&text)))
        }
        "spanned" => {
            let (xs, low, high) = (numbers(&x[0]), whole(&x[1][0]), whole(&x[1][1]));
            Box::new(move || {
                let (places, (last, size)) = keyed::spanned(&xs, low, high);
                json!([places, [last, size]])
            })
        }
        _ => return None,
    })
}

fn again_run(function: &str, x: &Value) -> Option<Run> {
    let stamp = |value: &Value| again::Stamp {
        major: fitted(&value["major"]),
        minor: fitted(&value["minor"]),
    };
    Some(match function {
        "Stamp::fits" => {
            let (own, other) = (stamp(&x[0]), stamp(&x[1]));
            Box::new(move || {
                let (a, b, c) = own.fits(other);
                json!([a, [b, c]])
            })
        }
        "halvings" => {
            let n = x.as_u64().expect("64 bits");
            Box::new(move || json!(again::halvings(n)))
        }
        "nested" => {
            let text = words(x).to_string();
            Box::new(move || json!([again::nested(&text)]))
        }
        "columns" => {
            let (n, name) = (fitted(&x[0]), words(&x[1]).to_string());
            Box::new(move || json!(again::columns(n, &name)))
        }
        "ranged" => {
            let (xs, from, to) = (numbers(&x[0]), size(&x[1][0]), size(&x[1][1]));
            Box::new(move || json!([again::ranged(&xs, from, to)]))
        }
        "quoted" => {
            let c = fitted(x);
            Box::new(move || json!(again::quoted(c)))
        }
        "raised" => {
            let (a, b) = (fitted(&x[0]), fitted(&x[1]));
            Box::new(move || json!(again::raised(a, b)))
        }
        "spread" => {
            let (a, b) = (fitted(&x[0]), fitted(&x[1]));
            Box::new(move || json!(again::spread(a, b)))
        }
        _ => return None,
    })
}

fn broad_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "best" => {
            let own = broad::Rank {
                level: fitted(&x[0]["level"]),
                order: fitted(&x[0]["order"]),
            };
            let (level, letter) = (fitted(&x[1][0]), words(&x[1][1]).chars().next());
            let letter = letter.expect("a letter");
            Box::new(move || {
                let (rank, level, letter) = broad::best(own, level, letter);
                let rank = json!({ "level": rank.level, "order": rank.order });
                json!([rank, [level, letter.to_string()]])
            })
        }
        "places" => {
            let (xs, text) = (numbers(&x[0]), words(&x[1]).to_string());
            Box::new(move || json!(broad::places(&xs, &text)))
        }
        "shorter" => {
            let xs = numbers(&x[0]).into_iter();
            let xs: Vec<u8> = xs.map(|n| u8::try_from(n).expect("8 bits")).collect();
            let n = size(&x[1]);
            Box::new(move || json!(broad::shorter(&xs, n)))
        }
        "count_of" => {
            let (xs, wanted) = (numbers(&x[0]), whole(&x[1]));
            Box::new(move || json!(broad::count_of(&xs, &wanted)))
        }
        _ => return None,
    })
}

fn wide_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "reached" => {
            let n = size(x);
            Box::new(move || result(wide::reached(n), |bad| json!(bad)))
        }
        "totals" | "outer" => {
            let xs = numbers(x).into_iter();
            let xs: Vec<u8> = xs.map(|n| u8::try_from(n).expect("8 bits")).collect();
            if function == "totals" {
                Box::new(move || json!(wide::totals(&xs)))
            } else {
                let xs = xs.try_into().expect("4 numbers");
                Box::new(move || json!(wide::outer(xs)))
            }
        }
        "split" => {
            let xs = numbers(x);
            Box::new(move || json!(wide::split(&xs)))
        }
        "jumps" => {
            let (xs, n) = (numbers(&x[0]), whole(&x[1]));
            Box::new(move || json!(wide::jumps(&xs, n)))
        }
        "deeper" => {
            let n = fitted(x);
            Box::new(move || json!(wide::deeper(n)))
        }
        "compared" => {
            let (a, b) = (fitted(&x[0]), fitted(&x[1][0]));
            let left = words(&x[1][1][0]).to_string();
            let right = words(&x[1][1][1]).to_string();
            Box::new(move || {
                let (order, least, size) = wide::compared(a, b, &left, &right);
                json!([format!("{order:?}"), [least, size]])
            })
        }
        _ => return None,
    })
}

fn traits_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "heights" => {
            let (text, byte) = (words(&x[0]).to_string(), fitted(&x[1][0]));
            let height = size(&x[1][1]);
            Box::new(move || {
                let (a, b, c) = traits::heights(&text, byte, height);
                json!([a, [b, c]])
            })
        }
        "summed" => {
            let bytes = octets(x);
            Box::new(move || json!(traits::summed(&bytes)))
        }
        "bumped" => {
            let n = fitted(x);
            Box::new(move || json!(traits::bumped(n)))
        }
        "Tall::twice" => {
            let text = words(x).to_string();
            Box::new(move || json!(traits::Tall::twice(text.as_str())))
        }
        _ => return None,
    })
}

fn generic_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "parted_status" => {
            let n = fitted(x);
            Box::new(move || match generic::parted_status(n) {
                generic::Status::Done(held) => json!({"Done": {"x0": held.to_string()}}),
                generic::Status::Part => json!("Part"),
            })
        }
        "settled" => {
            let n = fitted(x);
            Box::new(move || json!(generic::settled(n)))
        }
        "swapped" => {
            let pair = generic::Pair {
                a: fitted(&x[0]["a"]),
                b: fitted(&x[0]["b"]),
            };
            let letter = words(&x[1]).chars().next().expect("a letter");
            Box::new(move || json!(generic::swapped(pair.clone(), letter)))
        }
        "stacked" => {
            let (items, text) = (numbers(&x[0]), words(&x[1]).to_string());
            Box::new(move || json!(generic::stacked(&items, &text)))
        }
        _ => return None,
    })
}

fn searches_run(function: &str, x: &Value) -> Option<Run> {
    let kind = |held: searches::Kind| match held {
        searches::Kind::Low => json!("Low"),
        searches::Kind::High => json!("High"),
        searches::Kind::Other(held) => json!({"Other": {"x0": held}}),
    };
    Some(match function {
        "kind_of" => {
            let n = fitted(x);
            Box::new(move || {
                let (low, high, held) = searches::kind_of(n);
                json!([low, [high, kind(held)]])
            })
        }
        "matched_pair" => {
            let (n, m) = (fitted(&x[0]), fitted(&x[1]));
            Box::new(move || json!(searches::matched_pair(n, m)))
        }
        "searched_for" => {
            let (items, n) = (numbers(&x[0]), fitted(&x[1]));
            Box::new(move || json!(searches::searched_for(&items, n)))
        }
        "divided_up" => {
            let (items, size) = (octets(&x[0]), fitted(&x[1]));
            Box::new(move || {
                let (last, whole, rising) = searches::divided_up(&items, size);
                json!([last, [whole, rising]])
            })
        }
        "zeros" => {
            let (n, m, w) = (fitted(&x[0]), fitted(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || {
                let found = searches::zeros(n, m, w);
                json!([found.0, [found.1, [found.2, found.3]]])
            })
        }
        "both_ends" => {
            let text = words(x).to_string();
            Box::new(move || {
                let (first, last, count) = searches::both_ends(&text);
                json!([first, [last, count]])
            })
        }
        _ => return None,
    })
}

fn ranges_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "part_for" => {
            let n = fitted(x);
            Box::new(move || json!(ranges::part_for(n)))
        }
        "cut_out" => {
            let items = numbers(&x[0]);
            let (from, to) = (fitted(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || json!(ranges::cut_out(&items, from, to)))
        }
        "walked" => {
            let (low, high) = (fitted(&x[0]), fitted(&x[1][0]));
            let n = fitted(&x[1][1]);
            Box::new(move || json!(ranges::walked(low, high, n)))
        }
        "widened" => {
            let held = &x[0]["at"];
            let span = ranges::Span {
                at: fitted(&held["start"])..fitted(&held["end"]),
                line: fitted(&x[0]["line"]),
            };
            let by = fitted(&x[1]);
            Box::new(move || {
                let span = ranges::widened(&span, by);
                let at = json!({"start": span.at.start, "end": span.at.end});
                json!({"at": at, "line": span.line})
            })
        }
        "split_range" => {
            let (low, high) = (fitted(&x["start"]), fitted(&x["end"]));
            Box::new(move || {
                let (first, last) = ranges::split_range(low..high);
                let shown =
                    |held: std::ops::Range<u32>| json!({"start": held.start, "end": held.end});
                json!([shown(first), shown(last)])
            })
        }
        _ => return None,
    })
}

fn memory_run(function: &str, x: &Value) -> Option<Run> {
    let options = |held: &memory::Options| json!({"strict": held.strict, "depth": held.depth, "name": held.name});
    Some(match function {
        "set_up" => {
            let (name, depth) = (words(&x[0]).to_string(), fitted(&x[1]));
            Box::new(move || options(&memory::set_up(&name, depth)))
        }
        "fed" => {
            let bytes = octets(x);
            Box::new(move || {
                let (out, reader) = memory::fed(&bytes);
                let held = json!({"options": options(&reader.options), "held": reader.held, "last": reader.last});
                json!([out, held])
            })
        }
        "exchanged" => {
            let (a, b) = (whole(&x[0]), whole(&x[1][0]));
            let items = numbers(&x[1][1]);
            Box::new(move || {
                let (low, high, kept) = memory::exchanged(a, b, &items);
                json!([low, [high, kept]])
            })
        }
        _ => return None,
    })
}

fn kept_run(function: &str, x: &Value) -> Option<Run> {
    let task = |held: &Value| kept::Task {
        name: words(&held["name"]).to_string(),
        rank: whole(&held["rank"]),
        after: (!held["after"].is_null()).then(|| fitted(&held["after"])),
    };
    let shown =
        |held: &kept::Task| json!({"name": held.name, "rank": held.rank, "after": held.after});
    let fault = |held: kept::Fault| match held {
        kept::Fault::Missing(rank) => json!({"Missing": {"x0": rank}}),
        kept::Fault::TooLong { size } => json!({"TooLong": {"size": size}}),
    };
    Some(match function {
        "left_over" => {
            let (items, low) = (numbers(&x[0]), whole(&x[1]));
            Box::new(move || json!(kept::left_over(&items, low)))
        }
        "ranked" => {
            let tasks: Vec<kept::Task> = x.as_array()?.iter().map(task).collect();
            Box::new(move || kept::ranked(&tasks).iter().map(shown).collect())
        }
        "sides" => {
            let (items, n) = (numbers(&x[0]), whole(&x[1]));
            Box::new(move || {
                let (low, high, places) = kept::sides(&items, n);
                json!([low, [high, places]])
            })
        }
        "every_nth" => {
            let (items, n) = (numbers(&x[0]), fitted(&x[1]));
            Box::new(move || json!(kept::every_nth(&items, n)))
        }
        "first_seen" => {
            let (task, n) = (task(&x[0]), fitted(&x[1]));
            Box::new(move || {
                let (first, held, length) = kept::first_seen(&task, n);
                json!([first, [held, length]])
            })
        }
        "checked_name" => {
            let (task, most) = (task(&x[0]), fitted(&x[1]));
            Box::new(move || result(kept::checked_name(&task, most), fault))
        }
        _ => return None,
    })
}

fn meters_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "largest" => {
            let (meter, more) = (
                meters::Low {
                    n: fitted(&x[0]["n"]),
                },
                fitted(&x[1]),
            );
            Box::new(move || json!(meters::largest(&meter, more)))
        }
        "measured" => {
            let (n, on) = (fitted(&x[0]), x[1] == json!(true));
            Box::new(move || {
                let (first, second, last) = meters::measured(n, on);
                json!([first, [second, last]])
            })
        }
        "letters_in" => {
            let held: Vec<String> = x
                .as_array()?
                .iter()
                .map(|word| words(word).to_string())
                .collect();
            Box::new(move || json!(meters::letters_in(held.iter().map(String::as_str))))
        }
        "split_letters" => {
            let text = words(x).to_string();
            Box::new(move || json!(meters::split_letters(&text)))
        }
        "agrees" => {
            let (first, second) = (octets(&x[0]), octets(&x[1]));
            Box::new(move || json!([meters::agrees(first.clone(), second.clone())]))
        }
        _ => return None,
    })
}

fn marks_run(function: &str, x: &Value) -> Option<Run> {
    let held = |held: &Value| marks::Marks {
        mask: std::array::from_fn(|at| fitted(&held["mask"][at])),
    };
    Some(match function {
        "marked" => {
            let (marks, byte) = (held(&x[0]), fitted(&x[1]));
            Box::new(move || json!(marks::marked(&marks, byte)))
        }
        "added" => {
            let (marks, byte) = (held(&x[0]), fitted(&x[1]));
            Box::new(move || json!({"mask": marks::added(&marks, byte).mask}))
        }
        "halved_late" => {
            let (n, on) = (fitted(&x[0]), x[1] == json!(true));
            Box::new(move || json!(marks::halved_late(n, on)))
        }
        "trimmed_late" => {
            let (text, on) = (words(&x[0]).to_string(), x[1] == json!(true));
            Box::new(move || json!(marks::trimmed_late(&text, on)))
        }
        "summed_late" => {
            let (items, low) = (octets(&x[0]), fitted(&x[1]));
            Box::new(move || json!(marks::summed_late(&items, low)))
        }
        "widths" => Box::new(|| {
            let (a, b, c) = marks::widths();
            json!([a, [b, c]])
        }),
        _ => return None,
    })
}

fn blanket_run(function: &str, x: &Value) -> Option<Run> {
    use blanket::{
        Shout,
        Sum8,
    };
    Some(match function {
        "T::shout" => {
            let text = words(x).to_string();
            Box::new(move || json!(text.as_str().shout()))
        }
        "T::sum8" => {
            let bytes = octets(x);
            Box::new(move || json!(bytes.sum8()))
        }
        "echoed" => {
            let (text, n) = (words(&x[0]).to_string(), fitted(&x[1]));
            Box::new(move || json!(blanket::echoed(&text, n)))
        }
        "doubled_all" => {
            let bytes = octets(x);
            Box::new(move || json!(blanket::doubled_all(&bytes)))
        }
        "sizes" => {
            let held: Vec<String> = x[0]
                .as_array()?
                .iter()
                .map(|word| words(word).to_string())
                .collect();
            let more = (!x[1].is_null()).then(|| words(&x[1]).to_string());
            Box::new(move || {
                let (sizes, most, least) = blanket::sizes(&held, more.as_deref());
                json!([sizes, [most, least]])
            })
        }
        _ => return None,
    })
}

fn finds_run(function: &str, x: &Value) -> Option<Run> {
    let text = x.as_str().or_else(|| x.get(0)?.as_str())?.to_string();
    let part = x
        .get(1)
        .and_then(Value::as_str)
        .unwrap_or_default()
        .to_string();
    Some(match function {
        "edges" => Box::new(move || {
            let held = finds::edges(&text);
            json!([held.0, [held.1, [held.2, held.3]]])
        }),
        "dashed" => Box::new(move || json!(finds::dashed(&text))),
        "spots" => Box::new(move || json!(finds::spots(&text, &part))),
        "last_spot" => Box::new(move || {
            let (a, b, c) = finds::last_spot(&text, &part);
            json!([a, [b, c]])
        }),
        "few" => {
            let n = fitted(&x[1][1]);
            let part = words(&x[1][0]).to_string();
            Box::new(move || json!(finds::few(&text, &part, n)))
        }
        "few_letters" => {
            let n = fitted(&x[1]);
            Box::new(move || json!(finds::few_letters(&text, n)))
        }
        "back" => Box::new(move || json!(finds::back(&text, &part))),
        "ended" => Box::new(move || json!(finds::ended(&text, &part))),
        "halves_of" => Box::new(move || json!(finds::halves_of(&text))),
        "bare_sides" => Box::new(move || {
            let (a, b, c) = finds::bare_sides(&text);
            json!([a, [b, c]])
        }),
        "counted_parts" => Box::new(move || json!(finds::counted_parts(&text, &part))),
        _ => return None,
    })
}

fn letters_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "folded" | "title" | "slug" | "extended_text" => {
            let text = words(x).to_string();
            let function = function.to_string();
            Box::new(move || match function.as_str() {
                "folded" => json!(letters::folded(&text)),
                "title" => json!(letters::title(&text)),
                "extended_text" => json!(letters::extended_text(&text)),
                _ => json!(letters::slug(&text)),
            })
        }
        "decoded" => {
            let (text, at, byte) = (words(&x[0]).to_string(), size(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || result(letters::decoded(&text, at, byte), |size| json!(size)))
        }
        "same_name" => {
            let (first, second) = (words(&x[0]).to_string(), words(&x[1]).to_string());
            Box::new(move || json!(letters::same_name(&first, &second)))
        }
        "kinds" => {
            let letter = words(x).chars().next()?;
            Box::new(move || {
                let held = letters::kinds(letter);
                json!([held.0, [held.1, [held.2, [held.3, held.4]]]])
            })
        }
        "greek" => {
            let kind = fitted(x);
            Box::new(move || json!(letters::greek(kind)))
        }
        _ => return None,
    })
}

fn taken_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "second_word" => {
            let (n, word) = (fitted(&x[0]), words(&x[1]).to_string());
            Box::new(move || json!(taken::second_word((n, &word))))
        }
        "lowest" => {
            let spot = taken::Spot {
                x: fitted(&x[0]["x"]),
                y: fitted(&x[0]["y"]),
            };
            let (n, pair) = (fitted(&x[1][0]), [fitted(&x[1][1][0]), fitted(&x[1][1][1])]);
            Box::new(move || json!(taken::lowest(spot, n, pair)))
        }
        "first_of" => {
            let held = (
                fitted(&x[0][0]),
                (fitted(&x[0][1][0]), x[0][1][1] == json!(true)),
            );
            let n = fitted(&x[1]);
            Box::new(move || json!(taken::first_of(&held, n)))
        }
        "passed_on" => {
            let (text, n) = (words(&x[0]).to_string(), fitted(&x[1]));
            Box::new(move || {
                let (size, low, first) = taken::passed_on(&text, n);
                json!([size, [low, first]])
            })
        }
        _ => return None,
    })
}

fn stepped_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "both_sums" => {
            let (items, other) = (octets(&x[0]), octets(&x[1]));
            Box::new(move || json!(reached::both_sums(&items, &other)))
        }
        "numbered_large" => {
            let (items, n) = (octets(&x[0]), fitted(&x[1]));
            Box::new(move || json!(reached::numbered_large(&items, n)))
        }
        "first_met" => {
            let (items, n) = (octets(&x[0]), fitted(&x[1]));
            Box::new(move || json!(reached::first_met(&items, n)))
        }
        "has_twice" => {
            let items = octets(x);
            Box::new(move || json!(reached::has_twice(&items)))
        }
        "rising" => {
            let items = octets(x);
            Box::new(move || {
                let (held, last, counted) = reached::rising(&items);
                json!([held, [last, counted]])
            })
        }
        "shared_out" => {
            let items = octets(x);
            Box::new(move || in_list(|| json!(reached::shared_out(&items))))
        }
        _ => return None,
    })
}

fn reached_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "first_large" => {
            let (items, n) = (octets(&x[0]), fitted(&x[1]));
            Box::new(move || in_list(|| json!(reached::first_large(&items, n))))
        }
        "first_kept" => {
            let (items, n) = (octets(&x[0]), fitted(&x[1]));
            Box::new(move || in_list(|| json!(reached::first_kept(&items, n))))
        }
        "any_after" => {
            let (items, n) = (octets(&x[0]), fitted(&x[1]));
            Box::new(move || json!(reached::any_after(&items, n)))
        }
        "looked_up" => {
            let items = octets(&x[0]);
            let places: Vec<usize> = x[1].as_array()?.iter().map(fitted).collect();
            Box::new(move || in_list(|| json!(reached::looked_up(&items, &places))))
        }
        "flattened" => {
            let held = x[0].get("some").unwrap_or(&x[0]).clone();
            let items = (!x[0].is_null()).then(|| (!held.is_null()).then(|| fitted(&held)));
            let on = x[1] == json!(true);
            Box::new(move || json!(reached::flattened(items, on)))
        }
        "defaults" => {
            let place = (!x[0].is_null()).then(|| reached::Place {
                line: fitted(&x[0]["line"]),
                on: x[0]["on"] == json!(true),
            });
            let held = match x[1].get("ok") {
                Some(good) => Ok(fitted(&good["x0"])),
                None => Err(words(&x[1]["error"]["x0"]).to_string()),
            };
            Box::new(move || {
                let (place, good, last) = reached::defaults(place.clone(), held.clone());
                json!([{"line": place.line, "on": place.on}, [good, last]])
            })
        }
        _ => return None,
    })
}

fn outcome<T, E>(
    answer: Result<T, E>,
    good: impl Fn(T) -> Value,
    bad: impl Fn(E) -> Value,
) -> Value {
    match answer {
        Ok(held) => json!({"ok": {"x0": good(held)}}),
        Err(why) => json!({"error": {"x0": bad(why)}}),
    }
}

fn plain<T>(held: T) -> Value
where
    Value: From<T>,
{
    Value::from(held)
}

fn failing_run(function: &str, x: &Value) -> Option<Run> {
    fn coin(held: &failing::Coin) -> Value {
        json!({"worth": held.worth})
    }
    fn coins(held: &[failing::Coin]) -> Value {
        held.iter().map(coin).collect()
    }
    Some(match function {
        "minted" => {
            let n: u8 = fitted(x);
            Box::new(move || outcome(failing::minted(&n), |held| coin(&held), plain))
        }
        "minted_all" => {
            let items = octets(x);
            Box::new(move || outcome(failing::minted_all(&items), |held| coins(&held), plain))
        }
        "worth_of" => {
            let items = octets(x);
            Box::new(move || outcome(failing::worth_of(&items), plain, plain))
        }
        "until_zero" => {
            let items = octets(x);
            Box::new(move || json!(failing::until_zero(&items)))
        }
        "turned_small" => {
            let items = octets(x);
            Box::new(move || outcome(failing::turned_small(&items), plain, plain))
        }
        "half_set" => {
            let items = octets(x);
            Box::new(move || in_list(|| json!(failing::half_set(&items))))
        }
        "whole_word" => {
            let items: Vec<Option<char>> = x
                .as_array()?
                .iter()
                .map(|held| held.as_str().and_then(|text| text.chars().next()))
                .collect();
            Box::new(move || in_list(|| json!(failing::whole_word(&items))))
        }
        "checked_all" => {
            let items = octets(x);
            Box::new(move || outcome(failing::checked_all(&items), |()| json!({}), plain))
        }
        "worth_by" => {
            let items = octets(x);
            Box::new(move || {
                outcome(
                    failing::worth_by(&items),
                    |held| held.into_iter().map(|held| json!(held)).collect(),
                    plain,
                )
            })
        }
        _ => return None,
    })
}

fn fared_run(function: &str, x: &Value) -> Option<Run> {
    fn fault(held: &fared::Fault) -> Value {
        match held {
            fared::Fault::Bad(n) => json!({"Bad": {"x0": n}}),
            fared::Fault::Far => json!("Far"),
        }
    }
    fn marks(held: &[fared::Mark]) -> Value {
        held.iter().map(|mark| json!({"x0": mark.0})).collect()
    }
    fn byte(held: Result<u8, u8>) -> Value {
        outcome(held, plain, plain)
    }
    fn some(x: &Value) -> Option<u8> {
        (!x.is_null()).then(|| fitted(x))
    }
    Some(match function {
        "even_half" => {
            let n: u8 = fitted(x);
            Box::new(move || byte(fared::even_half(n)))
        }
        "blamed" => {
            let n: u8 = fitted(x);
            Box::new(move || outcome(fared::blamed(n), plain, |why| fault(&why)))
        }
        "weighed_out" => {
            let n: u8 = fitted(x);
            Box::new(move || {
                let (one, two, three) = fared::weighed_out(n);
                json!([one, [two, three]])
            })
        }
        "told_apart" => {
            let (n, k) = (fitted(&x[0]), some(&x[1]));
            Box::new(move || {
                let (one, two, three) = fared::told_apart(n, k);
                json!([byte(one), [byte(two), three]])
            })
        }
        "turned_over" => {
            let n = some(x);
            Box::new(move || {
                let (one, two) = fared::turned_over(n);
                json!([outcome(one, |held| json!(held), plain), two.map(byte)])
            })
        }
        "coupled" => {
            let (n, k) = (some(&x[0]), some(&x[1]));
            Box::new(move || {
                let (one, two, three) = fared::coupled(n, k);
                json!([one, [two, three]])
            })
        }
        "boxed_up" => {
            let items = octets(x);
            Box::new(move || {
                let (one, two) = fared::boxed_up(&items);
                json!([one, two.iter().map(fault).collect::<Vec<_>>()])
            })
        }
        "next_marks" => {
            let items = x
                .as_array()?
                .iter()
                .map(|held| fared::Mark(fitted(&held["x0"])));
            let items: Vec<fared::Mark> = items.collect();
            Box::new(move || json!(fared::next_marks(&items)))
        }
        "Mark::marks" => {
            let items = octets(x);
            Box::new(move || {
                let (one, two) = fared::Mark::marks(&items);
                json!([marks(&one), marks(&two)])
            })
        }
        _ => return None,
    })
}

fn given_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "above_or_low" => {
            let (items, item) = (octets(&x[0]), fitted(&x[1]));
            Box::new(move || json!(given::above_or_low(&items, item)))
        }
        "numbered_lines" => {
            let (items, at) = (octets(&x[0]), fitted(&x[1][1]));
            let names: Vec<String> = x[1][0]
                .as_array()?
                .iter()
                .map(|name| words(name).to_string())
                .collect();
            Box::new(move || json!(given::numbered_lines(&items, &names, at)))
        }
        "changed_twice" => {
            let (n, by) = (fitted(&x[0]), fitted(&x[1]));
            Box::new(move || json!(given::changed_twice(n, by)))
        }
        "loudly" => {
            let text = words(x).to_string();
            Box::new(move || json!(given::loudly(&text)))
        }
        "picky_text" => {
            let n = fitted(x);
            Box::new(move || json!(given::picky_text(n)))
        }
        "pair_text" => {
            let (left, right) = (fitted(&x[0]), fitted(&x[1]));
            Box::new(move || json!(given::pair_text(left, right)))
        }
        _ => return None,
    })
}

fn pathed_run(function: &str, x: &Value) -> Option<Run> {
    let own: fn(u32) -> u32 = match function {
        "written" => pathed::written,
        "through_a_trait" => pathed::through_a_trait,
        "default_weights" => pathed::default_weights,
        "built" => pathed::built,
        "done" => pathed::done,
        _ => return None,
    };
    let n = fitted(x);
    Some(Box::new(move || json!(own(n))))
}

fn holding_run(function: &str, x: &Value) -> Option<Run> {
    let shown = |cells: &[u8], moves: u8| json!({"cells": cells, "moves": moves});
    let (kind, function) = function.split_once("::")?;
    if kind == "Pen" {
        let (mut held, more) = (fitted(&x[0]["x0"]), fitted(&x[1]));
        return Some(Box::new(move || {
            let answer = holding::Pen(&mut held).drew(more);
            json!([answer, {"x0": held}])
        }));
    }
    if kind != "Tape" {
        return None;
    }
    if function == "opened" {
        let (mut cells, moves) = (octets(&x[0]), fitted(&x[1]));
        return Some(Box::new(move || {
            let made = holding::Tape::opened(&mut cells, moves);
            let made = shown(made.cells, made.moves);
            json!([made, cells])
        }));
    }
    let function = function.to_string();
    let one = x.is_object();
    let (own, given) = if one {
        (x.clone(), Value::Null)
    } else {
        (x[0].clone(), x[1].clone())
    };
    let (mut cells, moves) = (octets(&own["cells"]), fitted(&own["moves"]));
    Some(Box::new(move || {
        let mut tape = holding::Tape {
            cells: &mut cells,
            moves,
        };
        let answer = match function.as_str() {
            "wrote" => {
                tape.wrote(fitted(&given));
                return shown(tape.cells, tape.moves);
            }
            "ended" => return json!(tape.ended()),
            "grown" => json!(tape.grown(fitted(&given))),
            "nested" => {
                let inner = tape.nested();
                shown(inner.cells, inner.moves)
            }
            "first_cell" => json!(tape.first_cell()),
            "emptied" => json!(tape.emptied()),
            _ => panic!("no answer for {function}"),
        };
        json!([answer, shown(tape.cells, tape.moves)])
    }))
}

fn order_run(function: &str, x: &Value) -> Option<Run> {
    let run: fn(&[u8], u8) -> Value = match function {
        "two_taken" => |items, count| json!(order::two_taken(items, count)),
        "counted_up" => |items, count| json!(order::counted_up(items, count)),
        "rest_marked" => |items, count| json!(order::rest_marked(items, count)),
        "row_marked" => |items, count| json!(order::row_marked(items, count)),
        "left_after" => |items, count| json!(order::left_after(items, count)),
        "added_late" => |items, count| json!(order::added_late(items, count)),
        "turned_back" => |items, count| json!(order::turned_back(items, count)),
        _ => return None,
    };
    let x = x.clone();
    Some(Box::new(move || run(&octets(&x[0]), fitted(&x[1]))))
}

fn views_run(function: &str, x: &Value) -> Option<Run> {
    let header = |held: &Value| {
        let cells = octets(&held["flags"]["cells"]);
        views::Header {
            flags: views::Unit {
                cells: cells.try_into().expect("two bytes"),
            },
            kind: fitted(&held["kind"]),
        }
    };
    let function = function.to_string();
    let x = x.clone();
    match function.as_str() {
        "Header::is_lit" => Some(Box::new(move || json!(header(&x[0]).is_lit(size(&x[1]))))),
        "Header::light" => Some(Box::new(move || {
            let on = x[1][1].as_bool().expect("a truth");
            let mut held = header(&x[0]);
            held.light(size(&x[1][0]), on);
            json!({"flags": {"cells": held.flags.cells}, "kind": held.kind})
        })),
        "stamped" => Some(Box::new(move || {
            json!(views::stamped(octets(&x[0]), size(&x[1])))
        })),
        _ => None,
    }
}

fn lending_run(function: &str, x: &Value) -> Option<Run> {
    let item = |held: &lending::Item| json!({"id": held.id, "count": held.count});
    let shelf = move |held: &lending::Shelf| {
        let items: Vec<Value> = held.items.iter().map(item).collect();
        json!({"size": held.size, "bytes": held.bytes, "items": items, "best": held.best})
    };
    let read = |held: &Value| lending::Shelf {
        size: fitted(&held["size"]),
        bytes: octets(&held["bytes"]),
        items: held["items"]
            .as_array()
            .expect("a list")
            .iter()
            .map(|item| lending::Item {
                id: fitted(&item["id"]),
                count: fitted(&item["count"]),
            })
            .collect(),
        best: (!held["best"].is_null()).then(|| fitted(&held["best"])),
    };
    let function = function.strip_prefix("Shelf::")?.to_string();
    let alone = ["size_mut", "raised_mut", "parts_mut", "best_mut"].contains(&function.as_str());
    let (mut held, given) = if alone {
        (read(x), Value::Null)
    } else {
        (read(&x[0]), x[1].clone())
    };
    Some(Box::new(move || {
        let answer = match function.as_str() {
            "size_mut" => json!(held.size_mut()),
            "byte_mut" => json!(held.byte_mut(size(&given))),
            "item_mut" => json!(held.item_mut(fitted(&given)).map(|held| item(held))),
            "scanned_mut" => {
                let answer = held.scanned_mut(fitted(&given)).map(|held| item(held));
                result(answer, |bad| json!(bad))
            }
            "either_mut" => json!(held.either_mut(given.as_bool().expect("a flag"))),
            "raised_mut" => json!(held.raised_mut()),
            "through_mut" => json!(held.through_mut(size(&given))),
            "parts_mut" => {
                let (first, second) = held.parts_mut();
                json!([first, second])
            }
            "best_mut" => result(held.best_mut().map(|held| *held), |bad| json!(bad)),
            _ => panic!("no answer for {function}"),
        };
        json!([answer, shelf(&held)])
    }))
}

fn ranked_run(function: &str, x: &Value) -> Option<Run> {
    let own: fn(u8) -> u16 = match function {
        "packed" => ranked::packed,
        "wrapped_level" => ranked::wrapped_level,
        "hidden_none" => ranked::hidden_none,
        "same_number" => ranked::same_number,
        "graded" => ranked::graded,
        "stepped" => ranked::stepped,
        "filled_forward" => ranked::filled_forward,
        _ => return None,
    };
    let n = fitted(x);
    Some(Box::new(move || json!(own(n))))
}

fn paths_run(function: &str, x: &Value) -> Option<Run> {
    if function == "failed" {
        let n = fitted(x);
        return Some(Box::new(move || json!(paths::failed(n))));
    }
    let own: fn(u8) -> u8 = match function {
        "quarter" => paths::quarter,
        "quartered" => paths::quartered,
        "spread_out" => paths::spread_out,
        "wrapped_path" => paths::wrapped_path,
        "tagged" => paths::tagged,
        "sized" => paths::sized,
        _ => return None,
    };
    let n = fitted(x);
    Some(Box::new(move || json!(own(n))))
}

fn redefined_run(function: &str, x: &Value) -> Option<Run> {
    let own: fn(u8, u8) -> u8 = match function {
        "lower" => redefined::lower,
        "higher" => redefined::higher,
        "added_to" => redefined::added_to,
        "own_sum" => redefined::own_sum,
        "flipped" => redefined::flipped,
        "negated" => redefined::negated,
        "defaulted" => redefined::defaulted,
        "default_inside" => redefined::default_inside,
        "taken_out" => redefined::taken_out,
        "indexed" => redefined::indexed,
        "dereferenced" => redefined::dereferenced,
        "alike" => redefined::alike,
        "generic_sums" => redefined::generic_sums,
        "three_products" => redefined::three_products,
        "read_back" => redefined::read_back,
        "against_a_byte" => redefined::against_a_byte,
        "compared_with" => redefined::compared_with,
        "asked_for" => redefined::asked_for,
        _ => return None,
    };
    let (a, b) = (fitted(&x[0]), fitted(&x[1]));
    Some(Box::new(move || json!(own(a, b))))
}

fn snaked_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "snaked" => {
            let text = words(x).to_string();
            Box::new(move || json!(snaked::snaked(&text)))
        }
        _ => return None,
    })
}

fn through_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "shelved" => {
            let items = octets(&x[0]);
            let top = (!x[1].is_null()).then(|| fitted(&x[1]));
            Box::new(move || {
                let (rows, top, counts) = through::shelved(&items, top);
                json!([rows, [top, counts]])
            })
        }
        "grouped_by_half" => {
            let items = octets(x);
            Box::new(move || json!(through::grouped_by_half(&items)))
        }
        "ends_changed" => {
            let (items, by) = (octets(&x[0]), fitted(&x[1]));
            Box::new(move || json!(through::ends_changed(items, by)))
        }
        "drained" => {
            let rows: Vec<Vec<u8>> = x.as_array()?.iter().map(octets).collect();
            Box::new(move || json!(through::drained(rows)))
        }
        _ => return None,
    })
}

fn turned_run(function: &str, x: &Value) -> Option<Run> {
    fn low(held: &turned::Low) -> Value {
        match held {
            turned::Low::Bad(n) => json!({"Bad": {"x0": n}}),
            turned::Low::Short => json!("Short"),
        }
    }
    fn high(held: &turned::High) -> Value {
        match held {
            turned::High::Low(held) => json!({"Low": {"x0": low(held)}}),
            turned::High::Full => json!("Full"),
        }
    }
    Some(match function {
        "lifted_up" => {
            let n = fitted(x);
            Box::new(move || outcome(turned::lifted_up(n), |n| json!(n), |held| high(&held)))
        }
        "turned_into" => {
            let n = fitted(x);
            Box::new(move || {
                let (held, half, wide) = turned::turned_into(n);
                json!([high(&held), [half, wide]])
            })
        }
        "ignored" => {
            let n = fitted(x);
            Box::new(move || json!(turned::ignored(n)))
        }
        "method_first" => {
            let (n, by) = (fitted(&x[0]), fitted(&x[1]));
            Box::new(move || outcome(turned::method_first(n, by), |n| json!(n), |held| low(&held)))
        }
        _ => return None,
    })
}

fn spans_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "painted" => {
            let (items, from, to) = (octets(&x[0]), fitted(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || json!(spans::painted(&items, from, to)))
        }
        "copied_in" => {
            let (items, part, at) = (octets(&x[0]), octets(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || json!(spans::copied_in(&items, &part, at)))
        }
        "moved_names" => {
            let all = |held: &Value| -> Vec<String> {
                let held = held.as_array().into_iter().flatten();
                held.map(|text| words(text).to_string()).collect()
            };
            let (names, ends, scope) = (all(&x[0]), all(&x[1][0]), words(&x[1][1]).to_string());
            Box::new(move || json!(spans::moved_names(&names, &ends, &scope)))
        }
        _ => return None,
    })
}

fn blanks_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "tabled" => {
            let held = x[0].as_array()?.iter();
            let (keys, asked): (Vec<u32>, u32) = (held.map(fitted).collect(), fitted(&x[1]));
            Box::new(move || {
                let (value, used, fill, size) = blanks::tabled(&keys, asked);
                json!([value, [used, [fill, size]]])
            })
        }
        "fits_in" => {
            let n = fitted(x);
            Box::new(move || {
                let (small, tested, whole) = blanks::fits_in(n);
                json!([small, [tested, whole]])
            })
        }
        "blanks_in" => {
            let items = octets(&x[0]);
            let held = x[1].as_array()?.iter();
            let texts: Vec<String> = held.map(|text| words(text).to_string()).collect();
            Box::new(move || json!(blanks::blanks_in(&items, &texts)))
        }
        "once_each" => {
            let rows: Vec<Vec<u8>> = x.as_array()?.iter().map(octets).collect();
            Box::new(move || json!(blanks::once_each(rows)))
        }
        _ => return None,
    })
}

fn laid_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "read_wide" => {
            let items = octets(x);
            Box::new(move || json!(laid::read_wide(&items)))
        }
        "written_bytes" => {
            let (n, m) = (fitted(&x[0]), fitted(&x[1]));
            Box::new(move || json!(laid::written_bytes(n, m)))
        }
        "by_method" => {
            let (n, by) = (fitted(&x[0]), fitted(&x[1]));
            Box::new(move || json!(laid::by_method(n, by)))
        }
        "read_later" => {
            let (text, n) = (words(&x[0]).to_string(), fitted(&x[1]));
            Box::new(move || json!(laid::read_later(&text, n)))
        }
        "own_copy" => {
            let n = fitted(x);
            Box::new(move || json!(laid::own_copy(n)))
        }
        "told" => {
            let items = octets(x);
            Box::new(move || json!(laid::told(&items)))
        }
        "drawn_from" => {
            let items = octets(x);
            Box::new(move || json!(laid::drawn_from(&items)))
        }
        _ => return None,
    })
}

fn circles_run(function: &str, x: &Value) -> Option<Run> {
    fn rule(held: &Value) -> circles::Rule {
        let sub = held["sub"].as_array().into_iter().flatten();
        let next = Some(&held["next"]).filter(|next| !next.is_null());
        circles::Rule {
            id: fitted(&held["id"]),
            sub: sub.map(rule).collect(),
            next: next.map(|next| Box::new(rule(next))),
        }
    }
    Some(match function {
        "sorted_by_tree" => {
            let items = octets(x);
            Box::new(move || json!(circles::sorted_by_tree(items.try_into().expect("eight"))))
        }
        "ruled" => {
            let (items, asked) = (octets(&x[0]), fitted(&x[1]));
            Box::new(move || {
                let (total, found, chain, same) =
                    circles::ruled(items.try_into().expect("three"), asked);
                json!([total, [found, [chain, same]]])
            })
        }
        "rule_sums" => {
            let held = rule(x);
            Box::new(move || json!(circles::rule_sums(held)))
        }
        "rule_walks" => {
            let held = rule(x);
            Box::new(move || {
                let (depth, last, large, sum) = circles::rule_walks(held);
                json!([depth, [last, [large, sum]]])
            })
        }
        "rule_loops" => {
            let held = rule(x);
            Box::new(move || {
                let (most, ids) = circles::rule_loops(held);
                json!([most, ids])
            })
        }
        _ => return None,
    })
}

fn asked_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "laid_on" => {
            let rows: Vec<Vec<u8>> = x[0].as_array()?.iter().map(octets).collect();
            let top = Some(&x[1][0]).filter(|top| !top.is_null()).map(fitted);
            let n = fitted(&x[1][1]);
            Box::new(move || {
                let (done, rows, top) = asked::laid_on(rows, top, n);
                json!([outcome(done, |()| json!({}), |why| json!(why)), [rows, top]])
            })
        }
        "step_down" => {
            let (mut v, i) = (octets(&x[0]), fitted(&x[1]));
            Box::new(move || {
                let found = asked::step_down(&mut v, i);
                json!([found, v])
            })
        }
        "hex_and_back" => {
            let (input, size) = (octets(&x[0]), fitted(&x[1]));
            Box::new(move || {
                let input = input.try_into().expect("four");
                let (written, text, same, word) = asked::hex_and_back(input, size);
                let written = outcome(
                    written,
                    |n| json!(n),
                    |fault| match fault {
                        asked::Fault::Small => json!("Small"),
                        asked::Fault::Odd(at, byte) => json!({"Odd": {"x0": at, "x1": byte}}),
                    },
                );
                json!([written, [text, [same, word]]])
            })
        }
        "byte_texts" => {
            let (input, n) = (octets(&x[0]), fitted(&x[1]));
            Box::new(move || {
                let (kind, item, same, line) = asked::byte_texts(&input, n);
                json!([kind, [item, [same, line]]])
            })
        }
        "named_input" => {
            let (one, two, other) = (fitted(&x[0][0]), fitted(&x[0][1]), fitted(&x[1]));
            Box::new(move || {
                let (one, two, other) = asked::named_input((one, two), other);
                json!([one, [two, other]])
            })
        }
        _ => return None,
    })
}

fn counted_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "count_u8" => {
            let (a, b, k) = (fitted(&x[0]), fitted(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || {
                let (same, held, counts, over) = counted::count_u8(a, b, k);
                json!([same, [held, [counts, over]]])
            })
        }
        "strict_u8" => {
            let (kind, a, b) = (fitted(&x[0]), fitted(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || json!(counted::strict_u8(kind, a, b)))
        }
        "count_i8" => {
            let (a, b, k) = (fitted(&x[0]), fitted(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || {
                let (same, held, counts, over) = counted::count_i8(a, b, k);
                json!([same, [held, [counts, over]]])
            })
        }
        "strict_i8" => {
            let (kind, a, b) = (fitted(&x[0]), fitted(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || json!(counted::strict_i8(kind, a, b)))
        }
        "count_i64" => {
            let (a, b, k) = (fitted(&x[0]), fitted(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || {
                let (same, held, counts, over) = counted::count_i64(a, b, k);
                json!([same, [held, [counts, over]]])
            })
        }
        "strict_i64" => {
            let (kind, a, b) = (fitted(&x[0]), fitted(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || json!(counted::strict_i64(kind, a, b)))
        }
        "count_u64" => {
            let (a, b, k) = (fitted(&x[0]), fitted(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || {
                let (same, held, counts, over) = counted::count_u64(a, b, k);
                json!([same, [held, [counts, over]]])
            })
        }
        "strict_u64" => {
            let (kind, a, b) = (fitted(&x[0]), fitted(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || json!(counted::strict_u64(kind, a, b)))
        }
        "only_signed" => {
            let (a, b, n) = (fitted(&x[0]), fitted(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || {
                let (same, held, counts, is) = counted::only_signed(a, b, n);
                json!([same, [held, [counts, is]]])
            })
        }
        "only_unsigned" => {
            let (kind, a, b) = (fitted(&x[0]), fitted(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || {
                let (one, next, power, many, middle) = counted::only_unsigned(kind, a, b);
                json!([one, [next, [power, [many, middle]]]])
            })
        }
        _ => return None,
    })
}

fn expanded_run(function: &str, x: &Value) -> Option<Run> {
    Some(match function {
        "by_macros" => {
            let (a, b) = (fitted(&x[0]), fitted(&x[1]));
            Box::new(move || {
                let (half, top, both) = expanded::by_macros(a, b);
                json!([half, [top, both]])
            })
        }
        "by_breaks" => {
            let (n, v) = (fitted(&x[0]), array(&x[1]));
            Box::new(move || {
                let (first, second, third) = expanded::by_breaks(n, v);
                json!([first, [second, third]])
            })
        }
        "by_token" => {
            let (kind, n) = (fitted(&x[0]), fitted(&x[1]));
            Box::new(move || json!(expanded::by_token(kind, n)))
        }
        "by_constant" => {
            let c = fitted(x);
            Box::new(move || json!(expanded::by_constant(c)))
        }
        "by_table" => {
            let n = fitted(x);
            Box::new(move || json!(expanded::by_table(n)))
        }
        "prefix" => {
            let (a, b) = (fitted(&x[0]), fitted(&x[1]));
            Box::new(move || json!(expanded::prefix(a, b)))
        }
        _ => return None,
    })
}

fn array<const N: usize>(x: &Value) -> [u8; N] {
    let held: Vec<u8> = x.as_array().expect("a list").iter().map(fitted).collect();
    held.try_into().expect("a list of this length")
}

fn called_run(function: &str, x: &Value) -> Option<Run> {
    let one = |x: &Value| x.as_str().expect("a letter").chars().next().expect("one");
    Some(match function {
        "chosen_by" => {
            let (v, n) = (array(&x[0]), fitted(&x[1]));
            Box::new(move || {
                let (kept, last, point, found) = called::chosen_by(v, n);
                json!([kept, [last, [point, found]]])
            })
        }
        "parted_by" => {
            let (v, n) = (array(&x[0]), fitted(&x[1]));
            Box::new(move || {
                let (held, split, runs, is) = called::parted_by(v, n);
                json!([held, [split, [runs, is]]])
            })
        }
        "changed" => {
            let (v, n) = (array(&x[0]), fitted(&x[1]));
            Box::new(move || json!(called::changed(v, n)))
        }
        "queued" => {
            let (v, n) = (array(&x[0]), fitted(&x[1]));
            Box::new(move || {
                let (queue, front, back) = called::queued(v, n);
                json!([queue, [front, back]])
            })
        }
        "put" => {
            let (o, n) = (x[0].as_u64().map(|_| fitted(&x[0])), fitted(&x[1]));
            Box::new(move || {
                let (held, before, other) = called::put(o, n);
                json!([held, [before, other]])
            })
        }
        "edited_text" => {
            let (s, n) = (words(&x[0]).to_string(), fitted(&x[1]));
            Box::new(move || json!(called::edited_text(&s, n)))
        }
        "cut_letter" => {
            let (s, n) = (words(&x[0]).to_string(), fitted(&x[1]));
            Box::new(move || {
                let (s, c) = called::cut_letter(&s, n);
                json!([s, c.to_string()])
            })
        }
        "split_up" => {
            let s = words(x).to_string();
            Box::new(move || json!(called::split_up(&s)))
        }
        "letters_of" => {
            let (c, n, b) = (one(&x[0]), fitted(&x[1][0]), fitted(&x[1][1]));
            Box::new(move || {
                let (from, digit, is, at) = called::letters_of(c, n, b);
                json!([from, [digit, [is, at.to_string()]]])
            })
        }
        "digit_of" => {
            let (n, base) = (fitted(&x[0]), fitted(&x[1]));
            Box::new(move || in_list(move || json!(called::digit_of(n, base))))
        }
        _ => return None,
    })
}

fn waited<T>(future: impl Future<Output = T>) -> T {
    let runtime = tokio::runtime::Builder::new_current_thread().build();
    runtime.expect("a runtime").block_on(future)
}

fn awaited_run(function: &str, x: &Value) -> Option<Run> {
    if function == "one_by_one" {
        let (n, v) = (fitted(&x[0]), array(&x[1]));
        return Some(Box::new(move || json!(waited(awaited::one_by_one(n, v)))));
    }
    let own = ["kept_futures", "both", "tried", "downward", "copied"];
    if !own.contains(&function) {
        return None;
    }
    let n = fitted(x);
    Some(match function {
        "kept_futures" => Box::new(move || json!(waited(awaited::kept_futures(n)))),
        "both" => Box::new(move || json!(waited(awaited::both(n)))),
        "tried" => Box::new(move || {
            waited(awaited::tried(n)).map_or_else(
                |bad| json!({"error": {"x0": bad}}),
                |x| json!({"ok": {"x0": x}}),
            )
        }),
        "downward" => Box::new(move || json!(waited(awaited::downward(n)))),
        "copied" => Box::new(move || json!(waited(awaited::copied(n)))),
        _ => return None,
    })
}

const RUNNERS: [fn(&str, &Value) -> Option<Run>; 41] = [
    views_run,
    order_run,
    holding_run,
    lending_run,
    redefined_run,
    paths_run,
    ranked_run,
    pathed_run,
    awaited_run,
    called_run,
    expanded_run,
    counted_run,
    asked_run,
    circles_run,
    laid_run,
    blanks_run,
    spans_run,
    turned_run,
    through_run,
    snaked_run,
    given_run,
    fared_run,
    failing_run,
    stepped_run,
    reached_run,
    taken_run,
    letters_run,
    finds_run,
    blanket_run,
    marks_run,
    meters_run,
    kept_run,
    memory_run,
    keyed_run,
    again_run,
    broad_run,
    wide_run,
    traits_run,
    generic_run,
    searches_run,
    ranges_run,
];

fn within(function: &str, x: &Value) -> Option<Value> {
    let mut runners = RUNNERS.iter();
    if let Some(run) = runners.find_map(|held| held(function, x)) {
        return Some(caught(catch_unwind(run)));
    }
    let run: Run = match function {
        "weighed" => {
            let bits = four(x);
            Box::new(move || json!(bounds::weighed(bits)))
        }
        "mixed" => {
            let state: [u8; 3] = octets(&x[0]).try_into().expect("three bytes");
            let n = fitted(&x[1]);
            Box::new(move || json!(bounds::mixed(state, n)))
        }
        "padded" => {
            let (text, size) = (words(&x[0]).to_string(), fitted(&x[1]));
            Box::new(move || json!(bounds::padded(text, size)))
        }
        "checksum" => {
            let data = octets(x);
            Box::new(move || json!(bounds::checksum(data.as_slice())))
        }
        "Gauge::double" => {
            use readings::Source;
            let (step, n) = (fitted(&x[0]["step"]), fitted(&x[1]));
            Box::new(move || json!(readings::Gauge { step }.double(n)))
        }
        "Tone::fmt" => {
            use printed::Tone;
            let held = &x[0];
            let tone = if let Some(low) = held.get("Low") {
                Tone::Low(fitted(&low["x0"]))
            } else if let Some(high) = held.get("High") {
                Tone::High {
                    by: fitted(&high["by"]),
                }
            } else {
                Tone::Off
            };
            let before = words(&x[1]).to_string();
            Box::new(move || json!([{"ok": {"x0": {}}}, format!("{before}{tone}")]))
        }
        "table" => {
            let (xs, wide) = (numbers(&x[0]), fitted(&x[1]));
            Box::new(move || json!(printed::table(&xs, wide)))
        }
        "halves" => {
            let (text, at) = (words(&x[0]).to_string(), size(&x[1]));
            Box::new(move || json!(printed::halves(&text, at)))
        }
        "ends" => {
            let xs = numbers(x);
            Box::new(move || json!([printed::ends(&xs)]))
        }
        "port" => {
            let text = words(x).to_string();
            Box::new(move || result(readings::port(&text), |_| json!({})))
        }
        "signed" => {
            let text = words(x).to_string();
            Box::new(move || json!([readings::signed(&text)]))
        }
        "squares" => {
            let (low, high) = (fitted(&x[0]), fitted(&x[1]));
            Box::new(move || json!(readings::squares(low, high)))
        }
        "named" => {
            let n = fitted(x);
            Box::new(move || json!(readings::named(n)))
        }
        "picked" => {
            let held = |x: &Value| (!x.is_null()).then(|| fitted(x));
            let (left, right) = (held(&x[0]), held(&x[1]));
            Box::new(move || json!(readings::picked(left, right)))
        }
        "wrapped" => {
            let n = whole(x);
            Box::new(move || json!(readings::wrapped(n)))
        }
        "halved" => {
            let n = fitted(x);
            Box::new(move || result(bounds::halved(n), |bad| json!(bad)))
        }
        "greeted" => {
            let name = words(x).to_string();
            Box::new(move || json!(bounds::greeted(name)))
        }
        "share" => {
            let (total, parts) = (fitted(&x[0]), fitted(&x[1]));
            Box::new(move || json!(bounds::share(total, parts)))
        }
        _ => return None,
    };
    Some(caught(catch_unwind(run)))
}

fn over(function: &str, x: &Value) -> Option<Value> {
    if let Some(answer) = within(function, x) {
        return Some(answer);
    }
    if function == "chosen" {
        let (held, k) = (x[0].as_i64(), whole(&x[1]));
        return Some(caught(catch_unwind(|| json!(closures::chosen(held, k)))));
    }
    let phrase: Option<fn(&str, &str) -> Value> = match function {
        "pieces" => Some(|a, b| json!(phrases::pieces(a, b))),
        "cut" => Some(|a, b| {
            let (last, first) = phrases::cut(a, b);
            json!([last, first])
        }),
        "letters" => Some(|a, b| json!(phrases::letters(a, b))),
        "label" => return Some(json!(phrases::label(words(&x[0]), whole(&x[1])))),
        "balanced" => return Some(json!(loops::balanced(words(x)))),
        "parted" => return Some(json!(passed::parted(words(x)))),
        "runs" => return Some(json!(loops::runs(words(x)))),
        "gcd" => return Some(json!(loops::gcd(fitted(&x[0]), fitted(&x[1])))),
        "digits" => return Some(json!(loops::digits(fitted(&x[0]), fitted(&x[1])))),
        "numbered" => return Some(json!(phrases::numbered(words(x)))),
        _ => None,
    };
    if let Some(run) = phrase {
        return Some(run(words(&x[0]), words(&x[1])));
    }
    let run: fn(&[i64], i64) -> Value = match function {
        "kept" => |xs, k| json!(closures::kept(xs, k)),
        "searched" => |xs, k| json!(closures::searched(xs, k)),
        "located" => |xs, k| json!(closures::located(xs, k)),
        "signs" => |xs, k| json!(closures::signs(xs, k)),
        "trail" => |xs, k| json!(closures::trail(xs, k)),
        "mapped" => |xs, k| json!(passed::mapped(xs, k)),
        "paired" => |xs, k| json!(passed::paired(xs, k)),
        "edited" => |xs, k| json!(loops::edited(xs, k)),
        "total" => |xs, k| json!(closures::total(xs, k)),
        _ => return None,
    };
    let (xs, k) = (numbers(&x[0]), whole(&x[1]));
    Some(caught(catch_unwind(|| run(&xs, k))))
}

fn rust(function: &str, x: &Value) -> Value {
    if let Some(answer) = changing(function, x).or_else(|| over(function, x)) {
        return answer;
    }
    match function {
        "midpoint" => {
            let (low, high) = (small(&x[0]), small(&x[1]));
            caught(catch_unwind(|| json!(basics::midpoint(low, high))))
        }
        "sign" => json!(basics::sign(whole(x))),
        "capped" => {
            let (xs, most) = (numbers(&x[0]), whole(&x[1]));
            listed(catch_unwind(|| basics::capped(&xs, most)))
        }
        "grade" => {
            let (v, y) = (x[0].as_i64(), small(&x[1]));
            caught(catch_unwind(|| json!(patterns::grade(v, y))))
        }
        "pair" => {
            let p = (whole(&x[0][0]), x[0][1] == json!(true));
            json!(patterns::pair(p, x[1].as_i64()))
        }
        "attempt" => {
            let (v, y) = (x[0].as_i64(), whole(&x[1]));
            listed(catch_unwind(|| patterns::attempt(v, y)))
        }
        "mix" => {
            let part = |at: usize| u32::try_from(whole(&x[at])).expect("32 bits");
            json!(bits::mix(part(0), part(1)))
        }
        "shifts" => {
            let (a, by) = (small(&x[0]), whole(&x[1]));
            caught(catch_unwind(|| json!(bits::shifts(a, by))))
        }
        "masks" => {
            let a = i8::try_from(whole(&x[0])).expect("8 bits");
            let b = u8::try_from(whole(&x[1][0])).expect("8 bits");
            json!(bits::masks(a, b, x[1][1] == json!(true)))
        }
        "host" => json!([text::host(words(x))]),
        "masked" => json!(text::masked(words(&x[0]), size(&x[1]))),
        "score" => {
            let (c, name) = (words(&x[0]).chars().next().expect("a letter"), words(&x[1]));
            caught(catch_unwind(|| json!(text::score(c, name))))
        }
        "middle" => {
            let (text, from, to) = (words(&x[0]), size(&x[1][0]), size(&x[1][1]));
            caught(catch_unwind(|| json!(text::middle(text, from, to))))
        }
        "words" => {
            let list: Vec<i32> = numbers(&x[0])
                .into_iter()
                .map(|n| small(&json!(n)))
                .collect();
            let n = size(&x[1]);
            caught(catch_unwind(|| json!(text::words(&list, n))))
        }
        "placed" => {
            let (xs, at) = (numbers(&x[0]), size(&x[1]));
            caught(catch_unwind(|| json!(lists::placed(xs, at))))
        }
        "area" => {
            let (p, s) = (point(&x[0]), shape(&x[1]));
            caught(catch_unwind(|| json!(structures::area(p, &s))))
        }
        "turn" => shown(&structures::turn(shape(&x[0]), small(&x[1]))),
        "Point::norm" => json!(point(&x[0]).norm(whole(&x[1]))),
        _ => panic!("no answer for {function}"),
    }
}

fn piped(mut command: Command, inputs: &str) -> String {
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("{command:?}: {e}"));
    let mut stdin = child.stdin.take().expect("a pipe");
    stdin.write_all(inputs.as_bytes()).expect("the inputs");
    drop(stdin);
    let output = child.wait_with_output().expect("an answer");
    assert!(output.status.success(), "{command:?}: {}", output.status);
    String::from_utf8(output.stdout).expect("text")
}

fn answers(dir: &Path, file: &str, function: &str, inputs: &str) -> String {
    let root = root();
    match file.rsplit_once('.').map(|(_, end)| end) {
        Some("rs") => {
            let given: Value = serde_json::from_str(inputs).expect("the inputs");
            let (name, list) = given
                .as_object()
                .and_then(|held| held.iter().next())
                .expect("one");
            let list = list.as_array().expect("a list");
            let list: Vec<Value> = list.iter().map(|x| rust(function, x)).collect();
            json!({ name: list }).to_string()
        }
        Some("py") => {
            let mut command = Command::new("python3");
            command.arg("-B").arg(root.join("answers.py"));
            command.arg(root.join(file)).arg(function);
            piped(command, inputs)
        }
        _ => {
            let folder = root.join(file);
            let folder = folder.parent().expect("a folder");
            let built = dir.join("answers");
            let status = Command::new("go")
                .args(["build", "-o"])
                .arg(&built)
                .args(["code.go", "answers.go"])
                .current_dir(folder)
                .status()
                .expect("go runs");
            assert!(status.success(), "go build in {}", folder.display());
            let mut command = Command::new(built);
            command.arg(function);
            piped(command, inputs)
        }
    }
}

fn check(dir: &Path, spec: &str, more: &[&str]) -> String {
    let output = Command::new(env!("CARGO_BIN_EXE_formal"))
        .current_dir(dir)
        .args(["check", spec])
        .args(more)
        .env("PROOF_CACHE_DIR", dir.join("cache"))
        .env("FORMAL_RESULTS_DIR", dir.join("results"))
        .output()
        .expect("formal runs");
    String::from_utf8(output.stdout).expect("text") + &String::from_utf8_lossy(&output.stderr)
}

fn compared(file: &str, function: &str) -> Option<String> {
    let dir = tempfile::tempdir().expect("a temporary directory");
    let dir = dir.path();
    let (folder, code) = file.split_once('/').expect("a folder");
    let end = code.trim_start_matches("code.");
    let spec = format!("{end}_{}.lean", function.replace("::", "_"));
    fs::copy(root().join(folder).join(&spec), dir.join(&spec)).expect("the spec");
    fs::copy(root().join(file), dir.join(code)).expect("the code");
    let said = check(dir, &spec, &["--inputs", "inputs.json"]);
    let Ok(inputs) = fs::read_to_string(dir.join("inputs.json")) else {
        return Some(format!("{file} {function} has no inputs\n{said}"));
    };
    let answers = answers(dir, file, function, &inputs);
    fs::write(dir.join("answers.json"), answers).expect("writable");
    let said = check(dir, &spec, &["--answers", "answers.json"]);
    let matched = format!("matches {code} {}", function.replace("::", "."));
    (!said.contains(&matched)).then(|| format!("{file} {function}\n{said}"))
}

fn each_model_gives_the_answers_of_the_code(folder: &str) {
    let project = Paths::from_env().lean_project_dir;
    if !project.join("lakefile.toml").is_file() || !project.join(".lake").is_dir() {
        return;
    }
    panic::set_hook(Box::new(|info| {
        let place = info.location().map_or("", |place| place.file());
        if !place.contains("fixtures/model") {
            eprintln!("{info}");
        }
    }));
    let cases = fs::read_to_string(root().join("cases.toml")).expect("the cases");
    let cases: toml::Table = cases.parse().expect("a list of cases");
    let part = |case: &toml::Value, name: &str| case[name].as_str().expect("text").to_string();
    let cases: Vec<(String, String)> = cases["case"]
        .as_array()
        .expect("a list")
        .iter()
        .map(|case| (part(case, "file"), part(case, "function")))
        .filter(|(file, _)| file.starts_with(folder))
        .collect();
    assert!(!cases.is_empty(), "no case in {folder}");
    let next = AtomicUsize::new(0);
    let wrong = Mutex::new(Vec::new());
    let turn = TURN.lock().expect("no folder panics in its turn");
    thread::scope(|scope| {
        for _ in 0..WORKERS {
            scope.spawn(|| {
                while let Some((file, function)) = cases.get(next.fetch_add(1, Ordering::Relaxed)) {
                    let said = catch_unwind(|| compared(file, function))
                        .unwrap_or_else(|_| Some(format!("{file} {function} panicked")));
                    wrong.lock().expect("no worker panics").extend(said);
                }
            });
        }
    });
    drop(turn);
    let wrong = wrong.into_inner().expect("no worker panics");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

macro_rules! folders {
    ($($folder:ident),*) => {
        mod models {
            $(#[test]
            fn $folder() {
                super::each_model_gives_the_answers_of_the_code(concat!(stringify!($folder), "/"));
            })*

            #[test]
            fn each_folder_has_a_test() {
                let folders = std::fs::read_dir(super::root()).expect("the samples");
                for folder in folders.map(|folder| folder.expect("readable")) {
                    let name = folder.file_name().into_string().expect("a name");
                    let tested = [$(stringify!($folder)),*].contains(&name.as_str());
                    assert!(tested || folder.path().is_file(), "{name}");
                }
            }
        }
    };
}

folders!(
    again, basics, bits, bounds, broad, changes, closures, errors, awaited, called, expanded,
    counted, asked, circles, laid, blanks, spans, turned, through, snaked, given, fared, failing,
    reached, taken, letters, finds, blanket, marks, meters, kept, memory, ranges, searches,
    generic, inner, keyed, lists, loops, named, outcomes, passed, pathed, paths, ranked, redefined,
    lending, holding, patterns, phrases, pointers, printed, readings, structures, text, traits,
    views, order, wide
);
