//! The functions of a spec that are compared with code.

use std::{
    collections::HashMap,
    fs,
    path::{
        Component,
        Path,
        PathBuf,
    },
};

use super::{
    LeanSpec,
    blanked,
    draw::{
        DRAW_HELPERS,
        DRAW_IMPORT,
        DRAWS,
        NUMERAL_HELPERS,
        type_helpers,
    },
    explore::{
        EXPLORATION_IMPORT,
        WALK_SOURCE,
    },
    imports::import_lines,
    machine::{
        Machine,
        STATE_BUDGET,
    },
    mutation::MUTATE_SOURCE,
    syntax::{
        code_line_pattern,
        doc_comment_pattern,
        documented_pattern,
    },
};
use crate::{
    lean_text::imports,
    proof_cache::{
        lean_spec_answers_key,
        lean_spec_match_key,
        sha256_hex,
    },
    specs::SpecError,
};

/// What starts each line the evaluation prints, before the function and its answers.
pub const COMPARE_MARK: &str = "formal-compare";

pub(super) const EVALUATION_IMPORT: &str = "Lean.Data.Json";

const COMPARE_HELPERS: [&str; 2] = [ENCODING, DRAW_HELPERS];

const LEFT_OUT_MARK: &str = "formal-left-out";

const UNSEEDED_MARK: &str = "formal-unseeded";

const REFUSED_MARK: &str = "formal-refused";

const REFUSED: usize = 1000;

pub(super) const ENCODING: &str = "namespace FormalCompare
scoped instance (priority := high) : Lean.ToJson Char := ⟨fun c => Lean.Json.str (String.singleton c)⟩
scoped instance (priority := high) : Lean.ToJson (List Char) := ⟨fun s => Lean.Json.str (String.ofList s)⟩
scoped instance (priority := high) : Lean.ToJson Float := ⟨fun x => match Lean.JsonNumber.fromFloat? x with
  | .inl said => Lean.Json.str said
  | .inr _ => Lean.Json.str s!\"formal-float:{x.toBits}\"⟩
end FormalCompare";

const FLOAT_MARK: &str = "formal-float:";

fn reaches_a_bound(integers: &[&str], numbers: &[String]) -> bool {
    let bounds: Vec<String> = integers
        .iter()
        .filter_map(|integer| Some((integer.get(..1)?, integer.get(1..)?.parse().ok()?)))
        .flat_map(|(sign, bits): (&str, u32)| {
            if sign == "u" {
                vec![(u128::MAX >> (128 - bits)).to_string()]
            } else {
                vec![
                    (i128::MIN >> (128 - bits)).to_string(),
                    (i128::MAX >> (128 - bits)).to_string(),
                ]
            }
        })
        .collect();
    numbers.iter().any(|number| bounds.contains(number))
}

fn integers_in(value: &serde_json::Value) -> Vec<String> {
    match value {
        serde_json::Value::Number(number) if !number.is_f64() => vec![number.to_string()],
        serde_json::Value::Array(items) => items.iter().flat_map(integers_in).collect(),
        serde_json::Value::Object(fields) => fields.values().flat_map(integers_in).collect(),
        _ => Vec::new(),
    }
}

pub(super) fn of_bits(float: f64) -> String {
    format!("Float.ofBits {}", float.to_bits())
}

pub(super) fn from_lean<T: serde::de::DeserializeOwned>(printed: &str) -> serde_json::Result<T> {
    let mut value = serde_json::from_str(printed.trim_end())?;
    read_floats(&mut value);
    serde_json::from_value(value)
}

fn read_floats(value: &mut serde_json::Value) {
    match value {
        serde_json::Value::String(text) => {
            let bits = text
                .strip_prefix(FLOAT_MARK)
                .and_then(|bits| bits.parse().ok());
            if let Some(bits) = bits {
                *value = f64::from_bits(bits).into();
            }
        }
        serde_json::Value::Array(values) => values.iter_mut().for_each(read_floats),
        serde_json::Value::Object(fields) => fields.values_mut().for_each(read_floats),
        _ => {}
    }
}

/// A function of the spec that names the code it describes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Compared {
    /// The function, as `<namespace>.<name>`.
    pub function: String,
    /// What the `code:` line of its doc comment says.
    pub code: String,
    /// What formal read of the code, or why it could not.
    pub read: Result<Code, String>,
}

impl Compared {
    /// Whether the file of the code still reads as it did when the spec loaded.
    #[must_use]
    pub fn unchanged(&self) -> bool {
        self.read.as_ref().is_ok_and(|code| {
            fs::read_to_string(&code.path).is_ok_and(|source| sha256_hex(&source) == code.digest)
        })
    }
}

/// The code a `code:` line names, as formal read it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Code {
    /// The file, found from the directory of the spec upward.
    pub path: PathBuf,
    /// The function, as the `code:` line names it.
    pub name: String,
    /// The digest of the whole file.
    pub digest: String,
    /// What formal read of the function.
    pub function: formal_code::Function,
}

/// The inputs of a compared function, and the spec's answer to each.
#[derive(Clone, Debug, PartialEq, serde::Deserialize, serde::Serialize)]
pub struct Evaluated {
    /// The function, as `<namespace>.<name>`.
    pub function: String,
    /// What the `code:` line of its doc comment says.
    pub code: String,
    /// The inputs, as JSON.
    pub inputs: Vec<serde_json::Value>,
    /// The spec's answer to each input, in the same order.
    pub answers: Vec<serde_json::Value>,
    /// The changes of the function that no input formal found tells apart, by index, when the
    /// search answered.
    #[serde(default)]
    pub same: Option<Vec<u32>>,
    /// How many numbers of `<name>.valid` seed no input, past the first [`SEEDS`].
    #[serde(default)]
    pub left_out: u32,
    /// The types of the inputs that get no edge value and no constant of the code, because Lean
    /// rejected what formal derives for them.
    #[serde(default)]
    pub unseeded: Vec<String>,
    /// The inputs formal drew that `<name>.valid` refused, when it refused some.
    #[serde(default)]
    pub refused: Option<Refused>,
}

/// The drawn inputs that `<name>.valid` keeps from the comparison.
#[derive(Clone, Debug, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Refused {
    /// How many `<name>.valid` refused.
    pub count: usize,
    /// How many formal drew.
    pub drawn: usize,
    /// One of the refused inputs, with a constant of the code when one holds it.
    pub example: serde_json::Value,
}

/// Advice about one function or property of the spec, which fails nothing.
#[derive(Clone, Debug, PartialEq, Eq, serde::Deserialize, serde::Serialize)]
pub struct Advice {
    /// The function or the property.
    pub subject: String,
    /// What formal found.
    pub said: String,
}

/// The first input on which the code and the spec disagree.
#[derive(Clone, Debug, PartialEq)]
pub struct Difference {
    /// The function, as `<namespace>.<name>`.
    pub function: String,
    /// The input.
    pub input: serde_json::Value,
    /// What the spec answers.
    pub spec: serde_json::Value,
    /// What the code answers.
    pub code: serde_json::Value,
}

impl Evaluated {
    /// The first input whose answer from the code is not the spec's answer.
    #[must_use]
    pub fn first_difference(&self, code: &[serde_json::Value]) -> Option<Difference> {
        self.inputs
            .iter()
            .zip(&self.answers)
            .zip(code)
            .find(|((_, spec), code)| !same_json(spec, code))
            .map(|((input, spec), code)| Difference {
                function: self.function.clone(),
                input: input.clone(),
                spec: spec.clone(),
                code: code.clone(),
            })
    }
}

/// Whether `number` is a way to write `value`. An integer writes it with its exact digits, or with
/// its shortest digits and zeros after them, as JavaScript does.
fn writes(number: &serde_json::Number, value: f64) -> bool {
    if number.is_f64() {
        return number.as_f64() == Some(value);
    }
    let value = value + 0.0;
    let text = number.to_string();
    value.fract() == 0.0 && (text == format!("{value}") || text == format!("{value:.0}"))
}

/// Whether the code answers what the spec does: a float of the spec by its value, and an integer
/// by every digit. An integer of the spec never equals a float of the code.
#[must_use]
pub fn same_json(spec: &serde_json::Value, code: &serde_json::Value) -> bool {
    use serde_json::Value;
    match (spec, code) {
        (Value::Number(spec), Value::Number(code)) => {
            spec == code || spec.is_f64() && spec.as_f64().is_some_and(|value| writes(code, value))
        }
        (Value::Array(spec), Value::Array(code)) => {
            spec.len() == code.len() && spec.iter().zip(code).all(|(a, b)| same_json(a, b))
        }
        (Value::Object(spec), Value::Object(code)) => {
            spec.len() == code.len()
                && spec
                    .iter()
                    .all(|(key, a)| code.get(key).is_some_and(|b| same_json(a, b)))
        }
        _ => spec == code,
    }
}

pub(super) fn compared_functions(
    path: &Path,
    text: &str,
    namespace: &str,
    defined: &HashMap<&str, bool>,
    machine: Option<&Machine>,
) -> Result<Vec<Compared>, SpecError> {
    let mut compared = Vec::new();
    for found in doc_comment_pattern().captures_iter(text) {
        let Some(code_line) = code_line_pattern().captures(&found[1]) else {
            continue;
        };
        let after = found.get(0).map_or("", |whole| &text[whole.end()..]);
        let name = documented_pattern()
            .captures(after)
            .and_then(|documented| documented.get(1))
            .map(|name| name.as_str());
        let name = match name.map(|name| (name, defined.get(name))) {
            Some((_, None)) => continue,
            Some((name, Some(true))) => name,
            _ => {
                return Err(SpecError::UncomparableCode {
                    path: path.to_path_buf(),
                    line: format!("code: {}", &code_line[1]),
                });
            }
        };
        if let Some(machine) = machine.filter(|_| name == "step") {
            if machine.actions.is_none() {
                return Err(SpecError::NoReplayActions(path.to_path_buf()));
            }
            compared.push(Compared {
                function: format!("{namespace}.run"),
                code: code_line[1].to_string(),
                read: read_code(path, &code_line[1]),
            });
            continue;
        }
        let function = format!("{namespace}.{name}");
        if defined.get(format!("{name}.inputs").as_str()) != Some(&true) {
            return Err(SpecError::NoInputs {
                path: path.to_path_buf(),
                function,
            });
        }
        compared.push(Compared {
            function,
            code: code_line[1].to_string(),
            read: read_code(path, &code_line[1]),
        });
    }
    Ok(compared)
}

fn read_code(spec: &Path, line: &str) -> Result<Code, String> {
    let Some((file, name)) = line.split_once([' ', '\t']) else {
        return Err(format!("`{line}` names no function"));
    };
    let name = name.trim();
    let leaves = Path::new(file)
        .components()
        .any(|part| !matches!(part, Component::Normal(_) | Component::CurDir));
    if leaves {
        return Err(format!(
            "{file} is not a path below a directory of the spec"
        ));
    }
    let path = spec
        .ancestors()
        .skip(1)
        .map(|directory| directory.join(file))
        .find(|path| path.is_file())
        .ok_or_else(|| format!("no file {file} next to the spec or above it"))?;
    let source = fs::read_to_string(&path).map_err(|_| format!("{file} is not text"))?;
    let function = formal_code::read(file, &source, name).map_err(|unread| match unread {
        formal_code::Unread::Language => format!("formal has no grammar for {file}"),
        formal_code::Unread::Name => format!("{file} defines no function {name}"),
    })?;
    Ok(Code {
        digest: sha256_hex(&source),
        path,
        name: name.to_string(),
        function,
    })
}

fn evaluation_of(function: &str) -> String {
    format!(
        "open FormalCompare in\n#eval IO.println (\"{COMPARE_MARK} {function} \" ++ \
         (Lean.toJson ((_root_.{function}.formal_drawn).map fun input => (input, _root_.{function} input))).compress)"
    )
}

/// The answers the evaluation of `compared` printed, one per function.
///
/// # Errors
///
/// What is wrong, when a function printed no line, more than one, or a line
/// that is not a JSON list of `[input, answer]` pairs.
pub fn read_evaluation(compared: &[&Compared], printed: &[&str]) -> Result<Vec<Evaluated>, String> {
    let printed: Vec<&str> = printed.iter().flat_map(|said| said.split('\n')).collect();
    compared
        .iter()
        .map(
            |Compared {
                 function,
                 code,
                 read,
                 ..
             }| {
                let mark = format!("{COMPARE_MARK} {function} ");
                let lines: Vec<&str> = printed
                    .iter()
                    .filter_map(|line| line.strip_prefix(&mark))
                    .collect();
                let [line] = lines.as_slice() else {
                    return Err(format!(
                        "the evaluation printed {} answers for {function}, not one",
                        lines.len()
                    ));
                };
                let pairs: Vec<(serde_json::Value, serde_json::Value)> =
                    from_lean(line).map_err(|e| {
                        format!(
                            "the evaluation of {function} printed something else than pairs: {e}"
                        )
                    })?;
                let (inputs, answers) = pairs.into_iter().unzip();
                let mark = format!("{LEFT_OUT_MARK} _root_.{function}.valid ");
                let left_out = printed
                    .iter()
                    .find_map(|line| line.strip_prefix(&mark)?.trim_end().parse().ok())
                    .unwrap_or(0);
                let mark = format!("{UNSEEDED_MARK} {function} ");
                let unseeded = printed
                    .iter()
                    .find_map(|line| serde_json::from_str(line.strip_prefix(&mark)?).ok())
                    .unwrap_or_default();
                let mark = format!("{REFUSED_MARK} {function} ");
                let refused = printed
                    .iter()
                    .find_map(|line| from_lean(line.strip_prefix(&mark)?).ok())
                    .and_then(|(count, (drawn, inputs))| {
                        let code = read.as_ref().ok().map(|code| &code.function);
                        Some(Refused {
                            count,
                            drawn,
                            example: telling(inputs, code)?,
                        })
                    });
                Ok(Evaluated {
                    function: function.clone(),
                    code: code.clone(),
                    inputs,
                    answers,
                    same: None,
                    left_out,
                    unseeded,
                    refused,
                })
            },
        )
        .collect()
}

fn telling(
    inputs: Vec<serde_json::Value>,
    code: Option<&formal_code::Function>,
) -> Option<serde_json::Value> {
    inputs.into_iter().min_by_key(|input| {
        let mut parts = Vec::new();
        parts_of(input, &mut parts);
        let constant = parts
            .iter()
            .filter_map(|part| constant_rank(part, code?))
            .min()
            .unwrap_or((u8::MAX, 0));
        (constant, parts.iter().filter(|part| is_empty(part)).count())
    })
}

fn parts_of<'a>(value: &'a serde_json::Value, parts: &mut Vec<&'a serde_json::Value>) {
    match value {
        serde_json::Value::Array(values) if !values.is_empty() => {
            for value in values {
                parts_of(value, parts);
            }
        }
        serde_json::Value::Object(fields) => {
            for value in fields.values() {
                parts_of(value, parts);
            }
        }
        part => parts.push(part),
    }
}

fn is_empty(part: &serde_json::Value) -> bool {
    match part {
        serde_json::Value::Number(number) => number.as_f64() == Some(0.0),
        serde_json::Value::String(text) => text.is_empty() || text == "0",
        serde_json::Value::Bool(value) => !value,
        serde_json::Value::Array(_) | serde_json::Value::Null => true,
        serde_json::Value::Object(_) => false,
    }
}

fn constant_rank(part: &serde_json::Value, code: &formal_code::Function) -> Option<(u8, u128)> {
    let (text, float) = match part {
        serde_json::Value::Number(number) => (
            number.to_string(),
            number.as_f64().filter(|_| number.is_f64()).map(f64::abs),
        ),
        serde_json::Value::String(text) => (text.clone(), None),
        _ => return None,
    };
    let magnitude = text.trim_start_matches('-');
    let integer = code
        .numbers
        .iter()
        .map(|number| number.unsigned_abs())
        .filter(|number| *number != 0)
        .filter(|number| {
            magnitude == number.to_string()
                || float.is_some_and(|float| number.to_string().parse() == Ok(float))
        })
        .max();
    match integer {
        Some(number) if number > 2 => return Some((0, u128::MAX - number)),
        Some(number) => return Some((3, u128::MAX - number)),
        None => {}
    }
    let is_float = |text: &String| {
        float.is_some_and(|float| {
            text.parse() == Ok(float) || text.parse::<f32>().map(f64::from) == Ok(float)
        })
    };
    if code.floats.iter().any(is_float) {
        return Some((1, 0));
    }
    (part.is_string() && !text.is_empty() && code.strings.contains(&text)).then_some((2, 0))
}

impl LeanSpec {
    /// The cache key of the spec's answers for a compared function. A function named `run` that no
    /// machine replays has a key of its own, because formal 3.33.0 kept its answers without the
    /// search for more inputs.
    #[must_use]
    pub fn answers_key(&self, function: &str) -> String {
        let replay = self.replay_lines(function);
        let walk = (!replay.is_empty()).then_some(WALK_SOURCE.to_string());
        let searched = replay.is_empty() && function == format!("{}.run", self.namespace);
        let command = std::iter::once(self.evaluation_line(function))
            .chain(walk)
            .chain(replay)
            .chain(std::iter::once(self.drawn_line(function)))
            .chain(std::iter::once(self.separate_line(function)))
            .chain(searched.then(|| "searched".to_string()))
            .collect::<Vec<_>>()
            .join("\n");
        let mut helpers = format!("{}\n{MUTATE_SOURCE}", COMPARE_HELPERS.join("\n"));
        if self.has_valid(function) {
            helpers = format!("{helpers}\n{NUMERAL_HELPERS}");
        }
        let source = self.key_source();
        for helper in type_helpers(&source) {
            helpers = format!("{helpers}\n{helper}");
        }
        lean_spec_answers_key(&source, &helpers, &command)
    }

    /// The cache key of a match of `function` with its code on `inputs`, when formal read the
    /// code.
    #[must_use]
    pub fn match_key(&self, function: &str, inputs: &[serde_json::Value]) -> Option<String> {
        let compared = self
            .compared
            .iter()
            .find(|compared| compared.function == function)?;
        let code = compared.read.as_ref().ok()?;
        Some(lean_spec_match_key(
            &self.answers_key(function),
            &code.digest,
            &serde_json::Value::from(inputs).to_string(),
        ))
    }

    fn evaluation_line(&self, function: &str) -> String {
        if !self.has_valid(function) || self.is_replayed(function) {
            return evaluation_of(function);
        }
        format!(
            "open FormalCompare in\n#eval do\n  \
             let drawn := FormalDraw.inputs _root_.{function}.inputs {DRAWS}{}\n  \
             let (kept, refused) := drawn.partition fun input => decide (_root_.{function}.valid input)\n  \
             IO.println (\"{REFUSED_MARK} {function} \" ++ \
             (Lean.toJson (refused.length, drawn.length, FormalDraw.sample {REFUSED} refused)).compress)\n  \
             IO.println (\"{COMPARE_MARK} {function} \" ++ \
             (Lean.toJson (kept.map fun input => (input, _root_.{function} input))).compress)",
            self.seeds(function)
        )
    }

    pub(super) fn code_of(&self, function: &str) -> Option<&formal_code::Function> {
        self.compared
            .iter()
            .find(|compared| compared.function == function)
            .and_then(|compared| compared.read.as_ref().ok())
            .map(|code| &code.function)
    }

    pub(super) fn has_valid(&self, function: &str) -> bool {
        self.definitions.contains(&format!("{function}.valid"))
    }

    /// Each function that formal does not compare yet, and the gaps of the model that stand in the
    /// way.
    #[must_use]
    pub fn unfinished(&self) -> Vec<Advice> {
        let Some((functions, gaps)) = &self.incomplete else {
            return Vec::new();
        };
        functions
            .iter()
            .map(|compared| Advice {
                subject: compared.function.clone(),
                said: format!(
                    "not compared with {}: the model is incomplete. Replace each `opaque` \
                     with a `gap:` in its comment by a `def`: {}",
                    compared.code,
                    gaps.join(", ")
                ),
            })
            .collect()
    }

    /// Advice on the code of each compared function: why formal could not read it, each
    /// function of the same file it names that no spec function is compared with, and the
    /// fixed-width integer types it names when the spec defines no `<name>.valid` for it. A
    /// function whose `<name>.valid` seeded no input gets advice that says so, and so does one
    /// whose inputs in `evaluated` reach no bound of those types. A machine's `run` gets advice
    /// that says how many runs it got and what they cover.
    #[must_use]
    pub fn code_advice(&self, evaluated: &[Evaluated]) -> Vec<Advice> {
        let mutable = self.mutable();
        let mut advice = Vec::new();
        for compared in &self.compared {
            let runs = evaluated
                .iter()
                .find(|evaluated| evaluated.function == compared.function)
                .filter(|_| self.is_replayed(&compared.function))
                .map_or(&[][..], |evaluated| &evaluated.inputs);
            if let Some(longest) = runs
                .iter()
                .filter_map(|run| Some(run.as_array()?.len()))
                .max()
            {
                let moved = runs.iter().filter(|run| **run != serde_json::json!([]));
                let covered = if moved.count() > STATE_BUDGET as usize {
                    "formal stopped at its limit of runs, so the longer ones are missing"
                } else {
                    "each listed action in each state that a shorter run reaches"
                };
                advice.push(Advice {
                    subject: compared.function.clone(),
                    said: format!(
                        "{} runs of at most {longest} actions: {covered}",
                        runs.len()
                    ),
                });
            }
            if self.unbounded.contains(&compared.function) {
                advice.push(Advice {
                    subject: compared.function.clone(),
                    said: format!(
                        "no input drawn at the bounds of {}.valid: Lean could not evaluate it \
                         there",
                        formal_code::bare(&compared.function)
                    ),
                });
            }
            match &compared.read {
                Err(why) => advice.push(Advice {
                    subject: compared.function.clone(),
                    said: format!("code not read: {why}"),
                }),
                Ok(code) => {
                    for used in &code.function.uses {
                        let modelled = self.compared.iter().any(|other| {
                            other.read.as_ref().is_ok_and(|other| {
                                other.path == code.path && formal_code::bare(&other.name) == used
                            })
                        });
                        if !modelled {
                            advice.push(Advice {
                                subject: compared.function.clone(),
                                said: format!(
                                    "code uses {used} from the same file, which no spec \
                                     function is compared with"
                                ),
                            });
                        }
                    }
                    if !code.function.integers.is_empty()
                        && !self.has_valid(&compared.function)
                        && mutable.contains(&compared.function.as_str())
                    {
                        advice.push(Advice {
                            subject: compared.function.clone(),
                            said: format!(
                                "code names {}: define {}.valid with the inputs the model holds \
                                 for, and formal draws integer inputs at its bounds",
                                code.function.integers.join(", "),
                                formal_code::bare(&compared.function)
                            ),
                        });
                    }
                    let short = self.draws_bounds(&compared.function)
                        && evaluated.iter().any(|evaluated| {
                            let numbers: Vec<String> =
                                evaluated.inputs.iter().flat_map(integers_in).collect();
                            evaluated.function == compared.function
                                && !numbers.is_empty()
                                && !reaches_a_bound(&code.function.integers, &numbers)
                        });
                    if short && !code.function.integers.is_empty() {
                        advice.push(Advice {
                            subject: compared.function.clone(),
                            said: format!(
                                "code names {}, and no input reaches a bound of it",
                                code.function.integers.join(", ")
                            ),
                        });
                    }
                }
            }
        }
        advice
    }

    pub(super) fn is_replayed(&self, function: &str) -> bool {
        !self.replay_lines(function).is_empty()
    }

    pub(super) fn replay_lines(&self, function: &str) -> Vec<String> {
        let namespace = &self.namespace;
        let Some((machine, actions)) = self
            .explored()
            .filter(|(machine, _)| machine.runs() && function == format!("{namespace}.run"))
        else {
            return Vec::new();
        };
        let mut lines = self.deriving(
            Some(machine),
            &["BEq", "Hashable", "Lean.ToJson"],
            "open FormalCompare in ",
        );
        lines.push(format!(
            "def _root_.{namespace}.run.inputs := FormalBounded.traces {namespace}.init {namespace}.step {} {} {STATE_BUDGET}",
            actions.expression(),
            machine.depth
        ));
        lines
    }

    /// The file that prints the inputs of each function in `functions`, and the spec's answers.
    ///
    /// Each function prints one line: [`COMPARE_MARK`], the function, and a JSON
    /// list of `[input, answer]` pairs.
    #[must_use]
    pub fn evaluation(&self, functions: &[&str]) -> String {
        let replay: Vec<String> = functions
            .iter()
            .flat_map(|function| self.replay_lines(function))
            .collect();
        let extra = (!replay.is_empty()).then_some(EXPLORATION_IMPORT);
        let mut lines = self.compare_prelude(extra);
        lines.extend(replay);
        lines.extend(functions.iter().map(|function| self.drawn_line(function)));
        lines.extend(
            functions
                .iter()
                .map(|function| self.evaluation_line(function)),
        );
        format!("{}\n", lines.join("\n"))
    }

    pub(super) fn compare_prelude(&self, extra: Option<&str>) -> Vec<String> {
        let spec = self.source.trim_start_matches('\u{feff}');
        let spec_imports = imports(spec);
        let mut lines = import_lines(
            [EVALUATION_IMPORT, DRAW_IMPORT]
                .into_iter()
                .chain(extra)
                .chain(spec_imports.iter().map(|import| import.module.as_str())),
        );
        lines.push(blanked(spec, &spec_imports));
        lines.extend(COMPARE_HELPERS.map(str::to_string));
        lines.extend(
            type_helpers(&self.key_source())
                .into_iter()
                .map(str::to_string),
        );
        if self
            .definitions
            .iter()
            .any(|name| formal_code::bare(name) == "valid")
        {
            lines.push(NUMERAL_HELPERS.to_string());
        }
        lines
    }
}

#[cfg(test)]
mod tests {
    use tempfile::TempDir;

    use super::{
        super::{
            mutation::{
                SEPARATE_MARK,
                read_separation,
            },
            second::{
                APART_MARK,
                read_apart,
            },
            testing::{
                COMPARED,
                COUNTER,
                DEMO,
                SMALL,
                demo,
                in_directory,
                liveness_alone,
                parse,
                read,
                twice,
                with,
            },
            trace::{
                TRACE_MARK,
                Traced,
                read_traces,
            },
        },
        *,
    };

    #[test]
    fn a_code_path_that_climbs_or_starts_at_the_root_is_not_read() {
        for path in ["../src/small.py", "/src/small.py"] {
            let dir = TempDir::new().expect("a temporary directory");
            let spec = in_directory(
                &dir,
                &SMALL.replace("src/small.py", path),
                &[("src/small.py", "def small(n):\n    return n < 60\n")],
            );
            assert_eq!(
                spec.code_advice(&[]),
                [Advice {
                    subject: "Small.small".to_string(),
                    said: format!(
                        "code not read: {path} is not a path below a directory of the spec"
                    ),
                }]
            );
        }
    }

    #[test]
    fn a_function_of_a_model_with_a_gap_is_not_compared_until_the_gap_has_a_definition() {
        let dir = TempDir::new().expect("a temporary directory");
        let gap = "/-- What `x` answers.\ngap: x() -/\nopaque x : Int\n\n/-- code: ";
        let open = SMALL.replacen("/-- code: ", gap, 1);
        assert_ne!(open, SMALL);
        let spec = in_directory(&dir, &open, &[]);
        assert_eq!(spec.compared, []);
        let unfinished = spec.unfinished();
        assert_eq!(unfinished.len(), 1);
        assert!(
            unfinished[0].said.ends_with("by a `def`: x"),
            "{unfinished:?}"
        );
        let filled = open.replace("opaque x : Int", "def x : Int := 1");
        let spec = in_directory(&dir, &filled, &[]);
        assert_eq!(spec.unfinished(), []);
        assert_eq!(spec.compared.len(), 1);
        let later = filled.replacen("/-- code: ", "/-- filled code: ", 1);
        assert_eq!(in_directory(&dir, &later, &[]).compared, spec.compared);
        let own = SMALL.replacen("/-- code: ", "opaque x : Int\n\n/-- code: ", 1);
        assert_eq!(in_directory(&dir, &own, &[]).compared.len(), 1);
    }

    #[test]
    fn the_code_advice_names_an_unread_file_and_a_helper_no_function_is_compared_with() {
        let dir = TempDir::new().expect("a temporary directory");
        let helped = "def half(n):\n    return n // 2\n\n\ndef small(n):\n    return half(n) < 9\n";
        let spec = in_directory(&dir, SMALL, &[("src/small.py", helped)]);
        assert_eq!(
            spec.code_advice(&[]),
            [Advice {
                subject: "Small.small".to_string(),
                said: "code uses half from the same file, which no spec function is compared with"
                    .to_string(),
            }]
        );
        let both = SMALL.replace(
            "end Small",
            "/-- code: src/small.py half -/\ndef half (n : Int) : Int := n / 2\n\ndef half.inputs : List Int := [3]\n\nend Small",
        );
        let dir = TempDir::new().expect("a temporary directory");
        assert_eq!(
            in_directory(&dir, &both, &[("src/small.py", helped)]).code_advice(&[]),
            []
        );
        let dir = TempDir::new().expect("a temporary directory");
        assert_eq!(
            in_directory(&dir, SMALL, &[]).code_advice(&[]),
            [Advice {
                subject: "Small.small".to_string(),
                said: "code not read: no file src/small.py next to the spec or above it"
                    .to_string(),
            }]
        );
    }

    #[test]
    fn code_with_a_fixed_width_integer_asks_for_valid_until_the_spec_defines_it() {
        let rust = SMALL.replace("src/small.py", "src/small.rs");
        let code = [(
            "src/small.rs",
            "fn small(n: i64) -> bool {\n    n < 60\n}\n",
        )];
        let dir = TempDir::new().expect("a temporary directory");
        assert_eq!(
            in_directory(&dir, &rust, &code).code_advice(&[]),
            [Advice {
                subject: "Small.small".to_string(),
                said: "code names i64: define small.valid with the inputs the model holds for, \
                       and formal draws integer inputs at its bounds"
                    .to_string(),
            }]
        );
        let bounded = rust.replace(
            "def below",
            "def small.valid (n : Int) : Bool := n < 9223372036854775808\n\ndef below",
        );
        let dir = TempDir::new().expect("a temporary directory");
        let bounded_spec = in_directory(&dir, &bounded, &code);
        let on = |inputs: serde_json::Value| {
            let evaluated = Evaluated {
                function: bounded_spec.compared[0].function.clone(),
                code: String::new(),
                inputs: inputs.as_array().expect("a list").clone(),
                answers: Vec::new(),
                same: None,
                left_out: 0,
                unseeded: Vec::new(),
                refused: None,
            };
            bounded_spec.code_advice(&[evaluated]).len()
        };
        assert_eq!(on(serde_json::json!([1, [{ "x": 99 }]])), 1);
        assert_eq!(on(serde_json::json!([[{ "x": i64::MAX }]])), 0);
        assert_eq!(on(serde_json::json!([i64::MIN])), 0);
        assert_eq!(on(serde_json::json!(["text", 0.5])), 0);
        assert_eq!(in_directory(&dir, &bounded, &code).code_advice(&[]), []);
    }

    #[test]
    fn a_machine_replayed_from_code_with_fixed_width_integers_gets_no_advice_on_valid() {
        let machine = COUNTER.replace(
            "def step (s : State) : Action → State",
            "/-- code: src/counter.rs step -/\ndef step (s : State) : Action → State",
        );
        let code = [(
            "src/counter.rs",
            "fn step(count: u32, reset: bool) -> u32 {\n    if reset { 0 } else { count + 1 }\n}\n",
        )];
        let dir = TempDir::new().expect("a temporary directory");
        assert_eq!(in_directory(&dir, &machine, &code).code_advice(&[]), []);
    }

    #[test]
    fn the_advice_on_a_run_counts_the_states_and_says_when_the_walk_stopped_early() {
        let machine = COUNTER.replace(
            "def step (s : State) : Action → State",
            "/-- code: src/counter.rs step -/\ndef step (s : State) : Action → State",
        );
        let code = [(
            "src/counter.rs",
            "fn step(count: u32, reset: bool) -> u32 {\n    if reset { 0 } else { count + 1 }\n}\n",
        )];
        let dir = TempDir::new().expect("a temporary directory");
        let spec = in_directory(&dir, &machine, &code);
        let on = |inputs: Vec<serde_json::Value>| {
            let evaluated = Evaluated {
                function: "Counter.run".to_string(),
                code: String::new(),
                inputs,
                answers: Vec::new(),
                same: None,
                left_out: 0,
                unseeded: Vec::new(),
                refused: None,
            };
            let advice = spec.code_advice(&[evaluated]);
            assert!(advice.iter().all(|advice| advice.subject == "Counter.run"));
            advice
                .into_iter()
                .map(|advice| advice.said)
                .collect::<Vec<_>>()
        };
        assert_eq!(on(Vec::new()), Vec::<String>::new());
        assert_eq!(
            on(vec![
                serde_json::json!([]),
                serde_json::json!(["inc", "inc"]),
                serde_json::json!(["inc"]),
            ]),
            [
                "3 runs of at most 2 actions: each listed action in each state that a shorter run reaches"
            ]
        );
        let budget = usize::try_from(STATE_BUDGET).expect("a size");
        assert_eq!(
            on(vec![serde_json::json!(["inc"]); budget]),
            [
                "100000 runs of at most 1 actions: each listed action in each state that a shorter run \
              reaches"
            ]
        );
        assert_eq!(
            on(vec![serde_json::json!(["inc"]); budget + 1]),
            [
                "100001 runs of at most 1 actions: formal stopped at its limit of runs, so the \
              longer ones are missing"
            ]
        );
    }

    #[test]
    fn a_code_line_in_a_doc_comment_names_the_code_of_a_function() {
        let spec = with(&format!(
            "{COMPARED}\n/-- code: src/half.rs half -/ def half (n : Nat) : Nat := n / 2\ndef half.inputs : List Nat := [4]"
        ))
        .expect("it parses");
        assert_eq!(
            spec.compared,
            [
                Compared {
                    function: "Demo.twice".to_string(),
                    code: "src/double.rs double".to_string(),
                    read: Err("no file src/double.rs next to the spec or above it".to_string()),
                },
                Compared {
                    function: "Demo.half".to_string(),
                    code: "src/half.rs half".to_string(),
                    read: Err("no file src/half.rs next to the spec or above it".to_string()),
                },
            ]
        );
        assert_eq!(demo().compared, []);
    }

    #[test]
    fn a_doc_comment_without_a_code_line_or_on_a_dead_definition_compares_nothing() {
        let spec = with(
            "/-- What double does. -/\ndef plain (n : Nat) : Nat := n\n/-\n/-- code: src/gone.rs gone -/\ndef gone (n : Nat) : Nat := n\n-/",
        )
        .expect("it parses");
        assert_eq!(spec.compared, []);
    }

    #[test]
    fn a_code_line_names_only_the_function_its_doc_comment_sits_on() {
        let spec = with(
            "/-- code: src/a.rs a -/\n@[simp] def a (n : Nat) : Nat := n\ndef a.inputs : List Nat := [0]\n/-- Helper. -/\ndef b (n : Nat) : Nat := n",
        )
        .expect("it parses");
        assert_eq!(
            spec.compared,
            [Compared {
                function: "Demo.a".to_string(),
                code: "src/a.rs a".to_string(),
                read: Err("no file src/a.rs next to the spec or above it".to_string()),
            }]
        );
    }

    #[test]
    fn a_code_line_on_a_dotted_function_names_that_function() {
        let spec = with(
            "def f (n : Nat) : Nat := n\n/-- code: src/f.rs go -/\ndef f.go (n : Nat) : Nat := n\ndef f.go.inputs : List Nat := [0]",
        )
        .expect("it parses");
        assert_eq!(
            spec.compared,
            [Compared {
                function: "Demo.f.go".to_string(),
                code: "src/f.rs go".to_string(),
                read: Err("no file src/f.rs next to the spec or above it".to_string()),
            }]
        );
    }

    #[test]
    fn a_compared_function_and_its_inputs_may_carry_attributes_and_modifiers() {
        let spec = with(
            "/-- code: src/f.rs f -/\npartial def f (n : Nat) : Nat := n\n@[reducible] abbrev f.inputs : List Nat := [0]",
        )
        .expect("it parses");
        assert_eq!(
            spec.compared,
            [Compared {
                function: "Demo.f".to_string(),
                code: "src/f.rs f".to_string(),
                read: Err("no file src/f.rs next to the spec or above it".to_string()),
            }]
        );
    }

    #[test]
    fn a_code_line_on_no_function_of_the_namespace_is_refused() {
        let loose = with("/-- code: src/x.rs x -/\ntheorem x : True := trivial");
        assert!(
            matches!(loose, Err(SpecError::UncomparableCode { ref line, .. }) if line == "code: src/x.rs x"),
            "{loose:?}"
        );
        let outside = parse(&format!(
            "/-- code: src/f.rs f -/\ndef f (n : Nat) : Nat := n\ndef f.inputs : List Nat := [0]\n{DEMO}"
        ));
        assert!(
            matches!(outside, Err(SpecError::UncomparableCode { ref line, .. }) if line == "code: src/f.rs f"),
            "{outside:?}"
        );
    }

    #[test]
    fn a_function_that_names_its_code_without_inputs_is_refused() {
        let refused = with(&COMPARED.replace("def twice.inputs", "def twice_inputs"));
        assert!(
            matches!(refused, Err(SpecError::NoInputs { ref function, .. }) if function == "Demo.twice"),
            "{refused:?}"
        );
    }

    #[test]
    fn the_evaluation_prints_each_function_after_the_spec() {
        let spec = with(COMPARED).expect("it parses");
        let evaluation = spec.evaluation(&["Demo.twice"]);
        assert!(evaluation.starts_with("import Lean.Data.Json\nimport Plausible\nnamespace Demo"));
        assert!(evaluation.contains(
            "end FormalDraw\nopen FormalCompare in def _root_.Demo.twice.formal_drawn := FormalDraw.inputs _root_.Demo.twice.inputs 100\nopen FormalCompare in\n#eval"
        ));
        let separation = spec.separation(&["Demo.twice"]);
        assert!(separation.starts_with(
            "import Lean.Data.Json\nimport Plausible\nimport FormalMutate\nnamespace Demo"
        ));
        assert!(separation.ends_with(
            "end FormalDraw\nopen FormalCompare in def _root_.Demo.twice.formal_drawn := FormalDraw.inputs _root_.Demo.twice.inputs 100\n#formal_separate Demo.twice (fun _ => FormalDraw.inputs [] 1000 1000)\n"
        ));
        assert!(evaluation.ends_with(
            "(Lean.toJson ((_root_.Demo.twice.formal_drawn).map fun input => (input, _root_.Demo.twice input))).compress)\n"
        ));
    }

    fn answering(printed: &str) -> Evaluated {
        let line = format!("{COMPARE_MARK} Demo.twice {printed}");
        read_evaluation(&[&twice()], &[line.as_str()])
            .expect("it reads")
            .remove(0)
    }

    #[test]
    fn an_integer_past_64_bits_keeps_every_digit() {
        let evaluated = answering("[[-9223372036854775809,18446744073709551616]]");
        assert_eq!(evaluated.inputs[0].to_string(), "-9223372036854775809");
        assert_eq!(evaluated.answers[0].to_string(), "18446744073709551616");
        let kept = serde_json::to_string(&evaluated).expect("it serializes");
        let back: Evaluated = serde_json::from_str(&kept).expect("it reads back");
        assert_eq!(back, evaluated);
    }

    #[test]
    fn two_answers_past_64_bits_match_only_when_every_digit_does() {
        let evaluated = answering("[[99999,[9999500009999900000499999]]]");
        assert_eq!(
            evaluated.first_difference(&read("[[9999500009999900000499999]]")),
            None
        );
        assert!(
            evaluated
                .first_difference(&read("[[9999500009999900000499998]]"))
                .is_some()
        );
    }

    fn bits(value: f64) -> String {
        format!("\"formal-float:{}\"", value.to_bits())
    }

    #[test]
    fn a_float_keeps_its_value_and_matches_by_it() {
        for (spec, same, other) in [
            (1e-20, "1e-20", "0"),
            (1e30, "1e+30", "1.1e+30"),
            (
                590_295_810_358_705_651_712.0,
                "590295810358705700000",
                "590295810358705900000",
            ),
            (2.0, "2", "3"),
            (2.0, "2.0", "2.5"),
            (1e-5, "0.00001", "0.00002"),
            (
                9_007_199_254_740_992.0,
                "9007199254740992",
                "9007199254740993",
            ),
            (
                590_295_810_358_705_651_712.0,
                "590295810358705651712",
                "590295810358705651713",
            ),
            (2.5, "2.5", "2"),
            (-0.0, "0", "1"),
            (-0.0, "0.0", "0.1"),
        ] {
            let evaluated = answering(&format!("[[1,{{\"x\":[{}]}}]]", bits(spec)));
            let code = |text: &str| read(&format!("[{{\"x\":[{text}]}}]"));
            assert_eq!(evaluated.first_difference(&code(same)), None, "{same}");
            assert!(
                evaluated.first_difference(&code(other)).is_some(),
                "{other}"
            );
        }
    }

    #[test]
    fn each_line_lean_prints_gives_its_floats_as_numbers() {
        let half = bits(0.5);
        let number = serde_json::json!(0.5);
        let line = format!("{SEPARATE_MARK} D.f {{\"added\":[[{half},{half}]],\"same\":[]}}");
        let separated = read_separation("D.f", &[line.as_str()]).expect("it reads");
        assert_eq!(separated.added, [(number.clone(), number.clone())]);
        let line = format!("{APART_MARK} D.f {{\"apart\":[[{half},{half},{half}]],\"tried\":1}}");
        let apart = read_apart("D.f", &[line.as_str()]).expect("it reads");
        assert_eq!(
            apart.apart,
            [(number.clone(), number.clone(), number.clone())]
        );
        let line = format!("{TRACE_MARK} {{\"states\":[{{\"x\":{half}}}]}}");
        assert_eq!(
            read_traces(1, &[line.as_str()]),
            Ok(vec![Traced::States {
                states: vec![serde_json::json!({ "x": 0.5 })],
                taken: Vec::new(),
            }])
        );
    }

    #[test]
    fn a_float_input_reaches_the_caller_as_a_number() {
        let evaluated = answering(&format!("[[{},1]]", bits(1e-20)));
        assert_eq!(evaluated.inputs[0].to_string(), "1e-20");
    }

    #[test]
    fn an_integer_of_the_spec_never_matches_a_float_of_the_code() {
        for (spec, code) in [
            ("1", "1.0"),
            ("1000000000000000000000000000000", "1e+30"),
            ("590295810358705651712", "590295810358705700000"),
        ] {
            let evaluated = answering(&format!("[[1,{spec}]]"));
            assert!(
                evaluated
                    .first_difference(&read(&format!("[{code}]")))
                    .is_some(),
                "{spec} {code}"
            );
        }
    }

    #[test]
    fn the_evaluation_is_read_back_as_inputs_and_answers() {
        let read = read_evaluation(
            &[&twice()],
            &[
                "formal-audit 1 []",
                "formal-compare Demo.twice [[0,0],[1,2]]\n",
            ],
        )
        .expect("it reads");
        assert_eq!(
            read,
            [Evaluated {
                function: "Demo.twice".to_string(),
                code: "src/double.rs double".to_string(),
                inputs: vec![0.into(), 1.into()],
                answers: vec![0.into(), 2.into()],
                same: None,
                left_out: 0,
                unseeded: Vec::new(),
                refused: None,
            }]
        );
    }

    #[test]
    fn the_first_input_where_the_answers_part_is_the_difference() {
        let evaluated = Evaluated {
            function: "Demo.twice".to_string(),
            code: "src/double.rs double".to_string(),
            inputs: vec![0.into(), 1.into(), 2.into()],
            answers: vec![0.into(), 2.into(), 4.into()],
            same: None,
            left_out: 0,
            unseeded: Vec::new(),
            refused: None,
        };
        assert_eq!(
            evaluated.first_difference(&[0.into(), 2.into(), 4.into()]),
            None
        );
        assert_eq!(
            evaluated.first_difference(&[0.into(), 3.into(), 5.into()]),
            Some(Difference {
                function: "Demo.twice".to_string(),
                input: 1.into(),
                spec: 2.into(),
                code: 3.into(),
            })
        );
        assert!(
            evaluated
                .first_difference(&[0.into(), "2".into(), 4.into()])
                .is_some()
        );
    }

    #[test]
    fn an_evaluation_that_printed_no_line_two_or_no_pairs_is_refused() {
        for printed in [
            vec![],
            vec![
                "formal-compare Demo.twice []",
                "formal-compare Demo.twice []",
            ],
            vec!["formal-compare Demo.twice [1, 2]"],
        ] {
            assert!(
                read_evaluation(&[&twice()], &printed).is_err(),
                "{printed:?}"
            );
        }
    }

    #[test]
    fn a_code_line_on_step_replays_the_machine_as_run() {
        let spec = parse(&COUNTER.replace(
            "def step (s : State) : Action → State",
            "/-- code: src/counter.rs step -/\ndef step (s : State) : Action → State",
        ))
        .expect("it parses");
        assert_eq!(
            spec.compared,
            [Compared {
                function: "Counter.run".to_string(),
                code: "src/counter.rs step".to_string(),
                read: Err("no file src/counter.rs next to the spec or above it".to_string()),
            }]
        );
        let evaluation = spec.evaluation(&["Counter.run"]);
        assert!(
            evaluation.starts_with("import Lean.Data.Json\nimport Plausible\nimport FormalWalk\n")
        );
        assert!(
            evaluation
                .contains("def _root_.Counter.run.formal_drawn := _root_.Counter.run.inputs\n")
        );
        assert!(
            evaluation
                .contains("open FormalCompare in deriving instance Lean.ToJson for Counter.Action")
        );
        assert!(evaluation.contains(
            "def _root_.Counter.run.inputs := FormalBounded.traces Counter.init Counter.step (FormalBounded.complete [Counter.Action.inc, Counter.Action.reset] (by intro a; cases a <;> simp)) 10 100000"
        ));
        let unlisted = parse(
            &COUNTER
                .replace(
                    "def step (s : State) : Action → State",
                    "/-- code: src/counter.rs step -/\ndef step (s : State) : Action → State",
                )
                .replace("  | inc\n", "  | add (n : Nat)\n")
                .replace("  | .inc => ⟨s.count + 1⟩", "  | .add n => ⟨s.count + n⟩"),
        );
        assert!(
            matches!(unlisted, Err(SpecError::NoReplayActions(_))),
            "{unlisted:?}"
        );
    }

    #[test]
    fn a_machine_with_liveness_alone_compares_its_own_run_and_derives_nothing_for_the_search() {
        let spec = parse(&liveness_alone().replace(
            "end Live",
            "/-- Runs.\n\n  code: src/live.rs run\n-/\ndef run (actions : List Action) : State := actions.foldl step init\n\ndef run.inputs : List (List Action) := [[], [.inc]]\n\nend Live",
        ))
        .expect("a spec with no invariant may compare its own run");
        let evaluation = spec.evaluation(&["Live.run"]);
        assert!(!evaluation.contains("FormalBounded.traces"), "{evaluation}");
        assert!(
            evaluation.contains("FormalDraw.inputs _root_.Live.run.inputs 100"),
            "{evaluation}"
        );
        let search = spec.search(&["Live.two_comes"]).lean_code;
        assert!(!search.contains("deriving instance"), "{search}");
    }
}
