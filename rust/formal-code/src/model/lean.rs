//! The Lean text around a translated function: its helpers, its inputs and its first property.

use std::fmt::Write;

use super::types::{
    Type,
    projection,
    width_of,
};

pub(super) struct Definition {
    pub(super) name: String,
    pub(super) parameters: Vec<(String, Type)>,
    pub(super) result: Type,
    pub(super) lines: Vec<(usize, String)>,
    pub(super) changed: Vec<String>,
}

const SHARED: [(&str, &str); 3] = [
    (
        "nonzero",
        "def nonzero (n : Int) : Option Int := if n = 0 then none else some n\n",
    ),
    (
        "item",
        "def item {α : Type} (xs : List α) (i : Int) : Option α :=\n  if i < 0 then none else xs[i.toNat]?\n",
    ),
    (
        "range",
        "def range (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i\n",
    ),
];

const KEYWORDS: [&str; 44] = [
    "abbrev",
    "at",
    "axiom",
    "by",
    "calc",
    "catch",
    "class",
    "def",
    "deriving",
    "do",
    "else",
    "end",
    "example",
    "export",
    "extends",
    "finally",
    "for",
    "from",
    "fun",
    "have",
    "if",
    "import",
    "in",
    "inductive",
    "infix",
    "instance",
    "let",
    "macro",
    "match",
    "mut",
    "mutual",
    "namespace",
    "nomatch",
    "open",
    "partial",
    "private",
    "protected",
    "return",
    "show",
    "structure",
    "syntax",
    "then",
    "variable",
    "where",
];

pub(super) fn escaped(name: &str) -> String {
    let plain = name
        .chars()
        .all(|letter| letter.is_ascii_alphanumeric() || letter == '_');
    if plain && !KEYWORDS.contains(&name) && name != "_" {
        name.to_string()
    } else {
        format!("«{name}»")
    }
}

impl Definition {
    fn input(&self) -> Type {
        match self.parameters.as_slice() {
            [] => Type::Unit,
            [(_, only)] => only.clone(),
            several => Type::Tuple(several.iter().map(|(_, ty)| ty.clone()).collect()),
        }
    }

    fn signature(&self, suffix: &str) -> String {
        format!(
            "def {}{suffix} (input : {})",
            self.name,
            bare(&self.input().lean())
        )
    }

    fn render(&self, suffix: &str, doc: &str) -> String {
        let mut text = format!(
            "{doc}{} : Option {} := do\n",
            self.signature(suffix),
            self.result.lean()
        );
        for (at, (name, ty)) in self.parameters.iter().enumerate() {
            let value = projection("input", at, self.parameters.len());
            let word = if self.changed.contains(name) {
                "let mut"
            } else {
                "let"
            };
            let _ = writeln!(text, "  {word} {name} : {} := {value}", bare(&ty.lean()));
        }
        for (depth, line) in &self.lines {
            let _ = writeln!(text, "{}{line}", "  ".repeat(depth + 1));
        }
        text
    }
}

fn bare(ty: &str) -> &str {
    ty.strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
        .unwrap_or(ty)
}

pub(super) fn spec(
    namespace: &str,
    code: &str,
    definitions: &[Definition],
    numbers: &[i128],
) -> Option<String> {
    let (entry, others) = definitions.split_last()?;
    let mut body = String::new();
    for definition in others {
        body += &(definition.render("", "") + "\n");
    }
    let doc = format!("/-- code: {code} -/\n");
    if matches!(entry.result, Type::Option(_)) {
        body += &(entry.render(".run", "") + "\n");
        let _ = writeln!(
            body,
            "{doc}{} : List {} := ({}.run input).toList\n",
            entry.signature(""),
            entry.result.lean(),
            entry.name
        );
    } else {
        body += &(entry.render("", &doc) + "\n");
    }
    let input = entry.input();
    let name = &entry.name;
    let fits = input.fits("input", 0);
    if let Some(fits) = &fits {
        let _ = writeln!(body, "{} : Bool := {fits}\n", entry.signature(".valid"));
    }
    let _ = writeln!(
        body,
        "def {name}.inputs : List {} := [{}, {}]\n",
        input.lean(),
        input.sample(0),
        input.sample(1)
    );
    let run = if matches!(entry.result, Type::Option(_)) {
        ".run"
    } else {
        ""
    };
    let guard = if fits.is_some() {
        format!("{name}.valid input = true → ")
    } else {
        String::new()
    };
    let _ = writeln!(
        body,
        "def {}_never_stops : Prop := ∀ input : {}, {guard}({name}{run} input).isSome = true\n",
        name.trim_matches(['«', '»']),
        bare(&input.lean())
    );
    let mut text = format!("namespace {namespace}\n\n");
    text += &samples(&input, numbers);
    for (helper, definition) in SHARED {
        if body.contains(&format!("({helper} ")) {
            text.push_str(definition);
            text.push('\n');
        }
    }
    text += &widths(&body);
    Some(format!("{text}{body}end {namespace}\n"))
}

fn samples(input: &Type, numbers: &[i128]) -> String {
    let mut widths = Vec::new();
    input.widths(&mut widths);
    if widths.is_empty() {
        return String::new();
    }
    let mut values: Vec<String> = Vec::new();
    let mut add = |value: String| {
        if !values.contains(&value) {
            values.push(value);
        }
    };
    for number in [0, 1, -1, 2] {
        add(number.to_string());
    }
    for width in widths.into_iter().filter_map(width_of) {
        add(width.low().trim_matches(['(', ')']).to_string());
        add(width.high());
    }
    for number in numbers.iter().take(16) {
        let near = [Some(*number), number.checked_sub(1), number.checked_add(1)];
        for near in near.into_iter().flatten() {
            add(near.to_string());
        }
    }
    format!("def Int.samples : List Int := [{}]\n\n", values.join(", "))
}

fn widths(body: &str) -> String {
    let mut text = String::new();
    let names = [
        "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize",
    ];
    for width in names.iter().filter_map(|name| width_of(name)) {
        let (name, low, high) = (width.name, width.low(), width.high());
        if body.contains(&format!("({name} ")) {
            let _ = writeln!(
                text,
                "def {name} (n : Int) : Option Int := if {low} ≤ n ∧ n ≤ {high} then some n else none\n"
            );
        }
        if body.contains(&format!("({name}.wrap ")) {
            let _ = writeln!(
                text,
                "def {name}.wrap (n : Int) : Int := (n - {low}) % 2 ^ {} + {low}\n",
                width.bits
            );
        }
        if body.contains(&format!("({name}.clamp ")) {
            let _ = writeln!(
                text,
                "def {name}.clamp (n : Int) : Int := max {low} (min {high} n)\n"
            );
        }
    }
    text
}
