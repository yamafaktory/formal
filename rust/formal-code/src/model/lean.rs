//! The Lean text around a translated function: its helpers, its inputs and its first property.

use std::fmt::Write;

use super::{
    shapes::Shape,
    types::{
        Type,
        projection,
        width_of,
    },
};

pub(super) struct Definition {
    pub(super) name: String,
    pub(super) parameters: Vec<(String, Type)>,
    pub(super) result: Type,
    pub(super) lines: Vec<(usize, String)>,
    pub(super) changed: Vec<String>,
}

const SHARED: [(&str, &str); 9] = [
    (
        "within",
        "def within (bits n : Int) : Option Int := if 0 ≤ n ∧ n < bits then some n else none\n",
    ),
    (
        "upTo",
        "def upTo (bits n : Int) : Option Int := if n < 0 then none else some (min bits n)\n",
    ),
    (
        "amount",
        "def amount (n : Int) : Option Int := if n < 0 then none else some n\n",
    ),
    (
        "bothBits",
        "def bothBits : Int → Int → Int\n  | .ofNat a, .ofNat b => .ofNat (a &&& b)\n  | .ofNat a, .negSucc b => .ofNat (a - (a &&& b))\n  | .negSucc a, .ofNat b => .ofNat (b - (a &&& b))\n  | .negSucc a, .negSucc b => .negSucc (a ||| b)\n",
    ),
    (
        "eitherBits",
        "def eitherBits : Int → Int → Int\n  | .ofNat a, .ofNat b => .ofNat (a ||| b)\n  | .ofNat a, .negSucc b => .negSucc (b - (a &&& b))\n  | .negSucc a, .ofNat b => .negSucc (a - (a &&& b))\n  | .negSucc a, .negSucc b => .negSucc (a &&& b)\n",
    ),
    (
        "oneBits",
        "def oneBits : Int → Int → Int\n  | .ofNat a, .ofNat b => .ofNat (a ^^^ b)\n  | .ofNat a, .negSucc b => .negSucc (a ^^^ b)\n  | .negSucc a, .ofNat b => .negSucc (a ^^^ b)\n  | .negSucc a, .negSucc b => .ofNat (a ^^^ b)\n",
    ),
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

pub(super) fn typed(name: &str) -> String {
    let taken = [
        "Bool", "Char", "Float", "Int", "List", "Nat", "Option", "Prop", "Sort", "String", "Type",
        "Unit",
    ];
    if taken.contains(&name) {
        format!("{name}'")
    } else {
        escaped(name)
    }
}

fn shapes(body: &str, types: &[(String, Type)]) -> String {
    let mut text = String::new();
    for (_, ty) in types {
        let Type::Shape(shape) = ty else { continue };
        let own = typed(&shape.name);
        if shape.record {
            if !shape.hidden.is_empty() {
                let _ = writeln!(
                    text,
                    "/-- Without {}: formal cannot model the type, and nothing here reads it. -/",
                    shape.hidden.join(", ")
                );
            }
            let _ = writeln!(text, "structure {own} where");
            for (name, ty) in shape.fields() {
                let _ = writeln!(text, "  {} : {}", escaped(name), bare(&ty.lean()));
            }
        } else {
            let _ = writeln!(text, "inductive {own} where");
            for variant in &shape.variants {
                let _ = write!(text, "  | {}", escaped(&variant.name));
                for (name, ty) in &variant.fields {
                    let _ = write!(text, " ({} : {})", escaped(name), bare(&ty.lean()));
                }
                text.push('\n');
            }
        }
        text.push_str("  deriving DecidableEq, Repr, Inhabited\n\n");
        text += &readers(body, shape, &own);
        if ty.bounded() {
            text += &limits(shape, &own);
        }
    }
    text
}

fn readers(body: &str, shape: &Shape, own: &str) -> String {
    let mut text = String::new();
    for variant in shape.variants.iter().filter(|_| !shape.record) {
        let (name, plain) = (escaped(&variant.name), &variant.name);
        let other = if shape.variants.len() > 1 {
            "\n  | _ => "
        } else {
            ""
        };
        let blanks = " _".repeat(variant.fields.len());
        if body.contains(&format!("({own}.is{plain} ")) {
            let end = if other.is_empty() { "" } else { "false" };
            let _ = writeln!(
                text,
                "def {own}.is{plain} : {own} → Bool\n  | .{name}{blanks} => true{other}{end}\n"
            );
        }
        if body.contains(&format!("({own}.get{plain} ")) {
            let types: Vec<Type> = variant.fields.iter().map(|(_, ty)| ty.clone()).collect();
            let result = match types.as_slice() {
                [only] => only.lean(),
                _ => Type::Tuple(types).lean(),
            };
            let names: Vec<String> = (0..variant.fields.len())
                .map(|at| format!("x{at}"))
                .collect();
            let end = if other.is_empty() { "" } else { "default" };
            let _ = writeln!(
                text,
                "def {own}.get{plain} : {own} → {}\n  | .{name} {} => ({}){other}{end}\n",
                bare(&result),
                names.join(" "),
                names.join(", ")
            );
        }
    }
    text
}

fn limits(shape: &Shape, own: &str) -> String {
    let all = |parts: Vec<String>| {
        if parts.is_empty() {
            "true".to_string()
        } else {
            parts.join(" && ")
        }
    };
    if shape.record {
        let parts = shape.fields().iter();
        let parts = parts.filter_map(|(name, ty)| ty.fits(&format!("p.{}", escaped(name)), 0));
        return format!(
            "def {own}.fits (p : {own}) : Bool := {}\n\n",
            all(parts.collect())
        );
    }
    let mut text = format!("def {own}.fits : {own} → Bool\n");
    for variant in &shape.variants {
        let names: Vec<String> = (0..variant.fields.len())
            .map(|at| format!("y{at}"))
            .collect();
        let parts = variant.fields.iter().enumerate();
        let parts = parts.filter_map(|(at, (_, ty))| ty.fits(&format!("y{at}"), 0));
        let _ = writeln!(
            text,
            "  | .{} {} => {}",
            escaped(&variant.name),
            names.join(" "),
            all(parts.collect())
        );
    }
    text + "\n"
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
    types: &[(String, Type)],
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
    let body = shapes(&body, types) + &body;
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
        if body.contains(&format!(" {name}.bits ")) {
            let _ = writeln!(text, "def {name}.bits : Int := {}\n", width.bits);
        }
        if body.contains(&format!("({name}.flip ")) {
            let flipped = if width.signed {
                "-n - 1".to_string()
            } else {
                format!("{high} - n")
            };
            let _ = writeln!(text, "def {name}.flip (n : Int) : Int := {flipped}\n");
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
