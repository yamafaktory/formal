//! The Lean text around a translated function: its helpers, its inputs and its first property.

use std::{
    collections::{
        BTreeSet,
        HashMap,
        HashSet,
    },
    fmt::Write,
};

use super::{
    circles,
    faults::FAULT,
    foreign::{
        Foreign,
        declarations,
        functions,
    },
    helpers::{
        lemmas,
        needed,
    },
    holes::{
        Hole,
        holes,
    },
    leaving::returns_after_loops,
    locks::recorded,
    outside::COUNT,
    shapes::Shape,
    types::{
        Type,
        projection,
        width_of,
    },
    unread::Closed,
};

#[derive(Clone)]
pub(super) struct Definition {
    pub(super) name: String,
    pub(super) parameters: Vec<(String, Type)>,
    pub(super) result: Type,
    pub(super) lines: Vec<(usize, String)>,
    pub(super) changed: Vec<String>,
    pub(super) recursive: bool,
}

#[derive(Clone)]
pub(super) struct Table {
    pub(super) node: usize,
    pub(super) name: String,
    pub(super) ty: String,
    pub(super) text: String,
}

const LONG: usize = 2000;
const PART: usize = 20_000;

impl Table {
    fn render(&self) -> String {
        let (name, ty) = (&self.name, bare(&self.ty));
        if self.text.len() <= PART {
            return format!("def {name} : {ty} := {}\n\n", self.text);
        }
        let mut text = String::new();
        let mut names = Vec::new();
        for part in parts(&self.text[1..self.text.len() - 1]) {
            let own = format!("{name}'{}", names.len());
            let _ = writeln!(text, "def {own} : {ty} := [{part}]\n");
            names.push(own);
        }
        let _ = writeln!(
            text,
            "def {name} : {ty} := List.flatten [{}]\n",
            names.join(", ")
        );
        text
    }
}

fn parts(items: &str) -> Vec<&str> {
    let mut found = Vec::new();
    let (mut depth, mut start, mut quote, mut before) = (0_usize, 0, None, ' ');
    let mut skipped = false;
    for (at, letter) in items.char_indices() {
        if skipped {
            skipped = false;
        } else if let Some(end) = quote {
            skipped = letter == '\\';
            if letter == end {
                quote = None;
            }
        } else {
            match letter {
                '"' => quote = Some(letter),
                '\'' if !before.is_alphanumeric() && before != '_' => quote = Some(letter),
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth = depth.saturating_sub(1),
                ',' if depth == 0 && at - start > PART / 2 => {
                    found.push(items[start..at].trim());
                    start = at + 1;
                }
                _ => {}
            }
        }
        before = letter;
    }
    found.push(items[start..].trim());
    found
}

const UNICODE: &str = "Formal.Unicode.";
const KEYWORDS: [&str; 142] = [
    "StateRefT",
    "abbrev",
    "add_decl_doc",
    "at",
    "attribute",
    "axiom",
    "bif",
    "break",
    "by",
    "by_elab",
    "calc",
    "catch",
    "cbv_eval",
    "cbv_simproc",
    "class",
    "coinductive",
    "continue",
    "dbg_trace",
    "decreasing_by",
    "def",
    "deriving",
    "do",
    "docs_to_verso",
    "dsimproc",
    "dsimproc_decl",
    "elab",
    "elab_rules",
    "elab_stx_quot",
    "else",
    "end",
    "ensures",
    "eval_prec",
    "eval_prio",
    "example",
    "exists",
    "export",
    "extends",
    "finally",
    "for",
    "forall",
    "from",
    "fun",
    "generalizing",
    "given",
    "grind_pattern",
    "have",
    "haveI",
    "hiding",
    "idbg",
    "if",
    "import",
    "in",
    "include",
    "include_str",
    "inductive",
    "infix",
    "infixl",
    "infixr",
    "init_quot",
    "initialize",
    "instance",
    "leading_parser",
    "let",
    "letI",
    "let_delayed",
    "let_expr",
    "let_fun",
    "let_tmp",
    "local",
    "logNamedError",
    "macro",
    "macro_rules",
    "match",
    "match_expr",
    "matches",
    "max_prec",
    "meta",
    "mod_cast",
    "mut",
    "mutual",
    "namespace",
    "nat_lit",
    "no_index",
    "nofun",
    "nomatch",
    "noncomputable",
    "nonrec",
    "notation",
    "omit",
    "opaque",
    "open",
    "partial",
    "postfix",
    "prefix",
    "private",
    "protected",
    "public",
    "recall",
    "renaming",
    "repeat",
    "reprove",
    "requires",
    "return",
    "run_cmd",
    "run_elab",
    "run_meta",
    "scoped",
    "seal",
    "section",
    "set_option",
    "show",
    "show_term",
    "show_term_elab",
    "simproc",
    "simproc_decl",
    "sorry",
    "structure",
    "suffices",
    "syntax",
    "tactic_alt",
    "tactic_name",
    "tactic_tag",
    "termination_by",
    "test_extern",
    "then",
    "theorem",
    "throwError",
    "throwErrorAt",
    "throws",
    "try",
    "unif_hint",
    "universe",
    "unless",
    "unlock_limits",
    "unsafe",
    "unseal",
    "until",
    "using",
    "variable",
    "where",
    "while",
    "with",
];

/// The words that `formal check` refuses in a spec, because Lean code with them can run a program.
const REFUSED: [&str; 32] = [
    "BaseIO",
    "EIO",
    "Elab",
    "IO",
    "Lean",
    "Meta",
    "ProofWidgets",
    "Qq",
    "attribute",
    "by_elab",
    "command_elab",
    "declare_syntax_cat",
    "def_wanted",
    "delab",
    "elab",
    "elab_rules",
    "env_linter",
    "eval%",
    "extern",
    "formal_maybe",
    "implemented_by",
    "include_str",
    "instance_wanted",
    "macro",
    "macro_rules",
    "proof_wanted",
    "syntax",
    "tactic_elab",
    "term_elab",
    "theorem_wanted",
    "timeit",
    "type_of%",
];

fn is_refused(name: &str) -> bool {
    REFUSED.contains(&name)
        || ["run_", "unsafe", "dbg_trace"]
            .iter()
            .any(|start| name.starts_with(start))
        || name.ends_with("initialize")
        || name.contains("simproc")
}

pub(super) fn holds_refused(text: &str) -> bool {
    let starts = [
        "eval", "exit", "guard", "lint", "html", "widget", "sample", "test", "formal",
    ];
    let mut commands = text.split('#').skip(1);
    commands.any(|rest| starts.iter().any(|start| rest.starts_with(start)))
        || ["@[", "println!", "type_of%", "eval%"]
            .iter()
            .any(|held| text.contains(held))
        || text
            .split(|letter: char| !(letter.is_ascii_alphanumeric() || letter == '_'))
            .map(|word| word.trim_start_matches(|letter: char| letter.is_ascii_digit()))
            .any(is_refused)
}

/// `name` with a mark inside that no name of the code can hold, when `formal check` would refuse it.
pub(super) fn allowed(name: &str) -> String {
    if !is_refused(name) {
        return name.to_string();
    }
    let inner = ["initialize", "simproc"].iter();
    let at = match inner.filter_map(|word| name.rfind(word)).max() {
        Some(at) => at + 1,
        None if name.starts_with("run_") => 3,
        None if name.starts_with("unsafe") || name.starts_with("dbg_") => 1,
        None => name.len() - 1,
    };
    format!("{}'{}", &name[..at], &name[at..])
}

pub(super) fn escaped(name: &str) -> String {
    let name = &*allowed(name);
    if CALLED.contains(&name) {
        return format!("{name}'");
    }
    let plain = name
        .chars()
        .all(|letter| letter.is_ascii_alphanumeric() || "_'".contains(letter));
    if plain && !KEYWORDS.contains(&name) && name != "_" {
        name.to_string()
    } else {
        format!("«{name}»")
    }
}

/// Tells `name` apart from the same name of another thing, inside the quotes that `escaped` adds.
pub(super) fn marked_apart(name: &mut String) {
    let end = name.strip_suffix('»').map_or(name.len(), str::len);
    name.insert(end, '\'');
}

/// The functions of Lean that a model calls by a plain name, and the ones that Lean gives to each
/// type.
const CALLED: [&str; 9] = [
    "decide", "default", "max", "min", "mk", "none", "pure", "rec", "some",
];

const TAKEN: [&str; 19] = [
    "Bool",
    "Char",
    "Decidable",
    "DecidableEq",
    "Float",
    "Inhabited",
    "Int",
    "Lang",
    "List",
    "Nat",
    "Option",
    "Prop",
    "Repr",
    "Sort",
    "String",
    "Type",
    "Unit",
    "false",
    "true",
];

pub(super) fn defined(name: &str) -> String {
    let name = &*allowed(name);
    let helper = width_of(name).is_some() || TAKEN.contains(&name);
    if helper || KEYWORDS.contains(&name) {
        format!("{name}'")
    } else {
        escaped(name)
    }
}

pub(super) fn typed(name: &str) -> String {
    if TAKEN.contains(&name) {
        format!("{name}'")
    } else {
        escaped(name)
    }
}

fn renamed(text: &str, old: &str, new: &str) -> String {
    let mut found = String::new();
    let mut at = 0;
    for (start, _) in text.match_indices(old) {
        let inside = |letter: char| letter.is_alphanumeric() || "_'".contains(letter);
        if !text[..start].ends_with(inside) {
            found += &text[at..start];
            found += new;
            at = start + old.len();
        }
    }
    found + &text[at..]
}

/// The order of a pair, which Lean does not choose by itself.
pub(super) const PAIR: &str = "instance {α β : Type} [Ord α] [Ord β] : Ord (α × β) := lexOrd\n\n";

fn shapes(body: &str, types: &[(String, Type)], keyed: &BTreeSet<String>) -> String {
    let mut text = String::new();
    if keyed.contains(PAIR) {
        text.push_str(PAIR);
    }
    let mut seen = HashSet::new();
    for (_, ty) in types {
        let Type::Shape(shape) = ty else { continue };
        if !seen.insert(&shape.name) {
            continue;
        }
        let own = typed(&shape.name);
        let (start, prefix) = (text.len(), shape.prefix());
        let given = joined(&shape.parameters, |name| format!(" ({name} : Type)"));
        if shape.record {
            if !shape.hidden.is_empty() {
                let _ = writeln!(
                    text,
                    "/-- Without {}: formal cannot model the type, and nothing here reads it. -/",
                    shape.hidden.join(", ")
                );
            }
            if !shape.lends.is_empty() {
                let _ = writeln!(
                    text,
                    "/-- Where the code refers to a value through {}, this holds the value itself. A \
                     change of it shows only in the values that a model gives. -/",
                    shape.lends.join(", ")
                );
            }
            let _ = writeln!(text, "structure {own}{given} where");
            for (name, ty) in shape.fields() {
                let _ = writeln!(text, "  {} : {}", escaped(name), bare(&ty.lean()));
            }
        } else {
            if shape.name == FAULT {
                text.push_str("/-- An error of the code, without its text. -/\n");
            }
            let _ = writeln!(text, "inductive {own}{given} where");
            for variant in &shape.variants {
                let _ = write!(text, "  | {}", escaped(&variant.name));
                for (name, ty) in &variant.fields {
                    let _ = write!(text, " ({} : {})", escaped(name), bare(&ty.lean()));
                }
                text.push('\n');
            }
        }
        let nested = circles::is_nested(shape);
        text.push_str(if nested {
            "  deriving Repr, Inhabited\n\n"
        } else if keyed.contains(&shape.name) {
            "  deriving DecidableEq, Repr, Inhabited, Ord\n\n"
        } else {
            "  deriving DecidableEq, Repr, Inhabited\n\n"
        });
        if nested {
            text += &circles::equality(shape, &own);
        }
        text += &readers(body, shape, &own);
        if ty.bounded() {
            text += &if nested {
                circles::limits(shape, &own)
            } else {
                limits(shape, &own)
            };
        }
        if prefix != format!("{own}.") {
            let mut held = text.split_off(start);
            for part in ["fits", "same"] {
                held = renamed(&held, &format!("{own}.{part}"), &format!("{prefix}{part}"));
            }
            text += &held;
        }
    }
    text
}

fn joined(names: &[String], each: impl Fn(&String) -> String) -> String {
    names.iter().map(each).collect::<Vec<_>>().concat()
}

fn readers(body: &str, shape: &Shape, own: &str) -> String {
    let mut text = String::new();
    let prefix = shape.prefix();
    let names = &shape.parameters;
    let whole = [&[own.to_string()], names.as_slice()].concat().join(" ");
    let takes = joined(names, |name| format!(" {{{name} : Type}}"));
    let filled = takes.clone() + &joined(names, |name| format!(" [Inhabited {name}]"));
    for variant in shape.variants.iter().filter(|_| !shape.record) {
        let (name, plain) = (escaped(&variant.name), &variant.name);
        let other = if shape.variants.len() > 1 {
            "\n  | _ => "
        } else {
            ""
        };
        let blanks = " _".repeat(variant.fields.len());
        if body.contains(&format!("({prefix}is{plain} ")) {
            let end = if other.is_empty() { "" } else { "false" };
            let _ = writeln!(
                text,
                "def {prefix}is{plain}{takes} : {whole} → Bool\n  | .{name}{blanks} => true{other}{end}\n"
            );
        }
        if body.contains(&format!("({prefix}get{plain} ")) {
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
                "def {prefix}get{plain}{filled} : {whole} → {}\n  | .{name} {} => ({}){other}{end}\n",
                bare(&result),
                names.join(" "),
                names.join(", ")
            );
        }
    }
    text
}

fn limits(shape: &Shape, own: &str) -> String {
    let prefix = shape.prefix();
    let names = &shape.parameters;
    let whole = [&[own.to_string()], names.as_slice()].concat().join(" ");
    let tests = joined(names, |name| {
        format!(" {{{name} : Type}} (fits{name} : {name} → Bool)")
    });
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
            "def {prefix}fits{tests} (p : {whole}) : Bool := {}\n\n",
            all(parts.collect())
        );
    }
    let mut text = format!("def {prefix}fits{tests} : {whole} → Bool\n");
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
        let parameters = self.parameters.iter().enumerate();
        let (last, first): (Vec<_>, Vec<_>) =
            parameters.partition(|(_, (name, _))| name == "input");
        for (at, (name, ty)) in first.into_iter().chain(last) {
            let value = projection("input", at, self.parameters.len());
            let word = if self.changed.contains(name) {
                "let mut"
            } else {
                "let"
            };
            let _ = writeln!(text, "  {word} {name} : {} := {value}", bare(&ty.lean()));
        }
        let kept = if self.recursive {
            returns_after_loops(&self.lines, &self.name, &self.result.lean())
        } else {
            self.lines.clone()
        };
        for (depth, line) in &kept {
            let line = renamed(
                line,
                &format!("{} (", self.name),
                &format!("{}{suffix} (", self.name),
            );
            let _ = writeln!(text, "{}{line}", "  ".repeat(depth + 1));
        }
        if self.recursive {
            text += "partial_fixpoint\n";
        }
        text
    }
}

fn bare(ty: &str) -> &str {
    ty.strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
        .unwrap_or(ty)
}

pub(super) struct Unknown<'a> {
    pub(super) types: &'a [(String, String)],
    pub(super) calls: &'a [Foreign],
    pub(super) holes: &'a [Hole],
    pub(super) keeps: bool,
    pub(super) sources: &'a HashMap<String, String>,
    /// The types that need an order.
    pub(super) keyed: &'a BTreeSet<String>,
    /// The types of the locks that the code takes to write, each with the type of what it holds.
    pub(super) taken: &'a [(String, String)],
}

impl Unknown<'_> {
    /// Whether the code can run on the inputs of `entry` once each unknown part has a definition.
    fn is_fillable(&self, entry: &Definition) -> bool {
        let counts = entry
            .parameters
            .last()
            .is_some_and(|(name, _)| name == COUNT);
        let mut types = entry.parameters.iter().map(|(_, ty)| ty);
        counts && !self.keeps && !entry.result.holds_outside() && !types.any(Type::holds_outside)
    }

    fn doc(&self, code: &str, entry: &Definition) -> String {
        let more = if self.keeps {
            " Its answer can refer to a value that it changes, and the model gives that value as it \
             is when the function returns."
        } else {
            ""
        };
        if self.types.is_empty() && self.calls.is_empty() && self.holes.is_empty() {
            let more = more.trim_start();
            let line = if more.is_empty() { "" } else { "\n" };
            return format!("/-- code: {code}{line}{more} -/\n");
        }
        let fill = if self.is_fillable(entry) {
            format!(
                " Replace each `opaque` with a `gap:` in its comment by a `def`, and `formal check` \
                 compares `{}.whole` with the code.",
                entry.name
            )
        } else {
            String::new()
        };
        format!(
            "/-- A model of {code}. It calls or holds what formal knows nothing about.{more}{fill} -/\n"
        )
    }
}

/// The function without the count of the calls, which `formal check` compares with the code once
/// nobody holds a part of it as unknown.
fn counted(entry: &Definition, code: &str, has_valid: bool) -> String {
    let name = &entry.name;
    let count = entry.parameters.len() - 1;
    let types: Vec<Type> = entry.parameters[..count]
        .iter()
        .map(|(_, ty)| ty.clone())
        .collect();
    let input = match types.as_slice() {
        [] => Type::Unit,
        [only] => only.clone(),
        _ => Type::Tuple(types),
    };
    let given: Vec<String> = (0..count)
        .map(|at| projection("input", at, count))
        .collect();
    let given = match given.as_slice() {
        [] => "0".to_string(),
        parts => format!("({}, 0)", parts.join(", ")),
    };
    let (result, answer) = match &entry.result {
        Type::Tuple(parts) => {
            let last = parts.len() - 1;
            let kept: Vec<String> = (0..last)
                .map(|at| projection("answer", at, last + 1))
                .collect();
            match &parts[..last] {
                [only] => (only.clone(), kept[0].clone()),
                kinds => (
                    Type::Tuple(kinds.to_vec()),
                    format!("({})", kept.join(", ")),
                ),
            }
        }
        _ => (Type::Unit, "()".to_string()),
    };
    let ty = input.lean();
    let mut text = format!(
        "/-- filled code: {code} -/\ndef {name}.whole (input : \
         {}) : Option {} := ({name} {given}).map (fun answer => {answer})\n\n",
        bare(&ty),
        result.lean()
    );
    if has_valid {
        let _ = writeln!(
            text,
            "def {name}.whole.valid (input : {}) : Bool := {name}.valid {given}\n",
            bare(&ty)
        );
    }
    let _ = writeln!(
        text,
        "def {name}.whole.inputs : List {ty} := [{}, {}]\n",
        input.sample(0, ""),
        input.sample(1, "")
    );
    text
}

pub(super) fn spec(
    namespace: &str,
    code: &str,
    (tables, definitions): (&[Table], &[Definition]),
    unknown: &Unknown<'_>,
    types: &[(String, Type)],
    numbers: &[i128],
    texts: &[String],
) -> Option<String> {
    let is_open = !unknown.calls.is_empty() || !unknown.holes.is_empty();
    let closed = is_open.then(|| Closed::new((tables, definitions), types, unknown.keyed));
    let Some(closed) = &mut closed.flatten() else {
        let parts = (tables, definitions);
        let rest = (numbers, texts);
        return written(namespace, code, parts, unknown, types, None, rest);
    };
    let definitions = closed.definitions(definitions);
    let unknown = Unknown {
        calls: &closed.calls(unknown.calls),
        holes: &closed.holes(unknown.holes),
        ..*unknown
    };
    let parts = (tables, definitions.as_slice());
    let closed = Some(closed);
    written(
        namespace,
        code,
        parts,
        &unknown,
        types,
        closed,
        (numbers, texts),
    )
}

fn written(
    namespace: &str,
    code: &str,
    (tables, definitions): (&[Table], &[Definition]),
    unknown: &Unknown<'_>,
    types: &[(String, Type)],
    closed: Option<&mut Closed>,
    (numbers, texts): (&[i128], &[String]),
) -> Option<String> {
    let (entry, others) = definitions.split_last()?;
    let mut body = String::new();
    for table in tables {
        body += &table.render();
    }
    for definition in others {
        body += &(definition.render("", "") + "\n");
    }
    let doc = unknown.doc(code, entry);
    let is_gap = unknown.holes.iter().any(|hole| hole.name == entry.name);
    if matches!(entry.result, Type::Option(_)) {
        body += &(entry.render(".run", "") + "\n");
        let _ = writeln!(
            body,
            "{doc}{} : List {} := ({}.run input).toList\n",
            entry.signature(""),
            entry.result.lean(),
            entry.name
        );
    } else if !is_gap {
        body += &(entry.render("", &doc) + "\n");
    }
    let input = entry.input();
    let name = &entry.name;
    let fits = input.fits("input", 0);
    if let Some(fits) = &fits {
        let _ = writeln!(body, "{} : Bool := {fits}\n", entry.signature(".valid"));
    }
    let mut drawn = vec![input.sample(0, ""), input.sample(1, "")];
    if input.sized() || input.is_circular() {
        drawn.extend([2, 3, 4].map(|number| input.sample(number, "")));
    }
    if input.sample(1, "[]") != drawn[1] {
        for text in texts
            .iter()
            .filter(|text| !text.starts_with("([]") && text.len() < LONG)
            .take(16)
        {
            drawn.push(input.sample(1, text));
            let more = if text.ends_with(".toList)") || text.contains(": List Char)") {
                "['a', '1']"
            } else {
                "[97, 49]"
            };
            drawn.push(input.sample(1, &format!("({text} ++ {more})")));
        }
    }
    let _ = writeln!(
        body,
        "def {name}.inputs : List {} := [{}]\n",
        input.lean(),
        drawn.join(", ")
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
    if unknown.is_fillable(entry) {
        body += &counted(entry, code, fits.is_some());
    }
    let above = functions(unknown.calls, unknown.sources) + &holes(unknown.holes);
    let (above, body) = recorded(unknown.taken, &above, &body);
    let types = match closed {
        None => declarations(unknown.types) + &shapes(&body, types, unknown.keyed),
        Some(closed) => {
            let types = closed.types(types, &format!("{above}{body}"));
            declarations(&closed.outside(unknown.types))
                + &closed.declarations()
                + &shapes(&body, &types, unknown.keyed)
        }
    };
    let body = types + &above + &body;
    let helpers = needed(&body);
    let lemmas = if body.contains("\npartial_fixpoint\n") {
        lemmas(&helpers)
    } else {
        String::new()
    };
    let mut text = heading(namespace, &body, !lemmas.is_empty());
    text += &samples(&input, numbers);
    text += &helpers;
    text += &lemmas;
    text += &widths(&body);
    Some(format!("{text}{body}end {namespace}\n"))
}

/// The number of lines from which Lean can need more depth than it allows by default.
const MANY_LINES: usize = 200;
const DEPTH: usize = 8000;

fn heading(namespace: &str, body: &str, recursive: bool) -> String {
    let mut text = String::new();
    if recursive {
        text.push_str("import Formal.Recursion\n");
    }
    if body.contains(UNICODE) {
        text.push_str("import Formal.Unicode\n");
    }
    if !text.is_empty() {
        text.push('\n');
    }
    let _ = writeln!(text, "namespace {namespace}\n");
    if body
        .split("\n\n")
        .any(|part| part.lines().count() > MANY_LINES)
    {
        let _ = writeln!(text, "set_option maxRecDepth {DEPTH}\n");
    }
    text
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
