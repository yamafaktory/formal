//! The equality and the limits of a type that holds itself in a list or in an `Option`, which Lean
//! derives for no such type.

use std::fmt::Write as _;

use super::{
    lean::escaped,
    shapes::{
        Shape,
        Variant,
    },
    types::Type,
};

const SAME_LIST: &str = "def OWN.same'list : (a b : List OWN) → Decidable (a = b)
  | [], [] => .isTrue rfl
  | [], _ :: _ => .isFalse (by intro e; cases e)
  | _ :: _, [] => .isFalse (by intro e; cases e)
  | a :: as, b :: bs =>
    match OWN.same a b, OWN.same'list as bs with
    | .isTrue h, .isTrue hs => .isTrue (by subst h hs; rfl)
    | .isFalse h, _ => .isFalse (by intro e; cases e; exact h rfl)
    | _, .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
";
const SAME_OPTION: &str = "def OWN.same'option : (a b : Option OWN) → Decidable (a = b)
  | none, none => .isTrue rfl
  | none, some _ => .isFalse (by intro e; cases e)
  | some _, none => .isFalse (by intro e; cases e)
  | some a, some b =>
    match OWN.same a b with
    | .isTrue h => .isTrue (by subst h; rfl)
    | .isFalse h => .isFalse (by intro e; cases e; exact h rfl)
";
const FITS_LIST: &str = "def OWN.fits'list : List OWN → Bool
  | [] => true
  | y :: ys => OWN.fits y && OWN.fits'list ys
";
const FITS_OPTION: &str = "def OWN.fits'option : Option OWN → Bool
  | none => true
  | some y => OWN.fits y
";

fn side(ty: &Type) -> Option<&'static str> {
    match ty {
        Type::Itself(_) => Some(""),
        Type::List(inner) if inner.holds_itself() => Some("'list"),
        Type::Option(inner) if inner.holds_itself() => Some("'option"),
        _ => None,
    }
}

fn sides(shape: &Shape) -> Vec<&'static str> {
    let fields = shape.variants.iter().flat_map(|variant| &variant.fields);
    let mut found: Vec<&str> = fields.filter_map(|(_, ty)| side(ty)).collect();
    found.retain(|side| !side.is_empty());
    found.sort_unstable();
    found.dedup();
    found
}

pub(super) fn is_nested(shape: &Shape) -> bool {
    !sides(shape).is_empty()
}

fn case(shape: &Shape, variant: &Variant) -> String {
    if shape.record {
        ".mk".to_string()
    } else {
        format!(".{}", escaped(&variant.name))
    }
}

fn names(letter: char, count: usize) -> String {
    (0..count).fold(String::new(), |mut text, at| {
        let _ = write!(text, " {letter}{at}");
        text
    })
}

fn tests(own: &str, variant: &Variant) -> String {
    let count = variant.fields.len();
    if count == 0 {
        return " .isTrue rfl\n".to_string();
    }
    let fields = variant.fields.iter().enumerate();
    let asked: Vec<String> = fields
        .map(|(at, (_, ty))| match side(ty) {
            Some(side) => format!("{own}.same{side} a{at} b{at}"),
            None => format!("decEq a{at} b{at}"),
        })
        .collect();
    let mut text = format!("\n    match {} with\n", asked.join(", "));
    let held: Vec<String> = (0..count).map(|at| format!(".isTrue h{at}")).collect();
    let _ = writeln!(
        text,
        "    | {} => .isTrue (by subst{}; rfl)",
        held.join(", "),
        names('h', count)
    );
    for at in 0..count {
        let mut held = vec!["_"; count];
        held[at] = ".isFalse h";
        let _ = writeln!(
            text,
            "    | {} => .isFalse (by intro e; cases e; exact h rfl)",
            held.join(", ")
        );
    }
    text
}

pub(super) fn equality(shape: &Shape, own: &str) -> String {
    let mut text = format!("mutual\ndef {own}.same : (a b : {own}) → Decidable (a = b)\n");
    for one in &shape.variants {
        let (left, count) = (case(shape, one), one.fields.len());
        for other in &shape.variants {
            let right = case(shape, other);
            if one.name == other.name {
                let (a, b) = (names('a', count), names('b', count));
                let _ = write!(text, "  | {left}{a}, {right}{b} =>{}", tests(own, one));
            } else {
                let (a, b) = (" _".repeat(count), " _".repeat(other.fields.len()));
                let _ = writeln!(
                    text,
                    "  | {left}{a}, {right}{b} => .isFalse (by intro e; cases e)"
                );
            }
        }
    }
    for side in sides(shape) {
        let held = if side == "'list" {
            SAME_LIST
        } else {
            SAME_OPTION
        };
        text += &held.replace("OWN", own);
    }
    let _ = writeln!(text, "end\n\ninstance : DecidableEq {own} := {own}.same\n");
    text
}

pub(super) fn limits(shape: &Shape, own: &str) -> String {
    let mut text = format!("mutual\ndef {own}.fits : {own} → Bool\n");
    for variant in &shape.variants {
        let fields = variant.fields.iter().enumerate();
        let tested: Vec<Option<String>> = fields
            .map(|(at, (_, ty))| match side(ty) {
                Some(side) => Some(format!("{own}.fits{side} y{at}")),
                None => ty.fits(&format!("y{at}"), 0),
            })
            .collect();
        let taken = tested.iter().enumerate();
        let taken: String = taken
            .map(|(at, test)| {
                test.as_ref()
                    .map_or(" _".to_string(), |_| format!(" y{at}"))
            })
            .collect();
        let parts: Vec<String> = tested.into_iter().flatten().collect();
        let _ = writeln!(
            text,
            "  | {}{taken} => {}",
            case(shape, variant),
            if parts.is_empty() {
                "true".to_string()
            } else {
                parts.join(" && ")
            }
        );
    }
    for side in sides(shape) {
        let held = if side == "'list" {
            FITS_LIST
        } else {
            FITS_OPTION
        };
        text += &held.replace("OWN", own);
    }
    text + "end\n\n"
}
