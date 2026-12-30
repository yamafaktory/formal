//! A function of the code that formal cannot translate, as one that nothing is known about. It can
//! stop the program, and it can leave any value behind each reference that it can write through.

use std::{
    fmt::Write,
    rc::Rc,
};

use tree_sitter::Node;

use super::{
    Refusal,
    foreign::{
        commented,
        fitted,
        gap,
    },
    generic::Instance,
    lean::{
        Definition,
        defined,
    },
    lent::Done,
    locks::AFTER_OWN,
    outside::{
        COUNT,
        STATE,
    },
    translate::{
        Outcome,
        Translator,
    },
    types::Type,
};

const PLAIN: [&str; 14] = [
    "Arc", "BTreeMap", "BTreeSet", "Box", "HashMap", "HashSet", "Option", "PathBuf", "Rc",
    "Result", "String", "Vec", "VecDeque", "bool",
];

#[derive(Clone)]
pub(super) struct Hole {
    pub(super) name: String,
    takes: Vec<Type>,
    gives: Vec<Type>,
    why: String,
    code: String,
}

impl Hole {
    pub(super) fn with_types(&self, change: &mut dyn FnMut(&Type) -> Type) -> Hole {
        Hole {
            takes: self.takes.iter().map(&mut *change).collect(),
            gives: self.gives.iter().map(&mut *change).collect(),
            ..self.clone()
        }
    }

    fn render(&self) -> String {
        let name = &self.name;
        let mut heads = format!("(n : {STATE})");
        let mut names: Vec<String> = Vec::new();
        for (at, ty) in self.takes.iter().enumerate() {
            let _ = write!(heads, " (x{at} : {})", ty.lean());
            names.push(format!("x{at}"));
        }
        let inner = match self.gives.as_slice() {
            [] => "Unit".to_string(),
            [only] => only.lean(),
            parts => Type::Tuple(parts.to_vec()).lean(),
        };
        let own: Vec<String> = self.takes.iter().map(Type::lean).collect();
        let given: Vec<String> = self.gives.iter().map(Type::lean).collect();
        let whole = |parts: &[String]| {
            let parts = parts.iter().cloned().chain([STATE.to_string()]);
            parts.collect::<Vec<_>>().join(" × ")
        };
        let answers: Vec<String> = (0..self.gives.len()).map(|at| format!("y{at}")).collect();
        let pattern = match answers.as_slice() {
            [] => "_".to_string(),
            [only] => only.clone(),
            parts => format!("({})", parts.join(", ")),
        };
        let given_here = match names.as_slice() {
            [only] => only.clone(),
            parts => format!("({})", parts.join(", ")),
        };
        let after = format!("{AFTER_OWN} n \"{name}\" {given_here}");
        let kept = self.gives.iter().zip(&answers);
        let kept: Vec<String> = kept
            .map(|(ty, name)| fitted(ty, name, 9).unwrap_or_else(|| name.clone()))
            .chain([after])
            .collect();
        let kept = match kept.as_slice() {
            [only] => only.clone(),
            parts => format!("({})", parts.join(", ")),
        };
        let head = match names.as_slice() {
            [] => "n".to_string(),
            names => format!("({}, n)", names.join(", ")),
        };
        let given = whole(&given);
        format!(
            "/-- `{name}` is in the code, and formal could not translate it: {}. Nothing here says \
             what it answers, or if it stops. `n` counts the calls. {} -/\nopaque {name}.any {heads} : \
             Option ({inner})\n\ndef {name} (input : {}) : Option ({given}) :=\n  let {head} := \
             input\n  ({name}.any n{}).map (fun {pattern} => {kept})\n\n",
            self.why,
            gap(&self.code),
            whole(&own),
            names
                .iter()
                .fold(String::new(), |text, name| text + " " + name),
        )
    }
}

pub(super) fn holes(found: &[Hole]) -> String {
    found.iter().map(Hole::render).collect()
}

impl<'t> Translator<'_, 't> {
    fn can_keep(&self, node: Node<'t>, seen: &mut Vec<&'t str>) -> bool {
        match node.kind() {
            "reference_type" | "pointer_type" | "dynamic_type" | "abstract_type" | "lifetime" => {
                return true;
            }
            "type_identifier" => {
                let word = self.syntax.text(node);
                if seen.contains(&word) || PLAIN.contains(&word) {
                    return false;
                }
                seen.push(word);
                if word == "Self" {
                    let mut around = std::iter::successors(Some(node), Node::parent);
                    let function = around.find(|node| node.kind() == "function_item");
                    let owner = function.and_then(|function| self.owner(function));
                    return owner.is_none_or(|owner| self.can_keep(owner, seen));
                }
                let own = self.look(&["record", "choice", "alias"], word);
                return if own.is_empty() {
                    !word.ends_with("Error")
                } else {
                    own.iter().any(|node| self.can_keep(*node, seen))
                };
            }
            _ => {}
        }
        let mut cursor = node.walk();
        node.named_children(&mut cursor)
            .any(|child| self.can_keep(child, seen))
    }

    /// The asked function as one unknown part, and the definition whose inputs the spec lists.
    /// Whether the answer of `function` can refer to what the function can change.
    pub(super) fn hands_out(&self, function: Node<'t>) -> bool {
        let form = self.syntax.form(function);
        let Some(result) = form.and_then(|form| form.part("result")) else {
            return false;
        };
        let text = self.syntax.text(result);
        text.contains('&') && text.contains("mut ")
            || !self.lent_names(function).is_empty() && self.can_keep(result, &mut Vec::new())
    }

    pub(super) fn whole_gap(
        &mut self,
        name: &'t str,
        node: Node<'t>,
        why: Refusal,
    ) -> Outcome<Definition> {
        self.hole(name, node, None, why.clone())?;
        let done = self.done.last().cloned().ok_or(why)?;
        let count = done.parameters.len() - 1;
        let names = (0..count).map(|at| format!("x{at}"));
        let names = names.chain([COUNT.to_string()]);
        Ok(Definition {
            name: defined(&done.name),
            parameters: names.zip(done.parameters.iter().cloned()).collect(),
            result: done.gives(),
            lines: Vec::new(),
            changed: Vec::new(),
            recursive: false,
        })
    }

    pub(super) fn hole(
        &mut self,
        name: &'t str,
        node: Node<'t>,
        instance: Option<Instance<'t>>,
        why: Refusal,
    ) -> Outcome<()> {
        let lean = self.lean_name(name, node, instance.as_ref());
        let from = std::mem::replace(&mut self.from, self.syntax.module_of(node));
        let generics = match instance {
            Some(instance) => instance.generics,
            None => self.generics(node)?,
        };
        let generics = std::mem::replace(&mut self.generics, generics);
        let owner = self.owner_here(node)?;
        let before = std::mem::replace(&mut self.frame.owner, owner);
        let signature = self.signature(node);
        self.frame.owner = before;
        let passed = !self.functions_passed().is_empty();
        self.generics = generics;
        self.from = from;
        let signature = signature?;
        let mut lent = self.lent_names(node);
        let asked = self.reach.gap.is_some();
        let linked = !asked && (passed || self.hands_out(node));
        if linked || self.open.contains(&lean) || node.has_error() {
            return Err(why);
        }
        lent.push(COUNT);
        let mut names = Vec::new();
        let mut parameters = Vec::new();
        for (name, ty) in signature.parameters {
            let ty = ty.and_then(|ty| self.types.kept(&ty, self.integer));
            names.push(name);
            parameters.push(ty.ok_or_else(|| why.clone())?);
        }
        let takes = parameters.clone();
        names.push(COUNT);
        parameters.push(Type::Int(STATE));
        let result = signature.result.unwrap_or(Type::Unit);
        let result = self.types.kept(&result, self.integer);
        let result = result
            .filter(|ty| *ty != Type::Never)
            .ok_or_else(|| why.clone())?;
        let at = |name: &&str| names.iter().position(|held| held == name);
        let done = Done {
            name: lean.clone(),
            parameters,
            result,
            longer: Vec::new(),
            lent: lent.iter().filter_map(at).collect(),
            counts: true,
        };
        let mut gives = match done.gives() {
            Type::Tuple(parts) => parts,
            only => vec![only],
        };
        gives.pop();
        let line = why
            .line
            .map_or_else(String::new, |line| format!("line {line}, "));
        let why = commented(&format!("{line}{}", why.what));
        self.holes.push(Hole {
            name: defined(&lean),
            code: self.syntax.text(node).to_string(),
            takes,
            gives,
            why: why.split_whitespace().collect::<Vec<_>>().join(" "),
        });
        self.done.push(Rc::new(done));
        Ok(())
    }
}
