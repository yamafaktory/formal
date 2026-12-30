//! A value of a type of the code, made from its fields.

use tree_sitter::Node;

use super::{
    lean::{
        escaped,
        typed,
    },
    outside::WITH,
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::Type,
};

impl<'t> Translator<'_, 't> {
    pub(super) fn made(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Value> {
        let ty = form.part("type").ok_or_else(|| self.unknown(node))?;
        let entries: Vec<Node<'t>> = form.all("entry").collect();
        if let Some(outside) = self.outside_owner(node, ty)? {
            let name = self.whole_path(self.syntax.text(ty));
            return self.made_outside(node, &name, outside, &entries, form.part("base"));
        }
        let (name, variant) = self.cased(node, ty)?;
        let (name, variant) = (name.as_str(), variant.as_deref());
        if let Some(base) = form.part("base") {
            let ty = self.known(node, name)?;
            if matches!(self.types.head(&ty), Type::Outside(_)) {
                return self.made_outside(node, name, ty, &entries, Some(base));
            }
            let base = self.value(base)?;
            let ty = self.known(node, name)?;
            self.hands_over(node, &ty)?;
            self.same(node, &base.ty, &ty)?;
            let base = self.held(base);
            let mut texts = Vec::new();
            for (name, value) in self.entries(&entries)? {
                let name = name.ok_or_else(|| self.unknown(node))?;
                let held = self.field(node, &base, &name)?;
                self.same(node, &held.ty, &value.ty)?;
                texts.push(format!("{} := {}", escaped(&name), value.text));
            }
            return Ok(Value {
                text: format!("{{ {} with {} }}", base.text, texts.join(", ")),
                ty,
            });
        }
        self.build(node, name, variant, &entries)
    }

    fn entries(&mut self, nodes: &[Node<'t>]) -> Outcome<Vec<(Option<String>, Value)>> {
        let mut names = Vec::new();
        let mut parts = Vec::new();
        for node in nodes {
            match self.syntax.form(*node) {
                Some(form) if form.kind == "entry" => {
                    let name = form.part("name");
                    let value = form.part("value").or(name);
                    names.push(name.map(|name| self.syntax.text(name).to_string()));
                    parts.push(value.ok_or_else(|| self.unknown(*node))?);
                }
                _ => {
                    names.push(None);
                    parts.push(*node);
                }
            }
        }
        Ok(names.into_iter().zip(self.values(&parts)?).collect())
    }

    /// The type of the literal that `ty` names, when no file here declares it. The last word of a path
    /// is a variant when the one before names a type too.
    fn outside_owner(&mut self, node: Node<'t>, ty: Node<'t>) -> Outcome<Option<Type>> {
        let name = self.syntax.text(ty);
        let plain = |letter: char| letter.is_alphanumeric() || matches!(letter, '_' | ':');
        let own = name.split("::").any(|word| word == "Self");
        if !self.reach.open || own || !name.chars().all(plain) {
            return Ok(None);
        }
        let upper = |word: &str| word.starts_with(char::is_uppercase);
        let above = ty.child_by_field_name("path");
        let above = above.filter(|above| {
            let above = self.syntax.text(*above);
            upper(above.rsplit("::").next().unwrap_or(above))
        });
        let owner = above.unwrap_or(ty);
        let generic = self.generics.iter().any(|(held, _)| *held == name);
        if generic
            || self.lone_case(node, name)?.is_some()
            || self.types_here(name)
            || self.types_here(self.syntax.text(owner))
        {
            return Ok(None);
        }
        let known = owner.kind() != "identifier" && !matches!(self.ty(owner)?, Type::Outside(_));
        Ok((!known).then(|| self.type_at(self.syntax.text(owner))))
    }

    /// A value of a type whose fields no file here tells. Only the value is unknown then, and each
    /// field goes into it. A field that can hold a reference to change through gives a refusal.
    fn made_outside(
        &mut self,
        node: Node<'t>,
        name: &str,
        ty: Type,
        entries: &[Node<'t>],
        base: Option<Node<'t>>,
    ) -> Outcome<Value> {
        let around = ["reference_expression", "parenthesized_expression"];
        let whole = |entry: Node<'t>| {
            let mut whole = entry;
            while let Some(above) = whole.parent().filter(|held| around.contains(&held.kind())) {
                whole = above;
            }
            whole
        };
        let lends = |entry: &Node<'t>| self.lends_itself(whole(*entry));
        let can_lend = !name.split("::").any(|word| self.holds_no_reference(word));
        if !self.reach.open || can_lend && entries.iter().chain(&base).any(lends) {
            return Err(self.unknown(node));
        }
        self.hands_over(node, &ty)?;
        self.owns(node, &ty);
        let parts: Vec<Node<'t>> = entries.iter().copied().chain(base).collect();
        let (names, values): (Vec<_>, Vec<_>) = self.entries(&parts)?.into_iter().unzip();
        let names: Option<Vec<String>> = names.into_iter().take(entries.len()).collect();
        let whole = match names {
            Some(names) if !entries.is_empty() => {
                let rest = base.map_or("", |_| " and the rest of another value");
                format!("{name}{WITH}the fields {}{rest}", names.join(", "))
            }
            _ => name.to_string(),
        };
        self.asked(node, whole, &values, Some(ty), false)
    }

    /// Whether the value of `node` can be or hold a `&mut` that `node` names itself. The answer of a
    /// call that keeps one is not among these, because the call decides that on its own.
    fn lends_itself(&self, node: Node<'t>) -> bool {
        match node.kind() {
            "identifier" | "self" => {
                let name = self.syntax.text(node);
                let is_outside = self.find(name).is_some_and(|held| {
                    matches!(self.types.head(&held.ty), Type::Outside(_))
                        || self.answered(&held.ty).is_some()
                });
                !is_outside && (self.frame.lent.contains(&name) || self.can_write(node))
            }
            "mutable_specifier" | "closure_expression" | "macro_invocation" => true,
            "call_expression" => {
                let part = |name: &str| node.child_by_field_name(name);
                let called = part("function").map_or("", |name| self.syntax.text(name));
                let last = called.rsplit("::").next().unwrap_or(called);
                let wraps = last.starts_with(char::is_uppercase)
                    || called.contains("::") && ["from", "new"].contains(&last);
                wraps && part("arguments").is_none_or(|held| self.lends_itself(held))
            }
            _ => Syntax::children(node)
                .into_iter()
                .any(|child| self.lends_itself(child)),
        }
    }

    pub(super) fn build(
        &mut self,
        node: Node<'t>,
        name: &str,
        variant: Option<&str>,
        entries: &[Node<'t>],
    ) -> Outcome<Value> {
        let ty = self.known(node, name)?;
        if let (Type::Named(..), Type::List(item)) = (&ty, self.types.head(&ty)) {
            let mut texts = Vec::new();
            for (name, value) in self.entries(entries)? {
                if name.is_some() {
                    return Err(self.unknown(node));
                }
                self.same(node, &value.ty, &item)?;
                texts.push(value.text);
            }
            self.new.push(node.id());
            let text = format!("[{}]", texts.join(", "));
            return Ok(Value { text, ty });
        }
        if matches!(self.types.head(&ty), Type::Outside(_)) {
            let whole = variant.map_or(name.to_string(), |variant| format!("{name}::{variant}"));
            return self.made_outside(node, &whole, ty, entries, None);
        }
        let Type::Shape(shape) = self.types.head(&ty) else {
            return Err(self.unknown(node));
        };
        let fields = match variant {
            Some(variant) => shape.variant(variant).map(|held| held.fields.as_slice()),
            None => shape.record.then(|| shape.fields()),
        };
        let fields = fields.ok_or_else(|| self.unknown(node))?;
        self.hands_over(node, &ty)?;
        let mut given: Vec<Option<Value>> = fields.iter().map(|_| None).collect();
        if !shape.hidden.is_empty() {
            return Err(refusal(
                node,
                &format!("formal cannot model the field `{}`", shape.hidden[0]),
            ));
        }
        for (at, (name, value)) in self.entries(entries)?.into_iter().enumerate() {
            let at = match name {
                Some(name) => fields.iter().position(|(held, _)| *held == name),
                None => Some(at),
            };
            let Some(at) = at.filter(|at| given.get(*at).is_some_and(Option::is_none)) else {
                return Err(self.unknown(node));
            };
            let value = self.behind(node, value, &fields[at].1)?;
            let value = self.coerced(value, &fields[at].1);
            self.same(node, &value.ty, &fields[at].1)?;
            given[at] = Some(value);
        }
        let mut texts = Vec::new();
        for (value, (_, ty)) in given.into_iter().zip(fields) {
            let value = match value {
                Some(value) => value.text,
                None if self.language.setting("missing") == Some("zero") => ty
                    .zero()
                    .ok_or_else(|| refusal(node, "formal does not know a value left out here"))?,
                None => return Err(refusal(node, "a value is left out here")),
            };
            texts.push(value);
        }
        let text = self.assembled(&ty, variant, texts);
        self.owns(node, &ty);
        Ok(Value { text, ty })
    }

    pub(super) fn assembled(
        &mut self,
        ty: &Type,
        variant: Option<&str>,
        texts: Vec<String>,
    ) -> String {
        let Type::Shape(shape) = self.types.head(ty) else {
            return String::new();
        };
        let own = typed(&shape.name);
        match variant {
            Some(variant) if texts.is_empty() && shape.arguments.is_empty() => {
                format!("{own}.{}", escaped(variant))
            }
            Some(variant) if texts.is_empty() => {
                let held = self.lean_type(ty);
                format!("({own}.{} : {held})", escaped(variant))
            }
            Some(variant) => format!("({own}.{} {})", escaped(variant), texts.join(" ")),
            None => {
                let texts: Vec<String> = shape
                    .fields()
                    .iter()
                    .zip(texts)
                    .map(|((name, _), text)| format!("{} := {text}", escaped(name)))
                    .collect();
                let held = if shape.arguments.is_empty() {
                    own
                } else {
                    self.lean_type(ty)
                };
                format!("({{ {} }} : {held})", texts.join(", "))
            }
        }
    }
}
