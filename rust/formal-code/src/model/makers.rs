//! A constructor or a function of a type that a call receives by its name, such as `map(Some)`.

use tree_sitter::Node;

use super::{
    closures::Closure,
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::Type,
};

pub(super) enum Maker<'t> {
    Some,
    Good,
    Bad,
    Shape(String, Option<String>),
    Function(&'t str, Node<'t>),
}

impl<'t> Translator<'_, 't> {
    pub(super) fn maker(&self, node: Node<'t>) -> Option<Maker<'t>> {
        if !self.checked() || !self.syntax.has_modules() {
            return None;
        }
        let form = self.syntax.form(node)?;
        match form.kind {
            "name" => self.maker_named(node),
            "case" => {
                let (ty, name) = (form.part("type")?, form.part("name")?);
                if let Some(path) = self.record_in(ty, self.syntax.text(name)) {
                    let holds = self.holds_values(&path, None);
                    return holds.then_some(Maker::Shape(path, None));
                }
                let (ty, name) = (self.syntax.text(ty), self.syntax.text(name));
                let owner = self.owner_named(ty);
                if self.holds_values(&owner, Some(name)) {
                    return Some(Maker::Shape(owner, Some(name.to_string())));
                }
                let path = format!("{ty}::{name}");
                let mut found = self.look(&["function"], &path);
                if found.is_empty() {
                    found = self.owned(Some(&owner), name);
                }
                match found.as_slice() {
                    [only] => Some(Maker::Function(name, *only)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn maker_named(&self, node: Node<'t>) -> Option<Maker<'t>> {
        let name = self.syntax.text(node);
        if self.find(name).is_some()
            || self.frame.locals.contains(&name)
            || !self.functions(name).is_empty()
        {
            return None;
        }
        if let Ok(Some((owner, case))) = self.lone_case(node, name) {
            let holds = self.holds_values(&owner, Some(&case));
            return holds.then_some(Maker::Shape(owner, Some(case)));
        }
        let owner = self.owner_named(name);
        if self.holds_values(&owner, None) {
            return Some(Maker::Shape(owner, None));
        }
        if self.declares(name) || self.defines(name) {
            return None;
        }
        match name {
            "Some" => Some(Maker::Some),
            "Ok" => Some(Maker::Good),
            "Err" => Some(Maker::Bad),
            _ => None,
        }
    }

    fn owner_named(&self, name: &str) -> String {
        let own = self.frame.owner.as_ref();
        let own = own.filter(|_| self.language.setting("self") == Some(name));
        own.and_then(|own| self.types.name(own))
            .unwrap_or_else(|| name.to_string())
    }

    fn holds_values(&self, owner: &str, case: Option<&str>) -> bool {
        let found = self.declaration(owner);
        let [own] = found.as_slice() else {
            return false;
        };
        let Some(form) = self.syntax.form(*own) else {
            return false;
        };
        let Some(case) = case else {
            return form.kind == "record" && form.part("item").is_some();
        };
        let mut holds = false;
        self.syntax.within(*own, &mut |form| {
            holds |= form.kind == "variant"
                && form.part("name").map(|name| self.syntax.text(name)) == Some(case)
                && form.part("item").is_some();
        });
        holds
    }

    pub(super) fn made_by(
        &mut self,
        node: Node<'t>,
        maker: &Maker<'t>,
        takes: &[Type],
        gives: &Type,
    ) -> Outcome<Closure> {
        if let Maker::Function(name, function) = maker {
            return self.own_closure(node, (name, *function), takes, gives);
        }
        let names: Vec<String> = takes.iter().map(|_| self.fresh()).collect();
        let heads: Vec<String> = names
            .iter()
            .zip(takes)
            .map(|(name, ty)| format!("({name} : {})", self.lean_type(ty)))
            .collect();
        let made = match (maker, names.as_slice(), takes) {
            (Maker::Shape(owner, case), ..) => {
                self.shape_from(node, owner, case.as_deref(), &names, takes)?
            }
            (_, [name], [ty]) => {
                let (own, other) = (Box::new(ty.clone()), Box::new(self.types.open()));
                let (word, ty) = match maker {
                    Maker::Some => ("some", Type::Option(own)),
                    Maker::Good => ("Lang.Result.ok", Type::Result(own, other)),
                    _ => ("Lang.Result.error", Type::Result(other, own)),
                };
                Value {
                    text: format!("({word} {name})"),
                    ty,
                }
            }
            _ => return Err(self.unknown(node)),
        };
        self.same(node, &made.ty, gives)?;
        Ok(Closure {
            text: format!("(fun {} => {})", heads.join(" "), made.text),
            stops: false,
            ends: false,
        })
    }

    fn shape_from(
        &mut self,
        node: Node<'t>,
        owner: &str,
        case: Option<&str>,
        names: &[String],
        takes: &[Type],
    ) -> Outcome<Value> {
        let ty = self.known(node, owner)?;
        let Type::Shape(shape) = self.types.head(&ty) else {
            return Err(self.unknown(node));
        };
        let fields = match case {
            Some(case) => shape.variant(case).map(|held| held.fields.as_slice()),
            None => shape.record.then(|| shape.fields()),
        };
        let fields = fields.filter(|fields| fields.len() == takes.len());
        let fields = fields.ok_or_else(|| self.unknown(node))?;
        if let Some(hidden) = shape.hidden.first() {
            let why = format!("formal cannot model the field `{hidden}`");
            return Err(refusal(node, &why));
        }
        for ((_, field), ty) in fields.iter().zip(takes) {
            self.same(node, ty, field)?;
        }
        let text = self.assembled(&ty, case, names.to_vec());
        Ok(Value { text, ty })
    }
}
