//! A place that a function of the code gives, such as `self.at(2)`. The function beside it puts a
//! new value there (`putting.rs`), so each change goes back to the value that holds the place.

use std::rc::Rc;

use tree_sitter::Node;

use super::{
    generic::Instance,
    lean::defined,
    lent::Done,
    places::{
        Place,
        Step,
    },
    putting::{
        PUTS,
        held_at,
    },
    syntax::Syntax,
    translate::{
        Outcome,
        Translator,
        Value,
        refusal,
    },
    types::{
        Type,
        projection,
    },
};

const HERE: &str = "⁂";

/// The place that the last call gave.
#[derive(Clone)]
pub(super) struct Given<'t> {
    node: usize,
    /// Which of the lent parameters holds the place.
    order: usize,
    puts: String,
    after: String,
    place: Option<Place<'t>>,
}

impl<'t> Translator<'_, 't> {
    /// Whether `node` calls a function that gives a place, for all that its name tells.
    pub(super) fn is_given_place(&self, node: Node<'t>) -> bool {
        let node = self.syntax.plain(node);
        let form = self.syntax.form(node).filter(|form| form.kind == "call");
        let name = form.and_then(|form| form.part("name"));
        let known = name.is_some_and(|name| {
            let puts = format!("{}{PUTS}", self.syntax.text(name));
            !self.syntax.named("function", &puts).is_empty()
        });
        known && !self.reach.unlent.borrow().contains(&node.id()) && !self.is_placed(node)
    }

    /// The answer of the call `node`, and the place that it refers to.
    pub(super) fn given_place(&mut self, node: Node<'t>) -> Outcome<Option<(Value, Place<'t>)>> {
        if !self.checked() || !self.is_given_place(node) {
            return Ok(None);
        }
        let node = self.syntax.plain(node);
        let (saved, known) = (self.clone(), self.reach.size());
        let outer = self.giving.replace(node.id());
        let before = self.given_now.take();
        let value = self.value(node);
        self.giving = outer;
        let given = std::mem::replace(&mut self.given_now, before);
        if let (Ok(value), Some(given)) = (&value, given)
            && given.node == node.id()
            && let Some(mut place) = given.place
        {
            let value = self.named(value);
            let (held, ty) = match self.types.head(&value.ty) {
                Type::Option(item) => (format!("(Option.getD {} default)", value.text), *item),
                Type::Result(good, _) => {
                    let good_text = format!("(Option.getD (Lang.good {}) default)", value.text);
                    (good_text, *good)
                }
                ty => (value.text.clone(), ty),
            };
            place.path.push(Step::Given {
                puts: given.puts,
                after: given.after,
                held: held.clone(),
            });
            place.value = Value { text: held, ty };
            return Ok(Some((value, place)));
        }
        if self.reach.size() == known {
            self.back_to(saved);
            self.reach.unlent.borrow_mut().insert(node.id());
        }
        value?;
        Err(refusal(
            node,
            "formal cannot follow the place that this call gives",
        ))
    }

    /// The place that the `index_mut` or the `deref_mut` of the code gives inside `place`.
    pub(super) fn through_own(
        &mut self,
        node: Node<'t>,
        mut place: Place<'t>,
        function: [&'static str; 2],
        at: Option<Value>,
    ) -> Outcome<Option<Place<'t>>> {
        let shape = matches!(self.types.head(&place.value.ty), Type::Shape(_));
        if !shape || !self.checked() || !self.redefines(function[0], function[1]) {
            return Ok(None);
        }
        let mut values = vec![place.value.clone()];
        values.extend(at);
        let Some(own) = self.of_library_trait(node, function, &values)? else {
            return Ok(None);
        };
        self.changeable(node, place.name)?;
        self.declared_mutable(std::iter::once(place.name), &self.unknown(node))?;
        let outer = self.giving.replace(node.id());
        let done = self.copied_for(node, function[1], own, &values, Vec::new());
        self.giving = outer;
        let done = done?;
        if done.counts || done.parameters.len() != values.len() {
            return Err(self.unknown(node));
        }
        let mut texts = Vec::new();
        for (value, ty) in values.into_iter().zip(&done.parameters) {
            self.same(node, &value.ty, ty)?;
            texts.push(value.text);
        }
        let given = self.puts_with(node, &done, &mut texts)?;
        let given = given.ok_or_else(|| self.unknown(node))?;
        let action = format!("{} ({})", defined(&done.name), texts.join(", "));
        let answer = self.bind(&action, done.gives());
        let count = done.lent.len() + 1;
        let root = self.variable(node, place.name)?.text;
        let changed = projection(&answer.text, given.order + 1, count);
        self.store_in(&place, &root, &changed);
        let held = self.named(&Value {
            text: projection(&answer.text, 0, count),
            ty: done.result.clone(),
        });
        place.path.push(Step::Given {
            puts: given.puts,
            after: given.after,
            held: held.text.clone(),
        });
        place.value = held;
        Ok(Some(place))
    }

    /// Translates the function that puts a value where the answer of `function` refers to.
    pub(super) fn putting(
        &mut self,
        node: Node<'t>,
        function: Node<'t>,
        instance: Option<&Instance<'t>>,
    ) -> Outcome<()> {
        let again = self.calling.contains(&function.id());
        if self.giving.take() != Some(node.id()) || again {
            return Err(self.unknown(node));
        }
        let name = function.child_by_field_name("name");
        let name = name.map_or("", |name| self.syntax.text(name));
        let found = self.syntax.named("function", &format!("{name}{PUTS}"));
        let mut found = found.into_iter().filter(|held| {
            held.start_byte() > function.start_byte() && held.parent() == function.parent()
        });
        let puts = found.next().ok_or_else(|| self.unknown(node))?;
        let order = self
            .holder(function, puts)
            .ok_or_else(|| self.unknown(node))?;
        let own = puts.child_by_field_name("name");
        let own = own.map_or("", |own| self.syntax.text(own));
        let instance = instance.map(|instance| self.numbered(puts, instance.generics.clone()));
        let done = self.translated(node, own, puts, instance)?;
        if done.counts {
            return Err(self.unknown(node));
        }
        self.puts.insert(node.id(), (done, order));
        Ok(())
    }

    /// Which of the lent parameters holds the place that `function` gives, as `puts` tells it.
    fn holder(&self, function: Node<'t>, puts: Node<'t>) -> Option<usize> {
        let parameters = |node: Node<'t>| {
            let held = node.child_by_field_name("parameters");
            held.map_or_else(Vec::new, Syntax::children)
        };
        let name = |parameter: Node<'t>| {
            let pattern = parameter.child_by_field_name("pattern");
            pattern.map_or("self", |pattern| self.syntax.text(pattern))
        };
        let at = held_at(name(*parameters(puts).last()?))?;
        let holds = name(*parameters(function).get(at)?);
        let holds = holds.trim_start_matches("mut ").trim();
        let lent = self.lent_names(function);
        lent.iter().position(|held| *held == holds)
    }

    /// Fixes what the call `node` receives, so that a later change can run the same code again.
    pub(super) fn puts_with(
        &mut self,
        node: Node<'t>,
        done: &Done,
        texts: &mut [String],
    ) -> Outcome<Option<Given<'t>>> {
        let Some((puts, order)) = self.puts.remove(&node.id()) else {
            return Ok(None);
        };
        for (text, ty) in texts.iter_mut().zip(&done.parameters) {
            let value = Value {
                text: text.clone(),
                ty: ty.clone(),
            };
            *text = self.named(&value).text;
        }
        let own = texts.len() - usize::from(done.counts);
        let first = usize::from(puts.result != Type::Unit);
        let changed = puts.lent.len() + first;
        let name = defined(&puts.name);
        let call = format!(
            "(Option.getD ({name} ({}, {HERE})) default)",
            texts[..own].join(", ")
        );
        let whole = projection(&call, first + order, changed);
        let (before, after) = whole.split_once(HERE).ok_or_else(|| self.unknown(node))?;
        Ok(Some(Given {
            node: node.id(),
            order,
            puts: before.to_string(),
            after: after.to_string(),
            place: None,
        }))
    }

    pub(super) fn holds_given(&mut self, node: Node<'t>, order: usize, place: &Place<'t>) {
        if let Some(given) = &mut self.given_now
            && given.node == node.id()
            && given.order == order
        {
            given.place = Some(place.clone());
        }
    }
}

pub(super) type Puts = (Rc<Done>, usize);
