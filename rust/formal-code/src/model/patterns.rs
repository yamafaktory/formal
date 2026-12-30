//! How formal translates a pattern, and each statement that chooses a branch with one.

use tree_sitter::Node;

use super::{
    places::Step as Inner,
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Outcome,
        Translator,
        Value,
        never,
        refusal,
    },
    types::{
        Type,
        projection,
    },
};

pub(super) type Found<'t> = Vec<(&'t str, Value)>;

pub(super) enum Step<'t> {
    Match(Node<'t>, Value),
    Let(Node<'t>, Node<'t>),
    Test(Node<'t>),
}

impl<'t> Translator<'_, 't> {
    pub(super) fn steps(&mut self, condition: Node<'t>) -> Outcome<Vec<Step<'t>>> {
        let plain = self.syntax.plain(condition);
        let items: Vec<Node<'t>> = match self.syntax.form(plain) {
            Some(form) if form.kind == "chain" => form.all("item").collect(),
            _ => vec![plain],
        };
        let mut steps = Vec::new();
        for item in items {
            steps.push(match self.syntax.form(item) {
                Some(form) if form.kind == "test" => {
                    let (Some(pattern), Some(value)) = (form.part("pattern"), form.part("value"))
                    else {
                        return Err(self.unknown(item));
                    };
                    if steps.is_empty() {
                        let value = self.split_value(value)?;
                        Step::Match(pattern, self.held(value))
                    } else {
                        Step::Let(pattern, value)
                    }
                }
                _ => Step::Test(item),
            });
        }
        Ok(steps)
    }

    /// The test of all the steps. A step that takes a value apart keeps that value, because the
    /// code computes it once and `after` reads it again.
    pub(super) fn test(&mut self, steps: &mut [Step<'t>]) -> Outcome<Option<String>> {
        let Some((step, rest)) = steps.split_first_mut() else {
            return Ok(None);
        };
        if let Step::Let(pattern, value) = step {
            let value = self.split_value(*value)?;
            *step = Step::Match(*pattern, self.held(value));
        }
        let mut found = Vec::new();
        let own = self.step(step, &mut found)?;
        if rest.is_empty() {
            return Ok(own);
        }
        let later: Vec<bool> = rest
            .iter()
            .map(|step| matches!(step, Step::Let(..)))
            .collect();
        let name = self.fresh();
        let own = own.unwrap_or_else(|| "true".to_string());
        self.line(format!("let {name} ← if {own} then"));
        self.frame.depth += 1;
        let kept = self.frame.scope.len();
        for (name, value) in &found {
            self.introduce(name, value);
        }
        let others = self.test(rest)?.unwrap_or_else(|| "true".to_string());
        let mut parts = vec![others];
        let mut values = Vec::new();
        for (step, _) in rest.iter_mut().zip(later).filter(|(_, later)| *later) {
            if let Step::Match(pattern, value) = step {
                if self.reference_of(&value.text).is_some() {
                    return Err(self.unknown(*pattern));
                }
                parts.push(value.text.clone());
                values.push(value);
            }
        }
        let count = parts.len();
        for (at, value) in values.into_iter().enumerate() {
            value.text = projection(&name, at + 1, count);
        }
        let whole = |parts: &[String]| match parts {
            [only] => only.clone(),
            _ => format!("({})", parts.join(", ")),
        };
        self.line(format!("pure {}", whole(&parts)));
        self.frame.scope.truncate(kept);
        self.frame.depth -= 1;
        self.line("else".to_string());
        parts.fill("default".to_string());
        parts[0] = "false".to_string();
        self.frame
            .lines
            .push((self.frame.depth + 1, format!("pure {}", whole(&parts))));
        Ok(Some(projection(&name, 0, count)))
    }

    fn step(&mut self, step: &Step<'t>, found: &mut Found<'t>) -> Outcome<Option<String>> {
        match step {
            Step::Match(pattern, value) => self.pattern(*pattern, value, found),
            Step::Let(pattern, _) => Err(self.unknown(*pattern)),
            Step::Test(node) => {
                let value = self.value(*node)?;
                self.same(*node, &value.ty, &Type::Bool)?;
                Ok(Some(value.text))
            }
        }
    }

    pub(super) fn after(
        &mut self,
        steps: &[Step<'t>],
        then: Option<Node<'t>>,
        wanted: bool,
    ) -> Outcome<Option<Value>> {
        let kept = self.frame.scope.len();
        for step in steps {
            if matches!(step, Step::Test(_)) {
                continue;
            }
            let mut found = Vec::new();
            self.step(step, &mut found)?;
            for (name, value) in &found {
                if self.hoists() && self.find(name).is_some() {
                    return Err(refusal(
                        then.unwrap_or(self.syntax.root),
                        &format!("a pattern gives `{name}` another value"),
                    ));
                }
                self.introduce(name, value);
            }
        }
        let value = match then {
            Some(then) => self.inside(then, wanted)?,
            None => None,
        };
        self.frame.scope.truncate(kept);
        Ok(value)
    }

    pub(super) fn matched(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        wanted: bool,
    ) -> Outcome<Option<Value>> {
        let kept = self.frame.scope.len();
        if let Some(first) = form.part("first") {
            self.last(first, false)?;
        }
        let subject = match form.part("value") {
            Some(value) => {
                let value = self.split_value(value)?;
                Some(self.held(value))
            }
            None => None,
        };
        let (last, arms): (Vec<Node<'t>>, Vec<Node<'t>>) = form.all("arm").partition(|arm| {
            self.syntax
                .form(*arm)
                .is_some_and(|form| form.setting("is") == Some("otherwise"))
        });
        let ends = self.language.setting("break") == Some("match");
        let before = self.frame.switched;
        self.frame.switched |= ends;
        let mut ways = Vec::new();
        for arm in arms {
            let pattern = self.syntax.form(arm).and_then(|form| form.part("pattern"));
            let either = pattern.and_then(|node| self.syntax.form(self.syntax.plain(node)));
            match either.filter(|form| form.kind == "either") {
                Some(form) if form.all("item").any(|item| self.binds(item)) => {
                    let mut items: Vec<Node<'t>> = form.all("item").collect();
                    while let Some(at) = items.iter().position(|item| self.is_either(*item)) {
                        let inner = self.syntax.form(self.syntax.plain(items[at]));
                        let inner = inner.into_iter().flat_map(|form| form.all("item"));
                        let inner: Vec<Node<'t>> = inner.collect();
                        items.splice(at..=at, inner);
                    }
                    ways.extend(items.into_iter().map(|item| (arm, Some(item))));
                }
                _ => ways.push((arm, pattern)),
            }
        }
        let value = self.arms(node, subject.as_ref(), &ways, last.first().copied(), wanted)?;
        self.frame.switched = before;
        self.frame.scope.truncate(kept);
        Ok(value)
    }

    fn is_either(&self, node: Node<'t>) -> bool {
        let form = self.syntax.form(self.syntax.plain(node));
        form.is_some_and(|form| form.kind == "either")
    }

    fn binds(&self, node: Node<'t>) -> bool {
        let own = match self.syntax.form(node) {
            Some(form) if form.kind == "name" => {
                let name = self.syntax.text(node);
                !name.starts_with(char::is_uppercase) && !self.defines(name)
            }
            Some(form) => {
                matches!(form.kind, "bind" | "as")
                    || (form.kind == "entry" && form.part("value").is_none())
            }
            None => false,
        };
        own || Syntax::children(node)
            .into_iter()
            .any(|child| self.binds(child))
    }

    fn arms(
        &mut self,
        node: Node<'t>,
        subject: Option<&Value>,
        arms: &[(Node<'t>, Option<Node<'t>>)],
        last: Option<Node<'t>>,
        wanted: bool,
    ) -> Outcome<Option<Value>> {
        let Some(((arm, pattern), rest)) = arms.split_first() else {
            let then = last
                .and_then(|last| self.syntax.form(last))
                .and_then(|form| form.part("then"));
            return self.after(&[], then, wanted);
        };
        let form = self.syntax.form(*arm).ok_or_else(|| self.unknown(*arm))?;
        let mut steps = Vec::new();
        let test = match (pattern, subject) {
            (Some(pattern), Some(subject)) => {
                if form.part("guard").is_some() && self.chooses(*pattern) {
                    return Err(self.unknown(*pattern));
                }
                steps.push(Step::Match(*pattern, subject.clone()));
                steps.extend(form.part("guard").map(Step::Test));
                self.test(&mut steps)?
            }
            (None, subject) => Some(self.cases(*arm, form, subject)?),
            _ => return Err(self.unknown(*arm)),
        };
        let covered = self.language.setting("match") == Some("covered")
            && rest.is_empty()
            && last.is_none()
            && steps.len() == 1;
        let then = form.part("then");
        let Some(test) = test.filter(|_| !covered) else {
            return self.after(&steps, then, wanted);
        };
        let mut first = |own: &mut Self| own.after(&steps, then, wanted);
        if rest.is_empty() && last.is_none() {
            return self.fork(node, &test, &mut first, None, wanted);
        }
        let mut second = |own: &mut Self| own.arms(node, subject, rest, last, wanted);
        self.fork(node, &test, &mut first, Some(&mut second), wanted)
    }

    fn cases(
        &mut self,
        arm: Node<'t>,
        form: &Form<'t>,
        subject: Option<&Value>,
    ) -> Outcome<String> {
        let nodes: Vec<Node<'t>> = form.all("value").collect();
        let mut texts = Vec::new();
        for node in nodes {
            let at = self.frame.lines.len();
            let value = self.value(node)?;
            if !texts.is_empty() && self.frame.lines.len() > at {
                return Err(refusal(node, "formal needs a plain value in this list"));
            }
            texts.push(if let Some(subject) = subject {
                self.operate(node, "equal", "none", subject, &value)?.text
            } else {
                self.same(node, &value.ty, &Type::Bool)?;
                value.text
            });
        }
        match texts.as_slice() {
            [] => Err(self.unknown(arm)),
            [text] => Ok(text.clone()),
            _ => Ok(format!("({})", texts.join(" || "))),
        }
    }

    pub(super) fn unpack(
        &mut self,
        node: Node<'t>,
        pattern: Node<'t>,
        value: Value,
        other: Option<Node<'t>>,
    ) -> Outcome<()> {
        let value = self.held(value);
        let mut found = Vec::new();
        match (self.pattern(pattern, &value, &mut found)?, other) {
            (None, _) => {}
            (Some(test), Some(other)) => {
                let mut first = |own: &mut Self| match own.after(&[], Some(other), false)? {
                    Some(value) if value.ty == Type::Never => Ok(Some(never())),
                    _ => Err(own.unknown(other)),
                };
                self.fork(node, &format!("(!{test})"), &mut first, None, false)?;
            }
            (Some(_), None) if self.reach.open && self.checked() => {}
            (Some(_), None) => return Err(self.unknown(node)),
        }
        for (name, value) in &found {
            if self.hoists() && self.find(name).is_some() {
                return Err(refusal(
                    node,
                    &format!("a pattern gives `{name}` another value"),
                ));
            }
            self.introduce(name, value);
        }
        Ok(())
    }

    /// Whether no later line can give this text another value: a number, a name that formal made,
    /// or a variable that the code never changes.
    pub(super) fn is_steady(&self, text: &str) -> bool {
        let plain = |letter: char| letter.is_alphanumeric() || matches!(letter, '_' | '\'');
        let mut scope = self.frame.scope.iter();
        text.chars().all(plain)
            && !scope.any(|held| held.text == text && self.frame.changed.contains(&held.name))
    }

    pub(super) fn held(&mut self, value: Value) -> Value {
        if self.is_steady(&value.text) {
            value
        } else {
            self.fixed(&value)
        }
    }

    pub(super) fn fixed(&mut self, value: &Value) -> Value {
        let ty = self.lean_type(&value.ty);
        let text = self.fresh();
        self.line(format!("let {text} : {ty} := {}", value.text));
        Value {
            text,
            ty: value.ty.clone(),
        }
    }

    pub(super) fn pattern(
        &mut self,
        node: Node<'t>,
        subject: &Value,
        found: &mut Found<'t>,
    ) -> Outcome<Option<String>> {
        if self.reach.open
            && let Some(test) = self.outside_pattern(self.syntax.plain(node), subject, found)?
        {
            return Ok(Some(test));
        }
        let node = self.syntax.plain(node);
        let form = self.syntax.form(node).ok_or_else(|| self.unknown(node))?;
        let whole = &subject.text;
        match form.kind {
            "any" => Ok(None),
            "skip" if self.syntax.text(node) == "()" => {
                self.same(node, &subject.ty, &Type::Unit)?;
                Ok(None)
            }
            "bind" => {
                let name = form.part("name").ok_or_else(|| self.unknown(node))?;
                self.found(node, self.syntax.text(name), subject, found)?;
                Ok(None)
            }
            "name" => {
                let name = self.syntax.text(node);
                if self.lone_case(node, name)?.is_some() {
                    return self.shaped(node, form, subject, found);
                }
                let constant = self.language.setting("pattern") == Some("constant")
                    && (name.starts_with(char::is_uppercase) || self.defines(name));
                if constant {
                    return self.equals(node, subject).map(Some);
                }
                self.found(node, name, subject, found)?;
                Ok(None)
            }
            "as" => {
                let (Some(name), Some(inner)) = (form.part("name"), form.part("value")) else {
                    return Err(self.unknown(node));
                };
                self.found(node, self.syntax.text(name), subject, found)?;
                self.pattern(inner, subject, found)
            }
            "some" | "good" | "bad" => self.side(node, form, subject, found),
            "none" if self.hidden(node, form)?.is_none() => {
                let item = self.types.open();
                self.same(node, &subject.ty, &Type::Option(Box::new(item)))?;
                Ok(Some(format!("(Option.isNone {whole})")))
            }
            "case" if self.is_constant_of_type(node, form) => self.equals(node, subject).map(Some),
            "shape" | "case" | "none" => self.shaped(node, form, subject, found),
            "tuple" => self.tupled(node, form, subject, found),
            "either" => self.chosen_from(node, form, subject, found),
            "parts" => self.listed(node, form, subject, found),
            "between" => {
                let end = if form.setting("end") == Some("open") {
                    "less"
                } else {
                    "atMost"
                };
                let mut tests = Vec::new();
                for (part, operator) in [("from", "atLeast"), ("to", end)] {
                    if let Some(bound) = form.part(part) {
                        let bound = self.value(bound)?;
                        tests.push(self.operate(node, operator, "none", subject, &bound)?.text);
                    }
                }
                Ok(Some(format!("({})", tests.join(" && "))))
            }
            "number" | "negate" | "text" | "character" | "true" | "false" | "bound" => {
                self.equals(node, subject).map(Some)
            }
            _ => Err(self.unknown(node)),
        }
    }

    /// A choice between patterns. Each name takes its value from the first one that matches.
    fn chosen_from(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        subject: &Value,
        found: &mut Found<'t>,
    ) -> Outcome<Option<String>> {
        let mut tests = Vec::new();
        let mut always = false;
        let mut ways: Vec<Found<'t>> = Vec::new();
        for item in form.all("item") {
            let mut inner = Vec::new();
            let test = self.pattern(item, subject, &mut inner)?;
            if inner
                .iter()
                .any(|(_, value)| self.reference_of(&value.text).is_some())
            {
                return Err(self.unknown(node));
            }
            ways.push(inner);
            always = test.is_none();
            tests.extend(test);
            if always {
                break;
            }
        }
        let Some((last, before)) = ways.split_last() else {
            return Err(self.unknown(node));
        };
        for (name, value) in last {
            let mut text = value.text.clone();
            for (way, test) in before.iter().zip(&tests).rev() {
                let own = way.iter().find(|(held, _)| held == name);
                let (_, own) = own.ok_or_else(|| self.unknown(node))?;
                self.same(node, &own.ty, &value.ty)?;
                if own.text != text {
                    text = format!("(if {test} then {} else {text})", own.text);
                }
            }
            let ty = value.ty.clone();
            self.found(node, name, &Value { text, ty }, found)?;
        }
        Ok((!always).then(|| format!("({})", tests.join(" || "))))
    }

    /// Whether a choice inside the pattern `node` gives a name its value.
    fn chooses(&self, node: Node<'t>) -> bool {
        self.is_either(node) && self.binds(node)
            || Syntax::children(self.syntax.plain(node))
                .into_iter()
                .any(|child| self.chooses(child))
    }

    fn tupled(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        subject: &Value,
        found: &mut Found<'t>,
    ) -> Outcome<Option<String>> {
        let whole = &subject.text;
        let items: Vec<Node<'t>> = form.all("item").collect();
        let types: Vec<Type> = items.iter().map(|_| self.types.open()).collect();
        self.same(node, &subject.ty, &Type::Tuple(types.clone()))?;
        let mut tests = Vec::new();
        let opened = self.split_open(subject);
        let whole = opened.as_ref().map_or(whole, |opened| &opened.text);
        let count = items.len();
        for (at, (item, ty)) in items.iter().zip(types).enumerate() {
            let value = Value {
                text: projection(whole, at, count),
                ty,
            };
            if let Some(opened) = &opened {
                self.split_part(opened, Inner::Part { at, count }, &value);
            }
            tests.extend(self.pattern(*item, &value, found)?);
        }
        Ok((!tests.is_empty()).then(|| format!("({})", tests.join(" && "))))
    }

    fn listed(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
        subject: &Value,
        found: &mut Found<'t>,
    ) -> Outcome<Option<String>> {
        let items: Vec<Node<'t>> = form.all("item").collect();
        let item = self.types.open();
        self.same(node, &subject.ty, &Type::List(Box::new(item.clone())))?;
        let rest = |node: &Node<'t>| -> Option<Option<Node<'t>>> {
            let form = self.syntax.form(*node)?;
            match form.kind {
                "rest" => Some(None),
                "as" => {
                    let inner = self.syntax.form(form.part("value")?)?;
                    (inner.kind == "rest").then(|| form.part("name"))
                }
                _ => None,
            }
        };
        let open: Vec<(usize, Option<Node<'t>>)> = items
            .iter()
            .enumerate()
            .filter_map(|(at, item)| Some((at, rest(item)?)))
            .collect();
        let whole = &subject.text;
        let count = items.len();
        let (least, sign) = match open.as_slice() {
            [] => (count, "=="),
            [_] => (count - 1, "≥"),
            _ => return Err(self.unknown(node)),
        };
        let mut tests = Vec::new();
        let size = self.types.size(&subject.ty);
        if !size.is_some_and(|size| size == least || (size > least && sign != "==")) {
            tests.push(match sign {
                "==" => format!("({whole}.length == {least})"),
                _ => format!("(decide ({whole}.length ≥ {least}))"),
            });
        }
        let gap = open.first().map(|(at, _)| *at);
        for (at, held) in items.iter().enumerate() {
            if gap == Some(at) {
                continue;
            }
            let place = if gap.is_some_and(|gap| at > gap) {
                format!("{whole}.length - {}", count - at)
            } else {
                at.to_string()
            };
            let value = Value {
                text: format!("({whole}[{place}]!)"),
                ty: item.clone(),
            };
            tests.extend(self.pattern(*held, &value, found)?);
        }
        if let Some((at, Some(name))) = open.first() {
            let value = Value {
                text: format!("(({whole}.drop {at}).take ({whole}.length - {least}))"),
                ty: Type::List(Box::new(item)),
            };
            self.found(node, self.syntax.text(*name), &value, found)?;
        }
        Ok((!tests.is_empty()).then(|| format!("({})", tests.join(" && "))))
    }

    /// Whether the path `node` names a constant that an `impl` gives a type. A struct has no
    /// variants, and a variant hides a constant with its name.
    fn is_constant_of_type(&mut self, node: Node<'t>, form: &Form<'t>) -> bool {
        let (Some(owner), Some(name)) = (form.part("type"), form.part("name")) else {
            return false;
        };
        let owner = self.known(node, self.syntax.text(owner));
        let Ok(Type::Shape(shape)) = owner.map(|owner| self.types.head(&owner)) else {
            return false;
        };
        shape.record || shape.variant(self.syntax.text(name)).is_none()
    }

    fn equals(&mut self, node: Node<'t>, subject: &Value) -> Outcome<String> {
        let value = self.value(node)?;
        Ok(self.operate(node, "equal", "none", subject, &value)?.text)
    }

    pub(super) fn found(
        &self,
        node: Node<'t>,
        name: &'t str,
        value: &Value,
        found: &mut Found<'t>,
    ) -> Outcome<()> {
        if name == "_" && !self.hoists() {
            return Ok(());
        }
        if found.iter().any(|(held, _)| *held == name) {
            return Err(self.unknown(node));
        }
        found.push((name, value.clone()));
        Ok(())
    }
}
