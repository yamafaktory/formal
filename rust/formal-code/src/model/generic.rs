//! What a name stands for in a generic function or a generic alias.

use tree_sitter::Node;

use super::{
    syntax::{
        Form,
        Syntax,
    },
    translate::{
        Outcome,
        Translator,
        refusal,
    },
    types::Type,
};

fn split(text: &str, mark: char) -> Vec<&str> {
    let mut parts = Vec::new();
    let (mut depth, mut start) = (0, 0);
    for (at, letter) in text.char_indices() {
        match letter {
            '<' | '(' | '[' => depth += 1,
            '>' | ')' | ']' => depth -= 1,
            letter if letter == mark && depth == 0 => {
                parts.push(text[start..at].trim());
                start = at + mark.len_utf8();
            }
            _ => {}
        }
    }
    parts.push(text[start..].trim());
    parts.retain(|part| !part.is_empty());
    parts
}

impl<'t> Translator<'_, 't> {
    fn bounds(&self, text: &str) -> Vec<String> {
        let plain = &self.syntax.language.plain_bounds;
        split(text, '+')
            .into_iter()
            .map(|bound| bound.split_whitespace().collect::<String>())
            .filter(|bound| !plain.contains(bound))
            .collect()
    }

    pub(super) fn stand_in(&mut self, node: Node<'t>, bounds: &str) -> Outcome<Type> {
        let own = |name: &str| {
            !self.look(&["unlike"], name).is_empty() || self.syntax.foreign(&self.from, name)
        };
        if let Some(name) = bounds
            .split(|letter: char| !(letter.is_alphanumeric() || letter == '_'))
            .find(|name| !name.is_empty() && own(name))
        {
            return Err(refusal(
                node,
                &format!("the file gives `{name}` a meaning of its own"),
            ));
        }
        let known = match self.bounds(bounds).as_slice() {
            [only] => self.syntax.language.stands.get(only),
            _ => None,
        };
        match known.map(String::as_str) {
            Some("text") => Ok(Type::Text(self.units())),
            Some("bytes") => Ok(Type::List(Box::new(Type::Int("u8")))),
            _ => Err(refusal(
                node,
                "formal models a generic type only when its bound allows one use, such as `AsRef<str>`",
            )),
        }
    }

    pub(super) fn generics(
        &mut self,
        node: Node<'t>,
        form: &Form<'t>,
    ) -> Outcome<Vec<(&'t str, Type)>> {
        let mut found: Vec<(&'t str, String)> = Vec::new();
        for part in form.all("generic") {
            let text = self.syntax.text(part).trim();
            let text = text.strip_prefix("where").unwrap_or(text).trim();
            let inner = text
                .strip_prefix('<')
                .and_then(|text| text.strip_suffix('>'));
            for held in split(inner.unwrap_or(text), ',') {
                let (name, bounds) = held.split_once(':').unwrap_or((held, ""));
                let name = name.trim();
                if !name
                    .chars()
                    .all(|letter| letter.is_alphanumeric() || letter == '_')
                {
                    return Err(self.unknown(part));
                }
                match found.iter_mut().find(|(held, _)| *held == name) {
                    Some((_, held)) => {
                        *held += "+";
                        *held += bounds;
                    }
                    None => found.push((name, bounds.to_string())),
                }
            }
        }
        found
            .into_iter()
            .map(|(name, bounds)| Ok((name, self.stand_in(node, &bounds)?)))
            .collect()
    }

    pub(super) fn applied_type(&mut self, node: Node<'t>, form: &Form<'t>) -> Outcome<Type> {
        let (Some(name), Some(arguments)) = (form.part("name"), form.part("arguments")) else {
            return Err(self.unknown(node));
        };
        let found = self.look(&["shortened"], self.syntax.text(name));
        let [own] = found.as_slice() else {
            return Err(self.unknown(node));
        };
        let alias = self.syntax.form(*own).ok_or_else(|| self.unknown(node))?;
        let (Some(ty), Some(names)) = (alias.part("type"), alias.part("generic")) else {
            return Err(self.unknown(node));
        };
        if let Some(why) = self.syntax.altered(self.syntax.text(name), *own) {
            return Err(refusal(node, &why));
        }
        let names: Vec<&'t str> = Syntax::children(names)
            .into_iter()
            .map(|name| self.syntax.text(name))
            .collect();
        let mut held = Vec::new();
        for argument in Syntax::children(arguments) {
            held.push(self.ty(argument)?);
        }
        let depth = self.open.len();
        if names.len() != held.len() || self.open.iter().any(|open| open == "shortened") {
            return Err(self.unknown(node));
        }
        self.open.push("shortened".to_string());
        let generics = std::mem::replace(&mut self.generics, names.into_iter().zip(held).collect());
        let from = std::mem::replace(&mut self.from, self.syntax.module_of(*own));
        let ty = self.ty(ty);
        self.from = from;
        self.generics = generics;
        self.open.truncate(depth);
        ty
    }

    pub(super) fn linked(&mut self, node: Node<'t>, name: &str) -> Outcome<Type> {
        let mut above = node.parent();
        while let Some(held) = above {
            for child in Syntax::children(held) {
                if let Some(form) = self.syntax.form(child)
                    && form.kind == "linked"
                    && form
                        .part("name")
                        .is_some_and(|own| self.syntax.text(own) == name)
                {
                    let ty = form.part("type").ok_or_else(|| self.unknown(node))?;
                    if ty.start_byte() <= node.start_byte() && node.end_byte() <= ty.end_byte() {
                        return Err(self.unknown(node));
                    }
                    return self.ty(ty);
                }
            }
            above = held.parent();
        }
        Err(self.unknown(node))
    }

    pub(super) fn array(&mut self, node: Node<'t>, item: Type, length: Node<'t>) -> Outcome<Type> {
        let at = self.frame.lines.len();
        let value = self.value(length)?;
        let size = value.text.parse::<usize>().ok();
        match size.filter(|_| self.frame.lines.len() == at) {
            Some(size) => Ok(Type::Array(Box::new(item), size)),
            None => Err(self.unknown(node)),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::split;

    #[test]
    fn a_list_of_bounds_is_split_only_at_its_own_commas() {
        assert_eq!(
            split("T: Fn(u8, u8), U: AsRef<[(u8, u8)]>,", ','),
            ["T: Fn(u8, u8)", "U: AsRef<[(u8, u8)]>"]
        );
    }
}
