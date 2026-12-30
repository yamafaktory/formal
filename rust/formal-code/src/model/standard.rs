//! What the input and output methods of the standard library answer.

use tree_sitter::Node;

use super::{
    syntax::Syntax,
    translate::{
        Outcome,
        Translator,
        Value,
    },
    types::Type,
};

/// The methods of `Read`, `Write`, `BufRead`, `Seek` and `File`, with the good answer of each one.
/// The signature of each one lets it keep no reference to what it gets.
const ANSWERS: [(&str, &str); 17] = [
    ("flush", "()"),
    ("read", "usize"),
    ("read_exact", "()"),
    ("read_line", "usize"),
    ("read_to_end", "usize"),
    ("read_to_string", "usize"),
    ("read_until", "usize"),
    ("rewind", "()"),
    ("seek", "u64"),
    ("set_len", "()"),
    ("stream_position", "u64"),
    ("sync_all", "()"),
    ("sync_data", "()"),
    ("write", "usize"),
    ("write_all", "()"),
    ("write_fmt", "()"),
    ("write_vectored", "usize"),
];

/// The functions of the library that answer with a value or an error of `std::io`.
const FUNCTIONS: [(&str, &str); 18] = [
    ("std::fs::File::create", "std::fs::File"),
    ("std::fs::File::open", "std::fs::File"),
    ("std::fs::canonicalize", "std::path::PathBuf"),
    ("std::fs::copy", "u64"),
    ("std::fs::create_dir", "()"),
    ("std::fs::create_dir_all", "()"),
    ("std::fs::metadata", "std::fs::Metadata"),
    ("std::fs::read_dir", "std::fs::ReadDir"),
    ("std::fs::read_to_string", "String"),
    ("std::fs::remove_dir", "()"),
    ("std::fs::remove_dir_all", "()"),
    ("std::fs::remove_file", "()"),
    ("std::fs::rename", "()"),
    ("std::fs::write", "()"),
    ("std::env::current_dir", "std::path::PathBuf"),
    ("std::env::current_exe", "std::path::PathBuf"),
    ("std::net::TcpListener::bind", "std::net::TcpListener"),
    ("std::net::TcpStream::connect", "std::net::TcpStream"),
];

/// What a formatter tells about the way to write a value. It may hold no number.
const FLAGS: [(&str, &str); 7] = [
    ("alternate", "bool"),
    ("fill", "char"),
    ("precision", "usize"),
    ("sign_aware_zero_pad", "bool"),
    ("sign_minus", "bool"),
    ("sign_plus", "bool"),
    ("width", "usize"),
];

const OWNERS: [&str; 20] = [
    "std::fs::File",
    "std::io::BufRead",
    "std::io::BufReader",
    "std::io::BufWriter",
    "std::io::Read",
    "std::io::Seek",
    "std::io::Stderr",
    "std::io::Stdin",
    "std::io::StdinLock",
    "std::io::Stdout",
    "std::io::StdoutLock",
    "std::io::Write",
    "std::io::stderr()",
    "std::io::stdin()",
    "std::io::stdout()",
    "std::net::TcpStream",
    "std::os::unix::net::UnixStream",
    "std::process::ChildStderr",
    "std::process::ChildStdin",
    "std::process::ChildStdout",
];

impl<'t> Translator<'_, 't> {
    /// The answer of `name` on a value of the outside type `owner`, when the standard library
    /// declares it.
    pub(super) fn standard_answer(&mut self, owner: &str, name: &str) -> Option<Type> {
        let (_, good) = ANSWERS.iter().find(|(held, _)| *held == name)?;
        let owner = owner.trim_start_matches("dyn ").trim_start_matches("impl ");
        let whole = self.whole_path(owner.split('+').next()?.trim());
        let rest = OWNERS.iter().find_map(|held| whole.strip_prefix(held))?;
        let made = [
            "::open()",
            "::create()",
            "::new()",
            "::connect()",
            "::lock()",
        ];
        let plain = rest.is_empty() || rest.starts_with('<') || made.contains(&rest);
        if !plain || !self.syntax.named("function", name).is_empty() {
            return None;
        }
        Some(self.or_error(good))
    }

    /// The answer of the function `whole` of the standard library.
    pub(super) fn standard_function(&mut self, whole: &str) -> Option<Type> {
        let (_, good) = FUNCTIONS.iter().find(|(held, _)| *held == whole)?;
        Some(self.or_error(good))
    }

    /// The answer of `name` on a formatter that the function gets and writes to.
    pub(super) fn format_flag(
        &mut self,
        receiver: Node<'t>,
        value: &Value,
        name: &str,
    ) -> Option<Type> {
        matches!(self.types.head(&value.ty), Type::Text(_)).then_some(())?;
        let (_, gives) = FLAGS.iter().find(|(held, _)| *held == name)?;
        let own = self.syntax.text(receiver);
        let mut around = std::iter::successors(receiver.parent(), Node::parent);
        let function = around.find(|node| node.kind() == "function_item")?;
        let parameters = function.child_by_field_name("parameters")?;
        let mut held = Syntax::children(parameters).into_iter();
        held.find(|held| {
            let pattern = held.child_by_field_name("pattern");
            let ty = held.child_by_field_name("type");
            pattern.is_some_and(|pattern| self.syntax.text(pattern) == own)
                && ty.is_some_and(|ty| self.syntax.text(ty).contains("Formatter"))
        })?;
        self.syntax
            .named("function", name)
            .is_empty()
            .then_some(())?;
        let ty = self.type_named(gives)?;
        Some(match gives {
            &"usize" => Type::Option(Box::new(ty)),
            _ => ty,
        })
    }

    fn or_error(&mut self, good: &str) -> Type {
        let known = self.type_named(good);
        let good = known.unwrap_or_else(|| self.foreign_type(good));
        let bad = self.foreign_type("std::io::Error");
        Type::Result(Box::new(good), Box::new(bad))
    }

    /// The same for the call `node`, whose arguments the library can change. Such a call keeps no
    /// reference to them.
    pub(super) fn standard_call(&mut self, node: Node<'t>) -> Option<Type> {
        let function = node.child_by_field_name("function")?;
        let receiver = function.child_by_field_name("value")?;
        let name = self.syntax.text(function.child_by_field_name("field")?);
        ANSWERS.iter().find(|(held, _)| *held == name)?;
        let saved = self.clone();
        let owner: Outcome<Option<String>> = self
            .value(receiver)
            .and_then(|value| self.outer_owner(node, &value));
        self.back_to(saved);
        let found = self.standard_answer(&owner.ok()??, name)?;
        self.apart.borrow_mut().insert(node.id());
        self.plain.borrow_mut().insert(node.id());
        Some(found)
    }
}
