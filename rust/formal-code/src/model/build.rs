//! What a condition on the build says: for Linux on x86-64, without tests, with the default features.

use tree_sitter::Node;

pub(super) const BUILD: &str = "the default features on Linux x86-64";
pub(super) const WHOLE_BUILD: &str = "all features on Linux x86-64";

const TARGET: [(&str, &str); 8] = [
    ("target_os", "linux"),
    ("target_arch", "x86_64"),
    ("target_family", "unix"),
    ("target_env", "gnu"),
    ("target_vendor", "unknown"),
    ("target_endian", "little"),
    ("target_pointer_width", "64"),
    ("panic", "unwind"),
];

/// The other builds that formal reads a function in when the first one leaves it out, with the
/// a word that a condition about it holds and the conditions that differ there.
pub(super) const OTHERS: [(&str, &str, &[&str]); 6] = [
    (
        "Windows x86-64",
        "windows",
        &[
            "windows",
            "not(unix)",
            "target_os = \"windows\"",
            "not(target_os = \"linux\")",
            "target_family = \"windows\"",
            "not(target_family = \"unix\")",
            "target_env = \"msvc\"",
            "not(target_env = \"gnu\")",
            "target_vendor = \"pc\"",
            "not(target_vendor = \"unknown\")",
        ],
    ),
    (
        "Arm64 macOS",
        "apple",
        &[
            "target_os = \"macos\"",
            "not(target_os = \"linux\")",
            "target_vendor = \"apple\"",
            "not(target_vendor = \"unknown\")",
            "target_arch = \"aarch64\"",
            "not(target_arch = \"x86_64\")",
            "target_env = \"\"",
            "not(target_env = \"gnu\")",
        ],
    ),
    (
        "Arm64 Linux",
        "aarch64",
        &[
            "target_arch = \"aarch64\"",
            "not(target_arch = \"x86_64\")",
            "target_feature = \"neon\"",
        ],
    ),
    (
        "Arm64 Android",
        "android",
        &[
            "target_os = \"android\"",
            "not(target_os = \"linux\")",
            "target_arch = \"aarch64\"",
            "not(target_arch = \"x86_64\")",
            "target_env = \"\"",
            "not(target_env = \"gnu\")",
        ],
    ),
    (
        "FreeBSD x86-64",
        "bsd",
        &[
            "target_os = \"freebsd\"",
            "not(target_os = \"linux\")",
            "target_env = \"\"",
            "not(target_env = \"gnu\")",
        ],
    ),
    ("Linux x86-64 in a test", "test", &["test"]),
];

/// The part of the code that a condition decides about.
pub(super) enum Kept {
    All,
    None,
    Unknown,
}

pub(super) struct Build<'f> {
    pub(super) features: Option<&'f [String]>,
}

/// How the list of features holds a condition that formal takes to be true.
pub(super) fn assumed(condition: &str) -> String {
    let plain: String = condition.split_whitespace().collect();
    format!("cfg({})", plain.replace(",)", ")"))
}

/// The condition that formal could not decide, when a refusal is about one.
pub(super) fn undecided(what: &str) -> Option<&str> {
    let (text, _) = what
        .strip_prefix("`#[cfg(")?
        .split_once(")]` can change what")?;
    Some(text)
}

fn parts(text: &str) -> Vec<&str> {
    let (mut depth, mut quoted, mut start) = (0, false, 0);
    let mut found = Vec::new();
    for (at, letter) in text.char_indices() {
        match letter {
            '"' => quoted = !quoted,
            '(' if !quoted => depth += 1,
            ')' if !quoted => depth -= 1,
            ',' if !quoted && depth == 0 => {
                found.push(text[start..at].trim());
                start = at + 1;
            }
            _ => {}
        }
    }
    found.push(text[start..].trim());
    found.retain(|part| !part.is_empty());
    found
}

impl Build<'_> {
    pub(super) fn assumes(&self) -> bool {
        let mut held = self.features.into_iter().flatten();
        held.any(|held| held.starts_with("cfg("))
    }

    pub(super) fn holds(&self, text: &str) -> Option<bool> {
        let text = text.trim();
        let given = assumed(text);
        if let Some(held) = self.features {
            if held.contains(&given) {
                return Some(true);
            }
            if held.contains(&assumed(&format!("not({text})"))) {
                return Some(false);
            }
        }
        if let Some((name, inner)) = text.split_once('(')
            && let Some(inner) = inner.strip_suffix(')')
        {
            let held = parts(inner).into_iter().map(|part| self.holds(part));
            let held: Vec<Option<bool>> = held.collect();
            return match (name.trim(), held.as_slice()) {
                ("not", [only]) => only.map(|held| !held),
                ("all", held) if held.contains(&Some(false)) => Some(false),
                ("any", held) if held.contains(&Some(true)) => Some(true),
                ("all", held) => (!held.contains(&None)).then_some(true),
                ("any", held) => (!held.contains(&None)).then_some(false),
                _ => None,
            };
        }
        let Some((name, value)) = text.split_once('=') else {
            return match text {
                "unix" | "debug_assertions" | "overflow_checks" | "true" => Some(true),
                "windows" | "test" | "doc" | "doctest" | "docsrs" | "miri" | "false" => Some(false),
                _ => None,
            };
        };
        let value = value.trim().strip_prefix('"')?.strip_suffix('"')?;
        match name.trim() {
            "feature" => self
                .features
                .map(|held| held.iter().any(|held| held == value)),
            "target_feature" => Some(matches!(value, "fxsr" | "sse" | "sse2")),
            "target_has_atomic" => Some(matches!(value, "8" | "16" | "32" | "64" | "ptr")),
            name => {
                let (_, own) = TARGET.iter().find(|(held, _)| *held == name)?;
                Some(*own == value)
            }
        }
    }

    pub(super) fn keeps(&self, attribute: &str) -> Option<Kept> {
        let inner = attribute
            .trim()
            .strip_prefix('#')?
            .trim_start_matches('!')
            .trim()
            .strip_prefix('[')?
            .strip_suffix(']')?
            .trim();
        let (name, rest) = inner.split_once('(')?;
        let rest = rest.strip_suffix(')')?;
        let known = |held: Option<bool>, yes, no| match held {
            Some(true) => yes,
            Some(false) => no,
            None => Kept::Unknown,
        };
        match name.trim() {
            "cfg" => Some(known(self.holds(rest), Kept::All, Kept::None)),
            "cfg_attr" => {
                let held = self.holds(parts(rest).first()?);
                Some(known(held, Kept::Unknown, Kept::All))
            }
            _ => None,
        }
    }
}

/// The code that the attribute `node` is about.
pub(super) fn subject(node: Node<'_>) -> Option<Node<'_>> {
    let above = node.parent()?;
    let whole = [
        "match_arm",
        "field_initializer",
        "shorthand_field_initializer",
    ];
    if whole.contains(&above.kind()) {
        return Some(above);
    }
    let mut next = node.next_named_sibling()?;
    while next.is_extra() || next.kind() == node.kind() {
        next = next.next_named_sibling()?;
    }
    Some(next)
}

pub(super) fn default_features(manifest: &toml::Table) -> Vec<String> {
    with_theirs(manifest, vec!["default".to_string()])
}

/// The features `waiting`, with each one that they turn on.
pub(super) fn with_theirs(manifest: &toml::Table, mut waiting: Vec<String>) -> Vec<String> {
    let table = manifest.get("features").and_then(toml::Value::as_table);
    let mut found: Vec<String> = Vec::new();
    while let Some(name) = waiting.pop() {
        if name.contains(':') || name.contains('/') || found.contains(&name) {
            continue;
        }
        let wanted = table.and_then(|table| table.get(&name)?.as_array());
        let wanted = wanted.into_iter().flatten();
        waiting.extend(wanted.filter_map(|held| {
            let held = held.as_str()?;
            let (dependency, feature) = held.split_once('/').unwrap_or((held, ""));
            let only_then = dependency.ends_with('?');
            Some(
                if feature.is_empty() || only_then {
                    held
                } else {
                    dependency
                }
                .to_string(),
            )
        }));
        found.push(name);
    }
    found
}

pub(super) fn every_feature(manifest: &toml::Table) -> Vec<String> {
    let names = |table: &str| {
        let table = manifest.get(table).and_then(toml::Value::as_table);
        table.into_iter().flatten()
    };
    let optional = names("dependencies")
        .filter(|(_, wanted)| wanted.get("optional").and_then(toml::Value::as_bool) == Some(true));
    names("features")
        .chain(optional)
        .map(|(name, _)| name.clone())
        .collect()
}

/// The features that each condition of `text` asks for, when it also asks that another one is off.
pub(super) fn asked_alone(text: &str) -> Vec<Vec<String>> {
    let mut found = Vec::new();
    for (at, start) in text.match_indices("cfg(") {
        let rest = &text[at + start.len()..];
        let (mut depth, mut quoted) = (1, false);
        let end = rest.find(|letter: char| {
            match letter {
                '"' => quoted = !quoted,
                '(' if !quoted => depth += 1,
                ')' if !quoted => depth -= 1,
                _ => {}
            }
            depth == 0
        });
        let (mut on, mut off) = (Vec::new(), Vec::new());
        named(end.map_or("", |end| &rest[..end]), &mut on, &mut off);
        on.sort();
        if !off.is_empty() && !found.contains(&on) {
            found.push(on);
        }
    }
    found
}

fn named(condition: &str, on: &mut Vec<String>, off: &mut Vec<String>) {
    let condition = condition.trim();
    if let Some((name, inner)) = condition.split_once('(') {
        for part in parts(inner.strip_suffix(')').unwrap_or(inner)) {
            if name.trim() == "not" {
                named(part, off, on);
            } else {
                named(part, on, off);
            }
        }
    } else if let Some((name, value)) = condition.split_once('=')
        && name.trim() == "feature"
    {
        on.push(value.trim().trim_matches('"').to_string());
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_condition_holds_when_the_default_build_for_linux_holds_it() {
        let features = ["default", "std", "alloc"].map(String::from);
        let build = Build {
            features: Some(&features),
        };
        for (text, holds) in [
            ("test", Some(false)),
            ("not(test)", Some(true)),
            ("feature = \"std\"", Some(true)),
            ("feature = \"no-panic\"", Some(false)),
            ("any(feature = \"alloc\", test)", Some(true)),
            (
                "all(feature = \"std\", any(target_arch = \"x86_64\", target_arch = \"aarch64\"))",
                Some(true),
            ),
            ("target_arch = \"aarch64\"", Some(false)),
            ("not(no_alloc)", None),
            ("all(no_alloc, windows)", Some(false)),
            ("any(no_alloc, unix)", Some(true)),
            ("any(no_alloc, windows)", None),
            ("version(\"1.2\")", None),
            ("target_feature = \"avx2\"", Some(false)),
            ("target_abi = \"\"", None),
        ] {
            assert_eq!(build.holds(text), holds, "{text}");
        }
        let unknown = Build { features: None };
        assert_eq!(unknown.holds("feature = \"std\""), None);
        assert_eq!(unknown.holds("unix"), Some(true));
    }

    #[test]
    fn a_default_feature_brings_the_features_it_names() {
        let manifest = "[features]\ndefault = [\"std\"]\nstd = [\"alloc\", \"dep:x\", \"y/z\", \"w?/z\"]\nalloc = []\nextra = []\n";
        let mut found = default_features(&manifest.parse().expect("a manifest"));
        found.sort();
        assert_eq!(found, ["alloc", "default", "std", "y"]);
        assert_eq!(default_features(&toml::Table::new()), ["default"]);
    }
}
