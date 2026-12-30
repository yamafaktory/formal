//! The files that the build of a crate holds, from the `mod` lines of its other files. A file stays
//! unless each line that names it has a condition that is false.

use std::path::{
    Path,
    PathBuf,
};

use super::build::{
    Build,
    Kept,
};

pub(super) struct Source {
    pub(super) path: PathBuf,
    pub(super) text: String,
    pub(super) module: Vec<String>,
}

struct Line<'s> {
    name: &'s str,
    path: Option<&'s str>,
    kept: bool,
}

fn attribute(text: &str) -> Option<(&str, &str)> {
    if !text.starts_with("#[") {
        return None;
    }
    let (mut depth, mut quoted) = (0, false);
    for (at, letter) in text.char_indices() {
        match letter {
            '"' => quoted = !quoted,
            '[' if !quoted => depth += 1,
            ']' if !quoted => {
                depth -= 1;
                if depth == 0 {
                    return Some(text.split_at(at + 1));
                }
            }
            _ => {}
        }
    }
    None
}

fn module_name(text: &str) -> Option<&str> {
    let line = text.lines().next()?.trim();
    let line = match line.strip_prefix("pub") {
        Some(rest) if rest.starts_with('(') => rest.split_once(')')?.1.trim_start(),
        Some(rest) => rest.trim_start(),
        None => line,
    };
    let name = line.strip_prefix("mod ")?.split_once(';')?.0.trim();
    let name = name.strip_prefix("r#").unwrap_or(name);
    let plain = |letter: char| letter.is_alphanumeric() || letter == '_';
    name.chars().all(plain).then_some(name)
}

fn lines<'s>(text: &'s str, build: &Build<'_>) -> Vec<Line<'s>> {
    let mut found = Vec::new();
    let mut held: Vec<&str> = Vec::new();
    let mut rest = text;
    loop {
        rest = rest.trim_start();
        if rest.is_empty() {
            return found;
        }
        if let Some((one, after)) = attribute(rest) {
            held.push(one);
            rest = after;
            continue;
        }
        if !rest.starts_with("//") {
            if let Some(name) = module_name(rest) {
                let path = |text: &&'s str| {
                    let inner = text.strip_prefix("#[")?.strip_suffix(']')?;
                    let value = inner.trim().strip_prefix("path")?.trim_start();
                    let value = value.strip_prefix('=')?.trim();
                    value.strip_prefix('"')?.strip_suffix('"')
                };
                found.push(Line {
                    name,
                    path: held.iter().find_map(path),
                    kept: !held
                        .iter()
                        .any(|text| matches!(build.keeps(text), Some(Kept::None))),
                });
            }
            held.clear();
        }
        rest = rest.split_once('\n').map_or("", |(_, rest)| rest);
    }
}

fn plain(path: &Path) -> PathBuf {
    let mut found = PathBuf::new();
    for part in path.components() {
        match part {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                found.pop();
            }
            part => found.push(part),
        }
    }
    found
}

/// Leaves out what the build does not hold, but never the file `asked`.
pub(super) fn built(sources: Vec<Source>, asked: &Path, build: &Build<'_>) -> Vec<Source> {
    let mut placed: Vec<(PathBuf, Vec<String>, bool)> = Vec::new();
    let mut named: Vec<(Vec<String>, bool)> = Vec::new();
    for source in &sources {
        for line in lines(&source.text, build) {
            let mut module = source.module.clone();
            module.push(line.name.to_string());
            let folder = source.path.parent().unwrap_or(Path::new(""));
            match line.path {
                Some(path) => placed.push((plain(&folder.join(path)), module, line.kept)),
                None => named.push((module, line.kept)),
            }
        }
    }
    let mut left_out: Vec<Vec<String>> = Vec::new();
    let mut found = Vec::new();
    for mut source in sources {
        let lines = placed.iter().filter(|(path, ..)| *path == source.path);
        let lines: Vec<_> = lines.collect();
        let kept = lines.iter().find(|(.., kept)| *kept);
        if let Some((_, module, _)) = kept {
            source.module.clone_from(module);
        }
        let mut plain = named.iter().filter(|(name, _)| *name == source.module);
        let first = plain.next();
        let away = match (lines.is_empty(), kept) {
            (false, kept) => kept.is_none() && first.is_none(),
            (true, _) => first.is_some_and(|(_, kept)| !kept) && plain.all(|(_, kept)| !kept),
        };
        if away {
            left_out.push(source.module.clone());
        }
        found.push(source);
    }
    found.retain(|source| {
        let away = |module: &Vec<String>| source.module.starts_with(module);
        source.path == asked || !left_out.iter().any(away)
    });
    found
}

#[cfg(test)]
mod tests {
    use super::*;

    fn left(files: &[(&str, &str, &str)], asked: &str) -> Vec<String> {
        let sources = files.iter().map(|(path, module, text)| Source {
            path: PathBuf::from(path),
            text: (*text).to_string(),
            module: module.split("::").map(str::to_string).collect(),
        });
        let build = Build { features: None };
        let found = built(sources.collect(), Path::new(asked), &build);
        let shown =
            |source: Source| format!("{} {}", source.path.display(), source.module.join("::"));
        found.into_iter().map(shown).collect()
    }

    #[test]
    fn a_file_of_another_system_is_left_out_with_all_below_it() {
        let files = [
            (
                "s/lib.rs",
                "a",
                "#[cfg(unix)]\nmod unix;\n/// Text.\n#[cfg(windows)]\npub(crate) mod win;",
            ),
            ("s/unix.rs", "a::unix", ""),
            ("s/win.rs", "a::win", "mod deep;"),
            ("s/win/deep.rs", "a::win::deep", ""),
        ];
        assert_eq!(
            left(&files, "s/lib.rs"),
            ["s/lib.rs a", "s/unix.rs a::unix"]
        );
        assert_eq!(left(&files, "s/win.rs").len(), 3);
    }

    #[test]
    fn a_path_gives_the_place_of_a_file() {
        let files = [
            (
                "s/lib.rs",
                "a",
                "#[cfg(windows)]\n#[path = \"win/imp.rs\"]\nmod imp;\n#[cfg(unix)]\n#[path = \"nix/imp.rs\"]\nmod imp;",
            ),
            ("s/nix/imp.rs", "a::nix::imp", ""),
            ("s/win/imp.rs", "a::win::imp", ""),
        ];
        assert_eq!(
            left(&files, "s/lib.rs"),
            ["s/lib.rs a", "s/nix/imp.rs a::imp"]
        );
    }

    #[test]
    fn a_file_stays_when_a_condition_or_a_line_is_not_clear() {
        let files = [
            (
                "s/lib.rs",
                "a",
                "#[cfg(loom)] mod b;\ncfg_x! { mod c; }\n#[cfg(windows)] mod d;\nmod d;",
            ),
            ("s/b.rs", "a::b", ""),
            ("s/c.rs", "a::c", ""),
            ("s/d.rs", "a::d", ""),
            ("s/e.rs", "a::e", ""),
        ];
        assert_eq!(left(&files, "s/lib.rs").len(), 5);
    }
}
