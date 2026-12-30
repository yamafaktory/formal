//! The other files that a file can name: its package in Go, its crate and the crates beside it in Rust.

use std::{
    fs,
    path::{
        Path,
        PathBuf,
    },
};

use serde::Deserialize;

use super::{
    Part,
    build::Build,
    files::{
        Source,
        built,
    },
    language::Language,
};

/// How the files of a project become modules.
#[derive(Debug, Deserialize)]
pub(super) struct Layout {
    manifest: String,
    folder: String,
    roots: Vec<String>,
    index: String,
    programs: String,
}

const MOST_FILES: usize = 4000;

impl Layout {
    fn manifest(&self, folder: &Path) -> Option<toml::Table> {
        fs::read_to_string(folder.join(&self.manifest))
            .ok()?
            .parse()
            .ok()
    }

    fn crate_name(manifest: &toml::Table) -> Option<String> {
        let held = |table: &str| Some(manifest.get(table)?.get("name")?.as_str()?.to_string());
        let name = held("lib").or(held("package"))?;
        Some(name.replace('-', "_"))
    }

    fn beside(&self, folder: &Path, manifest: &toml::Table) -> Vec<PathBuf> {
        let above = folder.ancestors().find_map(|folder| {
            let manifest = self.manifest(folder)?;
            manifest.get("workspace")?;
            Some((folder.to_path_buf(), manifest))
        });
        let held = manifest.get("dependencies").and_then(toml::Value::as_table);
        let held = held.into_iter().flatten();
        held.filter_map(|(name, wanted)| {
            if let Some(path) = wanted.get("path") {
                return Some(folder.join(path.as_str()?));
            }
            wanted.get("workspace")?;
            let (root, manifest) = above.as_ref()?;
            let shared = manifest.get("workspace")?.get("dependencies")?.get(name)?;
            Some(root.join(shared.get("path")?.as_str()?))
        })
        .collect()
    }

    fn module(&self, crate_name: &str, source: &Path, file: &Path) -> Option<Vec<String>> {
        let inner = file.strip_prefix(source).ok()?.with_extension("");
        let words = inner.iter().map(|word| word.to_str().map(str::to_string));
        let mut words = words.collect::<Option<Vec<String>>>()?;
        let root = words.len() == 1 && self.roots.contains(&words[0]);
        if root || words.last() == Some(&self.index) {
            words.pop();
        }
        let program = words.len() > 1 && words[0] == self.programs;
        if program {
            let name = words.remove(1);
            words[0] = format!("{}/{name}", self.programs);
            if words.last().is_some_and(|last| self.roots.contains(last)) {
                words.pop();
            }
        } else {
            words.insert(0, crate_name.to_string());
        }
        Some(words)
    }

    pub(super) fn parts(
        &self,
        file: &Path,
        text: &str,
        end: &str,
        features: &dyn Fn(&toml::Table) -> Vec<String>,
    ) -> Option<Vec<Part>> {
        let home = file.ancestors().skip(1).find(|folder| {
            self.manifest(folder)
                .is_some_and(|held| held.contains_key("package"))
        })?;
        let own = Part {
            file: String::new(),
            text: text.to_string(),
            module: Vec::new(),
            features: self.manifest(home).as_ref().map(features),
        };
        let mut parts = vec![own];
        let mut waiting = vec![home.to_path_buf()];
        let mut seen: Vec<PathBuf> = Vec::new();
        while let Some(folder) = waiting.pop() {
            let Ok(folder) = folder.canonicalize() else {
                continue;
            };
            if seen.contains(&folder) {
                continue;
            }
            let Some(manifest) = self.manifest(&folder) else {
                continue;
            };
            waiting.extend(self.beside(&folder, &manifest));
            seen.push(folder.clone());
            let source = folder.join(&self.folder);
            let name = Self::crate_name(&manifest)?;
            let mut files = Vec::new();
            listed(&source, end, &mut files);
            let first = seen.len() == 1;
            let main = |path: &Path| {
                let stem = path.file_stem().and_then(|stem| stem.to_str());
                path.parent() == Some(&source)
                    && stem.is_some_and(|stem| self.roots.iter().any(|root| root == stem))
            };
            let chosen = if first && main(file) {
                file.to_path_buf()
            } else {
                let mut roots = self.roots.iter();
                let found = roots.find_map(|root| {
                    files.iter().find(|path| {
                        main(path) && path.file_stem().is_some_and(|stem| stem == root.as_str())
                    })
                });
                found.cloned().unwrap_or_default()
            };
            let held = first.then(|| features(&manifest));
            let mut sources = Vec::new();
            for path in files {
                let module = self.module(&name, &source, &path)?;
                let text = if first && path == file {
                    Ok(text.to_string())
                } else if !main(&path) || path == chosen {
                    fs::read_to_string(&path)
                } else {
                    continue;
                };
                sources.extend(text.ok().map(|text| Source { path, text, module }));
            }
            let build = Build {
                features: held.as_deref(),
            };
            for Source { path, text, module } in built(sources, file, &build) {
                if first && path == file {
                    parts[0].module = module;
                } else {
                    parts.push(Part {
                        file: path.display().to_string(),
                        text,
                        module,
                        features: held.clone(),
                    });
                }
            }
        }
        (!parts[0].module.is_empty() && parts.len() < MOST_FILES).then_some(parts)
    }
}

fn listed(folder: &Path, end: &str, found: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(folder) else {
        return;
    };
    let mut entries: Vec<PathBuf> = entries
        .filter_map(|entry| Some(entry.ok()?.path()))
        .collect();
    entries.sort();
    for path in entries {
        if path.is_dir() {
            listed(&path, end, found);
        } else if path.extension().is_some_and(|held| held == end) {
            found.push(path);
        }
    }
}

pub(super) fn neighbours(language: &Language, file: &Path, text: &str) -> Vec<(String, String)> {
    let name = file.display().to_string();
    let own = language.package(&name, text);
    let mut files = Vec::new();
    if let Some(folder) = file.parent().filter(|_| own.is_some())
        && let Ok(entries) = fs::read_dir(folder)
    {
        files = entries
            .filter_map(|entry| Some(entry.ok()?.path()))
            .collect();
        files.sort();
    }
    files
        .into_iter()
        .filter(|other| other != file && other.extension() == file.extension())
        .filter_map(|other| {
            let text = fs::read_to_string(&other).ok()?;
            let name = other.display().to_string();
            let same = language.package(&name, &text) == own;
            same.then_some((name, text))
        })
        .collect()
}
