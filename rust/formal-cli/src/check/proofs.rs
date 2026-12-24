//! The proof files of a spec, and which one formal sends for each property.

use std::{
    cmp::Reverse,
    collections::BTreeSet,
    fs,
    path::{
        Path,
        PathBuf,
    },
};

use formal_core::lean_spec::declared_theorems;
use formal_service::{
    cache::ProofCache,
    checker::{
        Checker,
        Outcome,
        Verifier,
    },
    session::Session,
};

pub(super) struct Proof<'a> {
    pub(super) id: String,
    pub(super) path: PathBuf,
    pub(super) own: bool,
    pub(super) files: Vec<&'a Beside>,
}

/// A file next to the proofs of a spec, with the theorems it declares.
pub(super) struct Beside {
    path: PathBuf,
    text: Result<String, String>,
    theorems: Vec<String>,
}

impl Beside {
    fn read(&self) -> Result<&str, String> {
        self.text
            .as_deref()
            .map_err(|e| format!("{}: {e}", self.path.display()))
    }
}

/// Put back to work each property whose proof files are not the ones that gave its proof.
pub(super) fn reopen_changed(
    session: &mut Session,
    cache: &ProofCache,
    layout: &[(String, PathBuf)],
    beside: &[Beside],
) {
    for (id, path) in layout {
        let files = files_of(id, path, beside);
        let known = files.is_empty()
            || texts_of(&files).is_ok_and(|texts| session.came_from(cache, id, &texts));
        if !known {
            session.reopen(id);
        }
    }
}

/// The file of `id`, or without one each file of `beside` that declares its theorem.
fn files_of<'a>(id: &str, path: &Path, beside: &'a [Beside]) -> Vec<&'a Beside> {
    if let Some(own) = beside.iter().find(|file| file.path == path) {
        return vec![own];
    }
    let theorem = format!("{id}.holds");
    beside
        .iter()
        .filter(|file| file.theorems.contains(&theorem))
        .collect()
}

/// The texts of `files` in the order of their paths.
pub(super) fn texts_of<'a>(files: &[&'a Beside]) -> Result<Vec<&'a str>, String> {
    let mut files = files.to_vec();
    files.sort_by_key(|file| &file.path);
    files.into_iter().map(Beside::read).collect()
}

pub(super) fn proof_files<'a>(
    session: &Session,
    layout: &[(String, PathBuf)],
    beside: &'a mut [Beside],
) -> Vec<Proof<'a>> {
    let work = session.work_ids();
    let mut proofs: Vec<Proof> = layout
        .iter()
        .filter(|(id, _)| work.contains(&id.as_str()))
        .filter(|(id, _)| session.refuted.iter().all(|refuted| refuted.id != *id))
        .map(|(id, path)| Proof {
            id: id.clone(),
            path: path.clone(),
            own: beside.iter().any(|file| file.path == *path),
            files: Vec::new(),
        })
        .collect();
    let theorems: Vec<String> = proofs
        .iter()
        .map(|proof| format!("{}.holds", proof.id))
        .collect();
    beside.sort_by_key(|file| {
        Reverse(
            file.theorems
                .iter()
                .filter(|name| theorems.contains(name))
                .count(),
        )
    });
    let beside: &'a [Beside] = beside;
    for proof in &mut proofs {
        proof.files = files_of(&proof.id, &proof.path, beside);
        if let Some(file) = proof.files.first() {
            proof.path.clone_from(&file.path);
        }
    }
    proofs
}

/// Check each proof that has a file. A property that takes the file of another one tries the
/// next file that declares its theorem, until one holds.
pub(super) fn submit<V: Verifier>(
    session: &mut Session,
    checker: &Checker<'_, V>,
    cache: &ProofCache,
    files: &mut [Proof<'_>],
) -> Result<Vec<Outcome>, String> {
    let mut outcomes: Vec<Outcome> = Vec::new();
    let mut round: Vec<&mut Proof<'_>> = files
        .iter_mut()
        .filter(|proof| !proof.files.is_empty())
        .collect();
    let mut turn = 0;
    while !round.is_empty() {
        let submitted: Vec<(String, String)> = round
            .iter()
            .map(|proof| {
                proof.files[turn]
                    .read()
                    .map(|lean| (proof.id.clone(), lean.to_string()))
            })
            .collect::<Result<_, _>>()?;
        outcomes.retain(|outcome| submitted.iter().all(|(id, _)| *id != outcome.id));
        outcomes.extend(
            session
                .check(checker, cache, &submitted)
                .map_err(|e| e.to_string())?,
        );
        turn += 1;
        round.retain_mut(|proof| {
            let next = proof
                .files
                .get(turn)
                .filter(|_| !session.verified.contains_key(&proof.id));
            next.is_some_and(|next| {
                proof.path.clone_from(&next.path);
                true
            })
        });
    }
    Ok(outcomes)
}

/// Each Lean file in the directories of `layout`, by name.
pub(super) fn proofs_beside(layout: &[(String, PathBuf)]) -> Vec<Beside> {
    let directories: BTreeSet<&Path> = layout
        .iter()
        .filter_map(|(_, path)| path.parent())
        .collect();
    let files: BTreeSet<PathBuf> = directories
        .into_iter()
        .filter_map(|directory| fs::read_dir(directory).ok())
        .flatten()
        .filter_map(|entry| Some(entry.ok()?.path()))
        .filter(|path| {
            path.is_file()
                && path
                    .extension()
                    .is_some_and(|extension| extension == "lean")
        })
        .collect();
    files
        .into_iter()
        .map(|path| {
            let text = fs::read_to_string(&path).map_err(|e| e.to_string());
            Beside {
                theorems: text.as_deref().map_or_default(declared_theorems),
                path,
                text,
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use formal_core::lean_spec::Refutation;

    use super::{
        super::testing::session,
        *,
    };

    #[test]
    fn a_property_without_a_file_takes_the_file_that_declares_its_theorem() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let shared = dir.path().join("invariant.lean");
        fs::write(
            &shared,
            "namespace R\ntheorem p.holds : p := trivial\ntheorem q.holds : q := trivial\nend R\n\
             -- theorem R.r.holds : R.r\n",
        )
        .expect("written");
        let own = dir.path().join("q.lean");
        fs::write(&own, "theorem R.q.holds : R.q := trivial\n").expect("written");
        let layout = ["p", "q", "r"]
            .map(|name| (format!("R.{name}"), dir.path().join(format!("{name}.lean"))));
        let mut beside = proofs_beside(&layout);
        let files = proof_files(&session(&["R.p", "R.q", "R.r"]), &layout, &mut beside);
        let found: Vec<(&Path, bool)> = files
            .iter()
            .map(|file| (file.path.as_path(), !file.files.is_empty()))
            .collect();
        assert_eq!(
            found,
            [
                (shared.as_path(), true),
                (own.as_path(), true),
                (dir.path().join("r.lean").as_path(), false)
            ]
        );
    }

    #[test]
    fn only_work_that_is_not_refuted_looks_for_a_proof() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let written = dir.path().join("p.lean");
        fs::write(&written, "").expect("the proof is written");
        let mut session = session(&["R.p", "R.q", "R.r"]);
        session.verified.insert("R.q".to_string(), String::new());
        session.refuted.push(Refutation {
            id: "R.r".to_string(),
            counterexample: Vec::new(),
            issue: String::new(),
        });
        let layout = vec![
            ("R.p".to_string(), written.clone()),
            ("R.q".to_string(), dir.path().join("q.lean")),
            ("R.r".to_string(), dir.path().join("r.lean")),
        ];
        let mut beside = proofs_beside(&layout);
        let files = proof_files(&session, &layout, &mut beside);
        assert_eq!(files.len(), 1);
        assert_eq!(files[0].id, "R.p");
        assert!(files[0].own);
    }
}
