//! The Lean functions that a model uses for what its language does, each written only when the model needs it.

use std::collections::HashSet;

const HELPERS: &str = include_str!("../../languages/helpers.lean");
const MONOTONE: &str = include_str!("../../languages/monotone.lean");

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|letter: char| !(letter.is_alphanumeric() || matches!(letter, '_' | '.')))
}

pub(super) fn defined(name: &str) -> bool {
    HELPERS.contains(&format!("def Lang.{name} "))
}

/// Whether the helper compares two items of a list, or two keys that it reads from them.
pub(super) fn compares(name: &str) -> bool {
    let start = format!("def Lang.{name} ");
    let line = HELPERS.lines().find(|line| line.starts_with(&start));
    let compared = |line: &str| line.contains("[BEq α]") || line.contains("[BEq β]");
    name == "List.contains" || line.is_some_and(compared)
}

/// Which type of its entry a helper puts in order: the one of the items, or the one of their keys.
pub(super) fn key_of(name: &str) -> Option<usize> {
    match name {
        "sortedUp" | "highestUp" | "lowestUp" => Some(0),
        "sortedUpBy" | "highestUpBy" | "lowestUpBy" => Some(1),
        _ => None,
    }
}

fn lemma_of(name: &str) -> String {
    format!("theorem Lang.{name}_monotone ")
}

pub(super) fn is_followed(line: &str) -> bool {
    let mut held = words(line).filter_map(|word| word.strip_prefix("Lang."));
    held.all(|name| !name.contains("OrStop") || MONOTONE.contains(&lemma_of(name)))
}

pub(super) fn lemmas(helpers: &str) -> String {
    let blocks = MONOTONE.split("\n\n").filter(|block| {
        let name = block.split_once("theorem Lang.");
        let name = name.and_then(|(_, rest)| rest.split_once("_monotone"));
        let declared = ["def", "inductive"];
        name.is_some_and(|(name, _)| {
            let mut declared = declared.iter();
            declared.any(|word| helpers.contains(&format!("{word} Lang.{name} ")))
        })
    });
    blocks
        .flat_map(|block| [block.trim_end(), "\n\n"])
        .collect()
}

pub(super) fn needed(body: &str) -> String {
    let blocks: Vec<(&str, &str)> = HELPERS
        .split("\n\n")
        .filter_map(|block| {
            let own = block.strip_prefix("def Lang.");
            let own = own.or_else(|| block.strip_prefix("inductive Lang."));
            let own = own.or_else(|| block.strip_prefix("opaque Lang."));
            let name = words(own?).next()?;
            Some((name, block.trim_end()))
        })
        .collect();
    let named: HashSet<&str> = words(body)
        .filter_map(|word| word.strip_prefix("Lang."))
        .filter_map(|word| word.split('.').next())
        .collect();
    let mut wanted: Vec<bool> = blocks
        .iter()
        .map(|(name, _)| named.contains(name))
        .collect();
    for at in (0..blocks.len()).rev() {
        if wanted[at] {
            for (before, (name, _)) in blocks[..at].iter().enumerate() {
                wanted[before] |= words(blocks[at].1)
                    .any(|word| word.strip_prefix("Lang.").unwrap_or(word) == *name);
            }
        }
    }
    let kept = blocks.iter().zip(&wanted).filter(|(_, wanted)| **wanted);
    kept.flat_map(|((_, block), _)| [block, "\n\n"]).collect()
}

#[cfg(test)]
mod tests {
    use super::HELPERS;

    #[test]
    fn each_helper_that_can_stop_is_followed_through_a_call_to_itself() {
        let names = HELPERS.lines().filter_map(|line| {
            let name = line.strip_prefix("def Lang.")?.split(' ').next()?;
            name.contains("OrStop").then_some(name)
        });
        let left: Vec<&str> = names
            .filter(|name| !super::is_followed(&format!("(Lang.{name} x)")))
            .collect();
        assert_eq!(left, ["halvedOrStop", "searchedOrStop"]);
    }

    #[test]
    fn no_two_helpers_share_a_name() {
        let names = HELPERS
            .lines()
            .filter_map(|line| line.strip_prefix("def Lang."));
        let mut names: Vec<&str> = names.filter_map(|rest| rest.split(' ').next()).collect();
        names.sort_unstable();
        for pair in names.windows(2) {
            assert_ne!(pair[0], pair[1]);
        }
    }
}
