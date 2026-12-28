//! The Lean functions that a model uses for what its language does, each written only when the model needs it.

const HELPERS: &str = include_str!("../../languages/helpers.lean");

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|letter: char| !(letter.is_alphanumeric() || matches!(letter, '_' | '.')))
}

pub(super) fn defined(name: &str) -> bool {
    HELPERS.contains(&format!("def Lang.{name} "))
}

pub(super) fn needed(body: &str) -> String {
    let blocks: Vec<(&str, &str)> = HELPERS
        .split("\n\n")
        .filter_map(|block| {
            let own = block.strip_prefix("def Lang.");
            let own = own.or_else(|| block.strip_prefix("inductive Lang."));
            let name = words(own?).next()?;
            Some((name, block.trim_end()))
        })
        .collect();
    let mut wanted: Vec<bool> = blocks
        .iter()
        .map(|(name, _)| {
            let mut words = words(body).filter_map(|word| word.strip_prefix("Lang."));
            words.any(|word| word.split('.').next() == Some(name))
        })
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
