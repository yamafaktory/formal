//! The Lean functions that a model uses for what its language does, each written only when the model needs it.

const HELPERS: &str = include_str!("../../languages/helpers.lean");

fn words(text: &str) -> impl Iterator<Item = &str> {
    text.split(|letter: char| !(letter.is_alphanumeric() || matches!(letter, '_' | '.')))
}

pub(super) fn needed(body: &str) -> String {
    let blocks: Vec<(&str, &str)> = HELPERS
        .split("\n\n")
        .filter_map(|block| {
            let name = words(block.strip_prefix("def Lang.")?).next()?;
            Some((name, block.trim_end()))
        })
        .collect();
    let mut wanted: Vec<bool> = blocks
        .iter()
        .map(|(name, _)| words(body).any(|word| word.strip_prefix("Lang.") == Some(name)))
        .collect();
    for at in (0..blocks.len()).rev() {
        if wanted[at] {
            for (before, (name, _)) in blocks[..at].iter().enumerate() {
                wanted[before] |= words(blocks[at].1).any(|word| word == *name);
            }
        }
    }
    let kept = blocks.iter().zip(&wanted).filter(|(_, wanted)| **wanted);
    kept.flat_map(|((_, block), _)| [block, "\n\n"]).collect()
}
