//! Which files of a folder one build of a package holds.

use regex::Regex;
use serde::Deserialize;

#[derive(Debug, Deserialize)]
pub(super) struct Package {
    name: String,
    skip: String,
    condition: String,
    target: Vec<String>,
    places: Vec<String>,
}

impl Package {
    pub(super) fn name_in<'s>(&self, file: &str, text: &'s str) -> Option<&'s str> {
        let pattern = |text: &str| Regex::new(text).expect("a pattern that the tests compile");
        let name = pattern(&self.name).captures(text)?.get(1)?;
        let stem = file.rsplit(['/', '\\']).next()?.split('.').next()?;
        let mut words = stem.split('_').skip(1).collect::<Vec<_>>();
        words.drain(..words.len().saturating_sub(2));
        let last = words.iter().rev();
        let mut places = last.take_while(|word| self.places.iter().any(|held| held == *word));
        let condition = pattern(&self.condition)
            .captures(&text[..name.start()])
            .is_none_or(|found| Condition::holds(&found[1], &self.target));
        let built = condition && places.all(|word| self.target.iter().any(|held| held == word));
        (built && !file.ends_with(&self.skip)).then(|| name.as_str())
    }
}

struct Condition<'s> {
    words: Vec<&'s str>,
    at: usize,
    target: &'s [String],
}

impl<'s> Condition<'s> {
    fn holds(text: &'s str, target: &'s [String]) -> bool {
        let word = Regex::new(r"&&|\|\||[!()]|[\w.]+").expect("a pattern");
        let words = word.find_iter(text).map(|found| found.as_str()).collect();
        let mut condition = Self {
            words,
            at: 0,
            target,
        };
        let holds = condition.either();
        holds && condition.at == condition.words.len()
    }

    fn next_is(&mut self, word: &str) -> bool {
        let found = self.words.get(self.at) == Some(&word);
        self.at += usize::from(found);
        found
    }

    fn either(&mut self) -> bool {
        let mut holds = self.both();
        while self.next_is("||") {
            holds |= self.both();
        }
        holds
    }

    fn both(&mut self) -> bool {
        let mut holds = self.one();
        while self.next_is("&&") {
            holds &= self.one();
        }
        holds
    }

    fn one(&mut self) -> bool {
        if self.next_is("!") {
            return !self.one();
        }
        if self.next_is("(") {
            let holds = self.either();
            return self.next_is(")") && holds;
        }
        let word = self.words.get(self.at).copied().unwrap_or_default();
        self.at += 1;
        word.starts_with("go1.") || self.target.iter().any(|held| held == word)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_file_counts_when_the_build_for_linux_holds_it() {
        let package = Package {
            name: r"(?m)^package\s+(\w+)".to_string(),
            skip: "_test.go".to_string(),
            condition: r"(?m)^//go:build (.+)$".to_string(),
            target: ["linux", "amd64", "unix"].map(String::from).to_vec(),
            places: ["linux", "windows", "amd64", "arm64"]
                .map(String::from)
                .to_vec(),
        };
        for (file, head, holds) in [
            ("a.go", "", true),
            ("linux.go", "", true),
            ("windows.go", "", true),
            ("a_linux.go", "", true),
            ("a_windows.go", "", false),
            ("a_linux_arm64.go", "", false),
            ("a_linux_amd64.go", "", true),
            ("a_windows_x.go", "", true),
            ("d_windows/a.go", "", true),
            ("a_test.go", "", false),
            ("a.go", "//go:build unix || windows", true),
            ("a.go", "//go:build !(unix || windows)", false),
            ("a.go", "//go:build !unix || windows && amd64", false),
            (
                "a.go",
                "//go:build !windows && (amd64 || arm64) && go1.21",
                true,
            ),
            ("a.go", "//go:build ignore", false),
        ] {
            let text = format!("{head}\n\npackage p\n\n//go:build ignore\n");
            assert_eq!(
                package.name_in(file, &text).is_some(),
                holds,
                "{file} {head}"
            );
        }
    }
}
