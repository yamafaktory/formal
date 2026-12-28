use std::fmt;

pub trait ToSnaked: ToOwned {
    fn to_snaked(&self) -> Self::Owned;
}

impl ToSnaked for str {
    fn to_snaked(&self) -> Self::Owned {
        AsSnaked(self).to_string()
    }
}

pub struct AsSnaked<T: AsRef<str>>(pub T);

impl<T: AsRef<str>> fmt::Display for AsSnaked<T> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        parted(self.0.as_ref(), lowered, |f| write!(f, "_"), f)
    }
}

fn lowered(text: &str, f: &mut fmt::Formatter) -> fmt::Result {
    let mut letters = text.chars().peekable();
    while let Some(letter) = letters.next() {
        if letter == 'Σ' && letters.peek().is_none() {
            write!(f, "ς")?;
        } else {
            write!(f, "{}", letter.to_lowercase())?;
        }
    }
    Ok(())
}

fn parted<F, G>(
    text: &str,
    mut with_word: F,
    mut boundary: G,
    f: &mut fmt::Formatter,
) -> fmt::Result
where
    F: FnMut(&str, &mut fmt::Formatter) -> fmt::Result,
    G: FnMut(&mut fmt::Formatter) -> fmt::Result,
{
    #[derive(Clone, Copy, PartialEq)]
    enum Mode {
        Boundary,
        Lower,
        Upper,
    }

    let mut first = true;
    for word in text.split(|letter: char| !letter.is_alphanumeric()) {
        let mut letters = word.char_indices().peekable();
        let mut start = 0;
        let mut mode = Mode::Boundary;
        while let Some((at, letter)) = letters.next() {
            if let Some(&(next_at, next)) = letters.peek() {
                let next_mode = if letter.is_lowercase() {
                    Mode::Lower
                } else if letter.is_uppercase() {
                    Mode::Upper
                } else {
                    mode
                };
                if next_mode == Mode::Lower && next.is_uppercase() {
                    if !first {
                        boundary(f)?;
                    }
                    with_word(&word[start..next_at], f)?;
                    first = false;
                    start = next_at;
                    mode = Mode::Boundary;
                } else if mode == Mode::Upper && letter.is_uppercase() && next.is_lowercase() {
                    if !first {
                        boundary(f)?;
                    } else {
                        first = false;
                    }
                    with_word(&word[start..at], f)?;
                    start = at;
                    mode = Mode::Boundary;
                } else {
                    mode = next_mode;
                }
            } else {
                if !first {
                    boundary(f)?;
                } else {
                    first = false;
                }
                with_word(&word[start..], f)?;
                break;
            }
        }
    }
    Ok(())
}

pub fn snaked(text: &str) -> String {
    let mut held = text.to_snaked();
    held.push_str(&"XMLHttp ÉtéΣ".to_snaked());
    held
}
