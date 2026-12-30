pub fn folded(text: &str) -> (String, String) {
    (text.to_lowercase(), text.to_uppercase())
}

pub fn same_name(first: &str, second: &str) -> bool {
    first.trim().to_lowercase() == second.trim().to_lowercase()
}

pub fn kinds(letter: char) -> (bool, bool, bool, bool, bool) {
    (
        letter.is_alphabetic(),
        letter.is_numeric(),
        letter.is_alphanumeric(),
        letter.is_lowercase(),
        letter.is_uppercase(),
    )
}

pub fn title(text: &str) -> String {
    let mut held = String::new();
    let mut start = true;
    for letter in text.chars() {
        if start {
            held.extend(letter.to_uppercase());
        } else {
            for small in letter.to_lowercase() {
                held.push(small);
            }
        }
        start = !letter.is_alphanumeric();
    }
    held
}

pub fn extended_text(text: &str) -> String {
    let mut held = String::from("a");
    held.extend(text.split(','));
    held.extend(text.chars().rev());
    held
}

pub fn slug(text: &str) -> Vec<String> {
    text.split(|letter: char| !letter.is_alphanumeric())
        .filter(|word| word.chars().any(char::is_alphabetic))
        .map(str::to_lowercase)
        .collect()
}

pub fn greek(kind: u8) -> (String, String) {
    let text = match kind % 6 {
        0 => "ΌΣΟΣ ΣΑΣ",
        1 => "AΣ'",
        2 => "Σ",
        3 => "İstanbul ŉ",
        4 => "straße ﬁ",
        _ => "ǅ Ⅷ ٣",
    };
    (text.to_lowercase(), text.to_uppercase())
}

pub fn decoded(text: &str, at: usize, byte: u8) -> Result<String, usize> {
    let mut bytes = text.as_bytes().to_vec();
    if at < bytes.len() {
        bytes[at] = byte;
    }
    match std::str::from_utf8(&bytes) {
        Ok(text) => Ok(text.to_uppercase()),
        Err(_) => Err(bytes.len()),
    }
}
