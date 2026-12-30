const MARK: &str = "§{}";

pub fn label(name: &str, at: i64) -> String {
    let ok = at > 1;
    let first = name.chars().next().unwrap_or('?');
    format!(
        "{{{name}}} {1}:{0} {}{ok}{first}{MARK}\u{e9}",
        at,
        name.len()
    )
}

pub fn numbered(text: &str) -> Vec<String> {
    let mut found = vec![];
    for (i, line) in text.lines().enumerate() {
        let line = line.trim_end_matches("ab").trim_start_matches('-');
        found.push(format!("{}. {}", i + 1, line));
    }
    found
}

pub fn pieces(text: &str, part: &str) -> (Vec<String>, String) {
    let parts: Vec<String> = text.split(part).map(str::to_string).collect();
    let words: Vec<&str> = text.split_whitespace().collect();
    (parts, words.join(part))
}

pub fn cut(text: &str, part: &str) -> (Option<(String, String)>, Option<usize>) {
    let last = text
        .rsplit_once(part)
        .map(|(a, b)| (a.to_string(), b.replace('a', "éa")));
    let first = text
        .split_once(':')
        .and_then(|(_, b)| b.find(char::is_whitespace));
    (last, first)
}

pub fn letters(text: &str, part: &str) -> String {
    let kept: String = text
        .char_indices()
        .filter(|(at, c)| at % 2 == 0 || *c == 'é')
        .map(|(_, c)| c.to_ascii_uppercase())
        .collect();
    let rest = text.split(|c: char| c == ',' || c == ';').map(str::trim);
    let rest = rest.filter(|held| !held.is_empty()).collect::<Vec<_>>();
    kept + &rest.join("+") + &text.replace(part, "<>") + text.trim_matches('b')
}
