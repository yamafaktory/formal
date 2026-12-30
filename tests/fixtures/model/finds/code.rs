pub fn edges(text: &str) -> (bool, bool, bool, bool) {
    (
        text.ends_with(['a', 'é']),
        text.starts_with(&['a', 'b']),
        text.ends_with(|c: char| c.is_ascii_digit()),
        text.contains(&['x', 'é'][..]),
    )
}

pub fn dashed(text: &str) -> (String, String) {
    (
        text.replace(['a', 'é'], "--"),
        text.replace(|c: char| c == 'b', ""),
    )
}

pub fn spots(text: &str, part: &str) -> (Vec<(usize, String)>, Vec<(usize, String)>) {
    let owned = |(at, held): (usize, &str)| (at, held.to_string());
    (
        text.match_indices(part).map(owned).collect(),
        text.match_indices(['a', 'é']).map(owned).collect(),
    )
}

pub fn last_spot(text: &str, part: &str) -> (Option<usize>, Option<usize>, Option<usize>) {
    (text.rfind(part), text.rfind('a'), text.rfind(['b', 'é']))
}

pub fn few(text: &str, part: &str, n: usize) -> (Vec<String>, Vec<String>) {
    (
        text.splitn(n, part).map(String::from).collect(),
        text.rsplitn(n, part).map(String::from).collect(),
    )
}

pub fn few_letters(text: &str, n: usize) -> (Vec<String>, Vec<String>) {
    (
        text.splitn(n, ['a', 'é']).map(String::from).collect(),
        text.rsplitn(n, 'a').map(String::from).collect(),
    )
}

pub fn back(text: &str, part: &str) -> (Vec<String>, Vec<String>) {
    (
        text.rsplit(part).map(String::from).collect(),
        text.rsplit(['a', 'é']).map(String::from).collect(),
    )
}

pub fn ended(text: &str, part: &str) -> (Vec<String>, Vec<String>) {
    (
        text.split_inclusive(part).map(String::from).collect(),
        text.split_inclusive(['a', 'é']).map(String::from).collect(),
    )
}

pub fn halves_of(text: &str) -> (Option<(String, String)>, Option<(String, String)>) {
    let owned = |(a, b): (&str, &str)| (a.to_string(), b.to_string());
    (
        text.split_once(['a', 'é']).map(owned),
        text.rsplit_once(['a', 'é']).map(owned),
    )
}

pub fn bare_sides(text: &str) -> (Option<String>, Option<String>, String) {
    (
        text.strip_prefix(['a', 'é']).map(String::from),
        text.strip_suffix(['a', 'é']).map(String::from),
        text.trim_matches(['a', 'é']).to_string(),
    )
}

pub fn counted_parts(text: &str, part: &str) -> (usize, usize) {
    (text.matches(part).count(), text.matches(['a', 'é']).count())
}
