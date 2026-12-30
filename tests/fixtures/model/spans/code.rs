fn paint(out: &mut [u8], by: u8) -> usize {
    out[0] = by;
    out.reverse();
    out.len()
}

pub fn painted(items: &[u8], from: usize, to: usize) -> (Vec<u8>, usize) {
    let mut held = items.to_vec();
    let n = paint(&mut held[from..to], 9);
    let last = &mut held[from..];
    last[0] = 7;
    paint(&mut last[..1], 5);
    paint(last, 4);
    (held, n)
}

pub fn copied_in(items: &[u8], part: &[u8], at: usize) -> Vec<u8> {
    let mut held = items.to_vec();
    held[at..at + part.len()].copy_from_slice(part);
    held[..at].fill(1);
    held[at..].swap(0, 1);
    held[1..][0] = 8;
    for item in held[1..3].iter_mut() {
        *item /= 2;
    }
    held
}

pub fn moved_names(names: &[String], ends: &[String], scope: &str) -> Vec<String> {
    names
        .iter()
        .flat_map(|name| {
            ends.iter()
                .filter(move |end| *end != name)
                .map(move |end| format!("{scope}{name}.{end}"))
        })
        .collect()
}
