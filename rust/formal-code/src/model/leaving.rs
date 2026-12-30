//! A loop that can end the function, in a function that calls itself.
//!
//! Lean cannot follow a call after a `return` inside a loop that also changes a variable. So the
//! loop keeps the answer in a variable and stops, and the function returns after the loop.

type Line = (usize, String);

fn is_loop(line: &str) -> bool {
    line.starts_with("for ") && line.ends_with(" do")
}

/// Where the block that starts at `at` ends.
fn end_of(lines: &[Line], at: usize) -> usize {
    let deeper = lines[at + 1..].iter();
    at + 1 + deeper.take_while(|(depth, _)| *depth > lines[at].0).count()
}

/// The lines of the loop, which puts each answer in `left` and stops.
pub(super) fn stopping(lines: &[Line], left: &str, found: &mut Vec<Line>) {
    let mut at = 0;
    while let Some((depth, line)) = lines.get(at) {
        if at > 0 && is_loop(line) {
            let end = end_of(lines, at);
            let inner = &lines[at..end];
            stopping(inner, left, found);
            if inner.iter().any(|(_, line)| line.starts_with("return ")) {
                found.push((*depth, format!("if (Option.isSome {left}) then")));
                found.push((depth + 1, "break".to_string()));
            }
            at = end;
            continue;
        }
        if line.contains(":= fun ") && line.ends_with(" do") {
            let end = end_of(lines, at);
            found.extend(lines[at..end].iter().cloned());
            at = end;
            continue;
        }
        if let Some(answer) = line.strip_prefix("return ") {
            found.push((*depth, format!("{left} := some ({answer})")));
            found.push((*depth, "break".to_string()));
        } else {
            found.push((*depth, line.clone()));
        }
        at += 1;
    }
}

/// The body `lines` of the function `name`, whose answer has the type `result`.
pub(super) fn returns_after_loops(lines: &[Line], name: &str, result: &str) -> Vec<Line> {
    let call = format!("{name} (");
    let mut found = Vec::new();
    let mut at = 0;
    let mut count = 0;
    while let Some((depth, line)) = lines.get(at) {
        let end = end_of(lines, at);
        let returns = |line: &str| line.starts_with("return ");
        let again = || lines[end..].iter().any(|(_, line)| line.contains(&call));
        if !is_loop(line) || !lines[at..end].iter().any(|(_, line)| returns(line)) || !again() {
            found.push((*depth, line.clone()));
            at += 1;
            continue;
        }
        count += 1;
        let left = format!("left'{count}");
        found.push((
            *depth,
            format!("let mut {left} : Option ({result}) := none"),
        ));
        stopping(&lines[at..end], &left, &mut found);
        found.push((*depth, format!("if (Option.isSome {left}) then")));
        found.push((depth + 1, format!("return (Option.getD {left} default)")));
        at = end;
    }
    found
}

#[cfg(test)]
mod tests {
    use super::returns_after_loops;

    fn lines(text: &str) -> Vec<(usize, String)> {
        let lines = text.lines().map(|line| {
            let inner = line.trim_start();
            ((line.len() - inner.len()) / 2, inner.to_string())
        });
        lines.collect()
    }

    #[test]
    fn a_loop_before_a_call_to_itself_keeps_its_answer() {
        let before =
            "for a in x do\n  for b in x do\n    return b\n  w := a\nlet r ← f (w)\nreturn r";
        let after = "let mut left'1 : Option (Int) := none\nfor a in x do\n  for b in x do\n    left'1 := some (b)\n    break\n  if (Option.isSome left'1) then\n    break\n  w := a\nif (Option.isSome left'1) then\n  return (Option.getD left'1 default)\nlet r ← f (w)\nreturn r";
        assert_eq!(
            returns_after_loops(&lines(before), "f", "Int"),
            lines(after)
        );
    }

    #[test]
    fn a_loop_with_no_call_after_it_stays() {
        for text in [
            "for a in x do\n  let r ← f (a)\n  return r\nreturn 1",
            "for a in x do\n  w := a\nlet r ← f (w)\nreturn r",
        ] {
            assert_eq!(returns_after_loops(&lines(text), "f", "Int"), lines(text));
        }
    }
}
