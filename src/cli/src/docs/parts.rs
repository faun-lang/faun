//! The parts that a comment and a declaration are shown in, and compared by
//! where targets differ.

/// The paragraphs and lists of a comment, which blank lines separate.
pub(crate) fn blocks(comment: &str) -> Vec<String> {
    comment
        .split("\n\n")
        .filter(|block| !block.trim().is_empty())
        .map(str::to_owned)
        .collect()
}

fn joined(lines: &mut Vec<&str>) -> Option<String> {
    let text = lines.join("\n");
    lines.clear();
    (!text.trim().is_empty()).then_some(text)
}

/// What opens a declaration, each field or constructor on lines of its own,
/// with the comments above it, and what closes the declaration.
pub(crate) fn members(declaration: &str) -> Vec<String> {
    let lines: Vec<&str> = declaration.lines().collect();
    let [first, inside @ .., last] = lines.as_slice() else {
        return vec![declaration.to_owned()];
    };
    let mut members = vec![(*first).to_owned()];
    let mut open = Vec::new();
    let mut depth = 0_i32;
    for line in inside {
        open.push(*line);
        let (code, _) = line.split_once('#').unwrap_or((line, ""));
        for character in code.chars() {
            match character {
                '(' | '[' | '{' => depth += 1,
                ')' | ']' | '}' => depth -= 1,
                _ => {}
            }
        }
        if depth == 0 && !code.trim().is_empty() {
            members.extend(joined(&mut open));
        }
    }
    members.extend(joined(&mut open));
    members.push((*last).to_owned());
    members
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_member_has_the_comments_above_it() {
        assert_eq!(
            members("Row : {\n  # The first (1).\n  a: Nat,\n  b: (\n    Nat,\n  ),\n}"),
            [
                "Row : {",
                "  # The first (1).\n  a: Nat,",
                "  b: (\n    Nat,\n  ),",
                "}"
            ]
        );
        assert_eq!(members("Kind = [A, B]"), ["Kind = [A, B]"]);
    }
}
