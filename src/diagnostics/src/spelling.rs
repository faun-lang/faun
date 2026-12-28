//! Finds the name a misspelled one was probably meant to be.

/// The candidate closest to `name`, or `None` if none is close enough to
/// suggest.
///
/// If several are equally close, the first in alphabetical order is chosen. The
/// order of a hash map then can't change a message.
pub fn closest<'a>(name: &str, candidates: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    let written: Vec<char> = name.chars().collect();
    let lowered = name.to_lowercase();
    // A third of the name can differ, as in rustc. All one-letter names are one
    // edit apart, so at least one letter must stay the same.
    let limit = (written.len().max(3) / 3).min(written.len().saturating_sub(1));
    candidates
        .into_iter()
        .filter(|candidate| *candidate != name)
        .filter_map(|candidate| {
            if candidate.to_lowercase() == lowered {
                return Some((0, candidate));
            }
            let letters: Vec<char> = candidate.chars().collect();
            if letters.len().abs_diff(written.len()) > limit {
                return None;
            }
            let edits = edit_distance(&written, &letters);
            (edits <= limit).then_some((edits, candidate))
        })
        .min()
        .map(|(_, candidate)| candidate)
}

/// The restricted Damerau-Levenshtein distance. It counts a swap of two
/// neighbouring letters as one edit.
fn edit_distance(from: &[char], to: &[char]) -> usize {
    let mut before_previous = vec![0; to.len() + 1];
    let mut previous: Vec<usize> = (0..=to.len()).collect();
    for (row, &letter) in from.iter().enumerate() {
        let mut current = vec![row + 1; to.len() + 1];
        for (column, &other) in to.iter().enumerate() {
            let substituted = previous[column] + usize::from(letter != other);
            let removed = previous[column + 1] + 1;
            let inserted = current[column] + 1;
            let mut edits = substituted.min(removed).min(inserted);
            if row > 0 && column > 0 && letter == to[column - 1] && other == from[row - 1] {
                edits = edits.min(before_previous[column - 1] + 1);
            }
            current[column + 1] = edits;
        }
        before_previous = std::mem::replace(&mut previous, current);
    }
    previous[to.len()]
}

#[cfg(test)]
mod tests {
    use super::closest;

    #[test]
    fn suggests_only_close_names() {
        for (name, candidates, expected) in [
            (
                "display_nam",
                &["display_name", "name"][..],
                Some("display_name"),
            ),
            ("nmae", &["age", "name"], Some("name")),
            ("color", &["Color"], Some("Color")),
            ("println", &["print!", "println!"], Some("println!")),
            ("café", &["cafe"], Some("cafe")),
            ("x", &["y", "X"], Some("X")),
            ("x", &["y", "xs"], None),
            ("cat", &["dog"], None),
            ("length", &["width"], None),
            ("name", &["name"], None),
            ("", &["a"], None),
        ] {
            assert_eq!(
                closest(name, candidates.iter().copied()),
                expected,
                "{name}"
            );
        }
    }

    #[test]
    fn breaks_ties_alphabetically() {
        assert_eq!(closest("bat", ["cat", "bar"]), Some("bar"));
        assert_eq!(closest("bat", ["bar", "cat"]), Some("bar"));
    }
}
