use faun_syntax::lex::{Kind, Token};

// A letter names a binding. Every other token has a literal spelling.
pub(super) fn clause<const N: usize>(
    source: &str,
    body: &[Token],
    pattern: &[(Kind, u8)],
    literal: impl Fn(usize, &str, &[&str]) -> bool,
) -> bool {
    let mut names = [""; N];
    body.len() == pattern.len()
        && body.iter().enumerate().all(|(i, t)| {
            let (kind, slot) = pattern[i];
            if t.kind != kind {
                return false;
            }
            let word = t.text(source);
            if slot == 0 {
                return literal(i, word, &names);
            }
            let index = usize::from(slot - 1);
            if names[index].is_empty() && !names.contains(&word) {
                names[index] = word;
            }
            names[index] == word
        })
}
