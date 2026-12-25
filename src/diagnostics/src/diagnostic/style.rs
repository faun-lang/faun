//! Checks the rules of `docs/diagnostics.md` that code can check, such as the
//! length of a message. A debug build panics when a message breaks one.

/// The most characters of a message, without its code.
pub(super) const MESSAGE: usize = 80;
/// The most characters of a label, a note or a help, without its code.
pub(super) const DETAIL: usize = 120;

/// Words and phrases that no message may contain.
const UNUSED_WORDS: [&str; 24] = [
    "answers",
    "asks",
    "closure",
    "consume",
    "consumes",
    "expects",
    "goes on",
    "hands",
    "holds",
    "illegal",
    "invalid",
    "is not allowed",
    "must",
    "numeral",
    "parted",
    "receiver",
    "refused",
    "requires",
    "takes apart",
    "unify",
    "uses up",
    "wanted",
    "wants",
    "works out",
];

pub(super) fn checked(text: impl Into<String>, longest: usize) -> String {
    let text = text.into();
    if cfg!(debug_assertions)
        && let Some(rule) = broken_rule(&text, longest)
    {
        panic!("a message {rule}, against docs/diagnostics.md: {text}");
    }
    text
}

fn broken_rule(sentence: &str, longest: usize) -> Option<String> {
    let prose = prose(sentence);
    let words: Vec<&str> = prose
        .split(|character: char| !character.is_alphabetic())
        .filter(|word| !word.is_empty())
        .collect();
    let words = format!(" {} ", words.join(" "));
    let has = |phrase: &str| words.contains(&format!(" {phrase} "));
    if sentence.starts_with(char::is_uppercase) {
        Some("starts with a capital".to_owned())
    } else if sentence.ends_with('.') {
        Some("ends with a full stop".to_owned())
    } else if prose.replace('`', "").chars().count() > longest {
        Some(format!("has more than {longest} characters"))
    } else if !sentence.starts_with("did you mean `")
        && ["I", "we", "us", "our", "you", "your"].into_iter().any(has)
    {
        Some("is not in the third person".to_owned())
    } else {
        let word = UNUSED_WORDS.into_iter().find(|word| has(word))?;
        Some(format!("says \"{word}\""))
    }
}

/// Returns the sentence without the code in backticks, and without anything
/// after a colon. The text after a colon is a program or the operating system's
/// words.
fn prose(sentence: &str) -> String {
    let mut prose = String::new();
    for part in sentence.split('`').step_by(2) {
        if let Some((before, _)) = part.split_once(": ").or_else(|| part.split_once(":\n")) {
            prose.push_str(before);
            break;
        }
        prose.push_str(part);
        prose.push('`');
    }
    prose
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn finds_a_broken_rule() {
        let broken = |sentence| broken_rule(sentence, MESSAGE);
        assert_eq!(broken("`Wants` takes 1 argument, but 2 were given"), None);
        assert_eq!(broken("cannot read `a.fn`: Access denied by you."), {
            Some("ends with a full stop".to_owned())
        });
        assert_eq!(broken("cannot read `a.fn`: refused by you"), None);
        assert_eq!(broken("did you mean `x`?"), None);
        for sentence in [
            "Unknown name",
            "this name is unknown.",
            "you cannot call this",
            "`f` wants 2 arguments",
            "`f` has a very long sentence after it that says a great deal more than its reader needs to know",
        ] {
            assert!(broken(sentence).is_some(), "{sentence}");
        }
    }
}
