//! The colours of quoted code. None of them is bold or red, because the marks
//! under the code are.

use super::Paint;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Class {
    Keyword,
    Type,
    Effect,
    Number,
    String,
    Comment,
}

/// A function that splits code into pieces, in order, with the class of each.
/// It is passed in because the lexer is in a crate that depends on this one.
pub type Highlight = fn(&str) -> Vec<(Option<Class>, &str)>;

/// Returns `kept` characters of `code` after the first `skipped`. The colours
/// are those of the whole code, so a string that is cut in half is still
/// coloured as a string.
#[must_use]
pub fn painted(code: &str, mut skipped: usize, mut kept: usize, paint: Paint) -> String {
    let Paint::Ansi(highlight) = paint else {
        return code.chars().skip(skipped).take(kept).collect();
    };
    let mut shown = String::new();
    for (class, piece) in highlight(code) {
        let text: String = piece.chars().skip(skipped).take(kept).collect();
        skipped = skipped.saturating_sub(piece.chars().count());
        kept -= text.chars().count();
        match class {
            Some(class) if !text.is_empty() => shown.push_str(&paint.with(class.style(), text)),
            _ => shown.push_str(&text),
        }
    }
    shown
}

impl Class {
    const fn style(self) -> &'static str {
        match self {
            Self::Keyword => "35",
            Self::Type | Self::Effect => "34",
            Self::Number => "33",
            Self::String => "32",
            Self::Comment => "90",
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn words(code: &str) -> Vec<(Option<Class>, &str)> {
        let (keyword, rest) = code.split_at(2);
        vec![(Some(Class::Keyword), keyword), (None, rest)]
    }

    #[test]
    fn a_cut_line_keeps_the_colours_of_the_whole() {
        let painted = |skipped, kept| painted("if x > 2", skipped, kept, Paint::Ansi(words));
        assert_eq!(painted(0, 8), "\x1b[35mif\x1b[0m x > 2");
        assert_eq!(painted(1, 3), "\x1b[35mf\x1b[0m x");
        assert_eq!(painted(3, 1), "x");
    }
}
