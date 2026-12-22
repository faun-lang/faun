//! Faun source as HTML, coloured by the compiler's own lexer, with each
//! documented type linked to its page.

use std::fmt::Write;

use faun_frontend::lex::{self, Kind};

use super::Links;

/// `code` as HTML spans. `root` leads from the page to the site's root.
pub(crate) fn highlight(code: &str, links: &Links, root: &str) -> String {
    let Ok(tokens) = lex::lex(code) else {
        return escape(code);
    };
    let mut html = String::new();
    let mut at = 0;
    for token in tokens {
        let (start, end) = (offset(token.start), offset(token.end));
        if start < at || start == end {
            continue;
        }
        html.push_str(&gap(&code[at..start]));
        let text = &code[start..end];
        match (class(token.kind), links.get(text)) {
            (Some("type"), Some(href)) => {
                let _ = write!(html, r#"<a class="type" href="{root}{href}">{text}</a>"#);
            }
            (Some(class), _) => {
                let _ = write!(html, r#"<span class="{class}">{}</span>"#, escape(text));
            }
            (None, _) => html.push_str(&escape(text)),
        }
        at = end;
    }
    html.push_str(&gap(&code[at..]));
    html
}

/// Escapes text for an HTML element or a quoted attribute.
pub(crate) fn escape(text: &str) -> String {
    let mut escaped = String::with_capacity(text.len());
    for character in text.chars() {
        match character {
            '&' => escaped.push_str("&amp;"),
            '<' => escaped.push_str("&lt;"),
            '>' => escaped.push_str("&gt;"),
            '"' => escaped.push_str("&quot;"),
            _ => escaped.push(character),
        }
    }
    escaped
}

/// Space between tokens, where a comment runs from `#` to the line's end.
fn gap(text: &str) -> String {
    let mut html = String::new();
    let mut rest = text;
    while let Some(hash) = rest.find('#') {
        let end = rest[hash..]
            .find('\n')
            .map_or(rest.len(), |length| hash + length);
        let _ = write!(
            html,
            r#"{}<span class="comment">{}</span>"#,
            escape(&rest[..hash]),
            escape(&rest[hash..end])
        );
        rest = &rest[end..];
    }
    html.push_str(&escape(rest));
    html
}

const fn class(kind: Kind) -> Option<&'static str> {
    match kind {
        Kind::KwIf
        | Kind::KwThen
        | Kind::KwElse
        | Kind::KwIs
        | Kind::KwReturn
        | Kind::KwPackage
        | Kind::KwImport
        | Kind::KwExport
        | Kind::KwWhere
        | Kind::KwExpect => Some("keyword"),
        Kind::TypeIdent => Some("type"),
        Kind::EffectIdent => Some("effect"),
        Kind::Number | Kind::Decimal => Some("number"),
        Kind::Char | Kind::StrStart | Kind::StrText | Kind::StrEnd => Some("string"),
        _ => None,
    }
}

fn offset(at: u32) -> usize {
    usize::try_from(at).expect("u32 fits usize")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn colours_tokens_and_links_documented_types() {
        let links = Links::from([("List".to_owned(), "List.html".to_owned())]);
        assert_eq!(
            highlight("size : List(a) -> Nat # count", &links, "../"),
            "size : <a class=\"type\" href=\"../List.html\">List</a>(a) -&gt; \
             <span class=\"type\">Nat</span> <span class=\"comment\"># count</span>"
        );
    }

    #[test]
    fn escapes_strings() {
        assert_eq!(
            highlight(r#"expect "<b>" == x"#, &Links::new(), ""),
            "<span class=\"keyword\">expect</span> <span class=\"string\">&quot;</span>\
             <span class=\"string\">&lt;b&gt;</span><span class=\"string\">&quot;</span> == x"
        );
    }
}
