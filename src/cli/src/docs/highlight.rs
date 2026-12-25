//! Writes Faun source as HTML. The compiler's own lexer decides the colours,
//! and each documented type links to its page.

use std::fmt::Write;

use faun_frontend::highlight::{self, Class};

use super::Links;

/// Returns `code` as HTML. `root` is the path from the page to the site's root,
/// such as `../`.
pub(crate) fn highlight(code: &str, links: &Links, root: &str) -> String {
    let mut html = String::new();
    for (class, text) in highlight::highlight(code) {
        match (class, links.get(text)) {
            (Some(Class::Type), Some(href)) => {
                let _ = write!(html, r#"<a class="type" href="{root}{href}">{text}</a>"#);
            }
            (Some(class), _) => {
                let class = name(class);
                let _ = write!(html, r#"<span class="{class}">{}</span>"#, escape(text));
            }
            // A browser may break a line after the hyphen in `->`. The style
            // sheet keeps the `arrow` class on one line.
            (None, _) => {
                let arrow = r#"<span class="arrow">-&gt;</span>"#;
                html.push_str(&escape(text).replace("-&gt;", arrow));
            }
        }
    }
    html
}

const fn name(class: Class) -> &'static str {
    match class {
        Class::Keyword => "keyword",
        Class::Type => "type",
        Class::Effect => "effect",
        Class::Number => "number",
        Class::String => "string",
        Class::Comment => "comment",
    }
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn colours_tokens_and_links_documented_types() {
        let links = Links::from([("List".to_owned(), "List.html".to_owned())]);
        assert_eq!(
            highlight("size : List(a) -> Nat # count", &links, "../"),
            "size : <a class=\"type\" href=\"../List.html\">List</a>(a) \
             <span class=\"arrow\">-&gt;</span> \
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
