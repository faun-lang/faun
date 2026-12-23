//! The pages, the search index and the files they share.

use std::fmt::Write;

use super::definitions::{Definition, Origin};
use super::highlight::{escape, highlight};
use super::{Links, Page, PageKind};

/// The files every page shares, each by its path from the site's root.
pub(crate) const SHARED: [(&str, &[u8]); 8] = [
    ("style.css", include_bytes!("style.css")),
    ("theme.js", include_bytes!("theme.js")),
    ("search.js", include_bytes!("search.js")),
    ("menu.js", include_bytes!("menu.js")),
    ("favicon.svg", include_bytes!("favicon.svg")),
    (
        "fonts/iAWriterMonoS-Regular.woff2",
        include_bytes!("fonts/iAWriterMonoS-Regular.woff2"),
    ),
    (
        "fonts/iAWriterMonoS-Bold.woff2",
        include_bytes!("fonts/iAWriterMonoS-Bold.woff2"),
    ),
    ("fonts/LICENSE.md", include_bytes!("fonts/LICENSE.md")),
];

/// What every page shares: the package's name, the pages, what links to
/// each name, and the site the header leads back to, if any.
pub(crate) struct Site<'a> {
    package: &'a str,
    home: Option<&'a str>,
    pages: &'a [Page],
    links: Links,
}

impl<'a> Site<'a> {
    pub(crate) fn new(package: &'a str, pages: &'a [Page], home: Option<&'a str>) -> Self {
        let mut links = Links::new();
        for page in pages {
            let prefix = qualified_prefix(page);
            if page.kind == PageKind::Type {
                links.insert(page.title.clone(), page.path.clone());
            }
            for definition in &page.definitions {
                let href = format!("{}#{}", page.path, definition.name);
                links.insert(format!("{prefix}{}", definition.name), href);
            }
        }
        Self {
            package,
            home,
            pages,
            links,
        }
    }

    pub(crate) fn render(&self, page: &Page) -> String {
        let root = "../".repeat(page.path.matches('/').count());
        let main = self.main(page, &root);
        format!(
            include_str!("page.html"),
            title = escape(&page.title),
            package = escape(self.package),
            home = self.home.map_or_else(String::new, |url| {
                // Shown as its address, without the scheme or a final slash.
                let shown = url.split_once("://").map_or(url, |(_, rest)| rest);
                format!(
                    r#"<a class="home" href="{}">{}</a>"#,
                    escape(url),
                    escape(shown.trim_end_matches('/'))
                )
            }),
            root = root,
            navigation = self.navigation(page, &root),
            main = main,
        )
    }

    /// `const searchIndex`, a list of `[name, path, signature]`.
    pub(crate) fn search_index(&self) -> String {
        let mut entries = Vec::new();
        for page in self.pages {
            let prefix = qualified_prefix(page);
            if page.kind == PageKind::Type || page.path != "index.html" {
                let shown = page.declaration.as_deref().unwrap_or("module");
                entries.push([page.title.clone(), page.path.clone(), search_text(shown)]);
            }
            for definition in &page.definitions {
                entries.push([
                    format!("{prefix}{}", definition.name),
                    format!("{}#{}", page.path, definition.name),
                    signature_type(definition),
                ]);
            }
        }
        let rows: Vec<String> = entries
            .iter()
            .map(|row| {
                let fields: Vec<String> = row.iter().map(|field| json_string(field)).collect();
                format!("[{}]", fields.join(","))
            })
            .collect();
        format!("const searchIndex = [\n{}\n];\n", rows.join(",\n"))
    }

    fn navigation(&self, page: &Page, root: &str) -> String {
        let mut html = String::new();
        if !page.definitions.is_empty() {
            let _ = write!(html, "<h2>{}</h2><ul>", escape(&page.title));
            for definition in &page.definitions {
                let name = escape(&definition.name);
                let _ = write!(html, r##"<li><a href="#{name}">{name}</a></li>"##);
            }
            html.push_str("</ul>");
        }
        if self.pages.len() == 1 {
            return html;
        }
        html.push_str("<h2>Contents</h2><ul>");
        for other in self.pages {
            let current = if other.path == page.path {
                r#" aria-current="page""#
            } else {
                ""
            };
            let _ = write!(
                html,
                r#"<li><a href="{root}{}"{current}>{}</a></li>"#,
                other.path,
                escape(&self.title_of(other))
            );
        }
        html.push_str("</ul>");
        html
    }

    fn main(&self, page: &Page, root: &str) -> String {
        let kind = match page.kind {
            PageKind::Module => "module",
            PageKind::Type => "type",
        };
        let mut html = format!(
            "<h1>{} <small>{kind}</small></h1>",
            escape(&self.title_of(page))
        );
        if let Some(declaration) = &page.declaration {
            let _ = write!(
                html,
                r#"<pre class="declaration"><code>{}</code></pre>"#,
                highlight(declaration, &self.links, root)
            );
        }
        html.push_str(&self.prose(&page.comment, root, &qualified_prefix(page), &[]));
        self.children(page, root, &mut html);
        if !page.definitions.is_empty() {
            let heading = match page.kind {
                PageKind::Module => "Functions",
                PageKind::Type => "Methods",
            };
            let _ = write!(html, "<h2>{heading}</h2>");
        }
        for definition in &page.definitions {
            html.push_str(&self.definition(definition, root, &qualified_prefix(page)));
        }
        html
    }

    fn children(&self, page: &Page, root: &str, html: &mut String) {
        for (kind, heading) in [(PageKind::Type, "Types"), (PageKind::Module, "Modules")] {
            let children: Vec<_> = page.children.iter().filter(|c| c.kind == kind).collect();
            if children.is_empty() {
                continue;
            }
            let _ = write!(html, r#"<h2>{heading}</h2><dl class="children">"#);
            for child in children {
                let _ = write!(
                    html,
                    r#"<dt><a href="{root}{}">{}</a></dt><dd>{}</dd>"#,
                    child.path,
                    escape(&child.name),
                    self.prose(&child.summary, root, "", &[])
                );
            }
            html.push_str("</dl>");
        }
    }

    /// A definition: the comment's first paragraph, the signature with the way
    /// to its source, the rest of the comment, then the examples, as the
    /// source orders them.
    fn definition(&self, definition: &Definition, root: &str, prefix: &str) -> String {
        let name = escape(&definition.name);
        let (summary, detail) = definition
            .comment
            .split_once("\n\n")
            .unwrap_or((&definition.comment, ""));
        let mut html = format!(r#"<section class="definition" id="{name}">"#);
        html.push_str(&self.prose(summary, root, prefix, &definition.parameters));
        let _ = write!(
            html,
            r#"<div class="head">{}{}</div>"#,
            self.signature(definition, root),
            self.source(definition, root)
        );
        if !detail.trim().is_empty() {
            html.push_str(&self.prose(detail, root, prefix, &definition.parameters));
        }
        if !definition.examples.is_empty() {
            let _ = write!(
                html,
                r#"<pre class="examples"><code>{}</code></pre>"#,
                highlight(&definition.examples.join("\n"), &self.links, root)
            );
        }
        html.push_str("</section>");
        html
    }

    /// The signature, its name a link to this definition.
    fn signature(&self, definition: &Definition, root: &str) -> String {
        let signature = definition.signature.as_deref().unwrap_or(&definition.name);
        let end = signature.find([' ', ':']).unwrap_or(signature.len());
        let (name, ty) = signature.split_at(end);
        format!(
            r##"<pre class="signature"><code><a class="name" href="#{}">{}</a>{}</code></pre>"##,
            escape(&definition.name),
            highlight(name, &self.links, root),
            highlight(ty, &self.links, root)
        )
    }

    /// The way to the source: a link to its lines online or, where they have
    /// no address, the source itself, folded under the same `file.fn:12`.
    fn source(&self, definition: &Definition, root: &str) -> String {
        let Origin { file, link } = &definition.origin;
        let place = escape(&format!("{file}:{}", definition.lines.first));
        link.as_ref().map_or_else(
            || {
                format!(
                    r#"<details class="source"><summary title="Source">{place}</summary><pre tabindex="0"><code>{}</code></pre></details>"#,
                    highlight(&definition.source, &self.links, root)
                )
            },
            |link| {
                format!(
                    r#"<a class="source" href="{}" title="Source">{place}</a>"#,
                    escape(link)
                )
            },
        )
    }

    /// A comment as paragraphs and lists, with its code spans linked. On a
    /// type's page, `prefix` names the type, so a bare name finds a method.
    fn prose(&self, comment: &str, root: &str, prefix: &str, parameters: &[String]) -> String {
        if comment.trim().is_empty() {
            return String::new();
        }
        let mut html = String::from(r#"<div class="prose">"#);
        for block in comment
            .split("\n\n")
            .filter(|block| !block.trim().is_empty())
        {
            if block.trim_start().starts_with("- ") {
                html.push_str("<ul>");
                for item in block.trim_start()[2..].split("\n- ") {
                    let _ = write!(
                        html,
                        "<li>{}</li>",
                        self.inline(item, root, prefix, parameters)
                    );
                }
                html.push_str("</ul>");
            } else {
                let _ = write!(
                    html,
                    "<p>{}</p>",
                    self.inline(block, root, prefix, parameters)
                );
            }
        }
        html.push_str("</div>");
        html
    }

    fn inline(&self, text: &str, root: &str, prefix: &str, parameters: &[String]) -> String {
        let mut html = String::new();
        for (at, piece) in text.split('`').enumerate() {
            if at % 2 == 0 {
                html.push_str(&escape(piece));
            } else if !parameters.iter().any(|name| name == piece)
                && let Some(href) = self
                    .links
                    .get(&format!("{prefix}{piece}"))
                    .or_else(|| self.links.get(piece))
            {
                let _ = write!(
                    html,
                    r#"<a href="{root}{href}"><code>{}</code></a>"#,
                    escape(piece)
                );
            } else {
                let _ = write!(html, "<code>{}</code>", escape(piece));
            }
        }
        html
    }

    fn title_of(&self, page: &Page) -> String {
        if page.path == "index.html" {
            self.package.to_owned()
        } else {
            page.title.clone()
        }
    }
}

/// How a definition on `page` is named from outside it: `List.` for a method.
fn qualified_prefix(page: &Page) -> String {
    match page.kind {
        PageKind::Type => format!("{}.", page.title),
        PageKind::Module => String::new(),
    }
}

/// A signature without the name before it, which the result already shows.
fn signature_type(definition: &Definition) -> String {
    let signature = definition.signature.as_deref().unwrap_or("");
    let written = signature.split_once(" : ").map_or(signature, |(_, ty)| ty);
    search_text(written)
}

fn search_text(text: &str) -> String {
    text.lines().map(str::trim).collect::<Vec<_>>().join(" ")
}

fn json_string(text: &str) -> String {
    let mut json = String::from('"');
    for character in text.chars() {
        match character {
            '"' => json.push_str("\\\""),
            '\\' => json.push_str("\\\\"),
            // Kept out so that the index cannot close its script element.
            '<' => json.push_str("\\u003c"),
            character if character.is_control() => {
                let _ = write!(json, "\\u{:04x}", u32::from(character));
            }
            character => json.push(character),
        }
    }
    json.push('"');
    json
}
