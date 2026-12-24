//! The pages, the search index and the files they share.

use std::fmt::Write;

use super::definitions::{Definition, Origin};
use super::highlight::{escape, highlight};
use super::{Links, PackageName, Page, PageKind};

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
    package: PackageName<'a>,
    home: Option<&'a str>,
    pages: &'a [Page],
    links: Links,
}

impl<'a> Site<'a> {
    pub(crate) fn new(package: PackageName<'a>, pages: &'a [Page], home: Option<&'a str>) -> Self {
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
        let title = if page.path == "index.html" {
            self.package.title.to_owned()
        } else {
            format!("{} · {}", page.title, self.package.title)
        };
        format!(
            include_str!("page.html"),
            title = escape(&title),
            package = escape(self.package.title),
            searched = escape(self.package.in_sentence),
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

    /// The package's pages, then what this one defines. Both lists are open in
    /// the page as written, and `menu.js` folds the first where the two share a
    /// column.
    fn navigation(&self, page: &Page, root: &str) -> String {
        let mut html = String::new();
        if self.pages.len() > 1 {
            self.list_pages(page, root, &mut html);
        }
        if !page.definitions.is_empty() {
            self.list_definitions(page, &mut html);
        }
        html
    }

    /// The package's pages. What a module holds is listed only on its own.
    fn list_pages(&self, page: &Page, root: &str, html: &mut String) {
        let _ = write!(
            html,
            r#"<details class="pages" open><summary>All of {}</summary><ul>"#,
            escape(self.package.in_sentence)
        );
        for other in self.pages {
            let module = module_directory(other);
            if !page.path.starts_with(module) {
                continue;
            }
            let within = if module.is_empty() {
                ""
            } else {
                r#" class="within""#
            };
            let current = if other.path == page.path {
                r#" aria-current="page""#
            } else {
                ""
            };
            let _ = write!(
                html,
                r#"<li{within}><a href="{root}{}"{current}>{}</a></li>"#,
                other.path,
                escape(&self.title_of(other))
            );
        }
        html.push_str("</ul></details>");
    }

    fn list_definitions(&self, page: &Page, html: &mut String) {
        let title = escape(&self.title_of(page));
        let _ = write!(html, r#"<div class="here"><h2>{title}</h2>"#);
        for (kind, definitions) in by_kind(page) {
            let (heading, class) = (kind.heading(), kind.class());
            let _ = write!(html, r#"<h3>{heading}</h3><ul class="{class}">"#);
            for definition in definitions {
                let name = escape(&definition.name);
                let _ = write!(html, r##"<li><a href="#{name}">{name}</a></li>"##);
            }
            html.push_str("</ul>");
        }
        html.push_str("</div>");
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
        for (kind, definitions) in by_kind(page) {
            let _ = write!(html, "<h2>{}</h2>", kind.heading());
            for definition in definitions {
                html.push_str(&self.definition(definition, root, &qualified_prefix(page)));
            }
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

    /// A definition: the signature with the way to its source, the comment,
    /// then the examples.
    fn definition(&self, definition: &Definition, root: &str, prefix: &str) -> String {
        let mut html = format!(
            r#"<section class="definition" id="{}"><div class="head">{}{}</div>"#,
            escape(&definition.name),
            self.signature(definition, root),
            self.source(definition, root)
        );
        html.push_str(&self.prose(&definition.comment, root, prefix, &definition.parameters));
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
            self.package.title.to_owned()
        } else {
            page.title.clone()
        }
    }
}

/// The directory of the module that lists `page`: `host/` for `host/Reader.html`,
/// and the root for `host/index.html`.
fn module_directory(page: &Page) -> &str {
    let own = page.path.strip_suffix("index.html").unwrap_or(&page.path);
    let own = own.strip_suffix('/').unwrap_or(own);
    own.rfind('/').map_or("", |slash| &own[..=slash])
}

/// How a definition on `page` is named from outside it: `List.` for a method.
fn qualified_prefix(page: &Page) -> String {
    match page.kind {
        PageKind::Type => format!("{}.", page.title),
        PageKind::Module => String::new(),
    }
}

/// How a definition is used: by its name, by a call, or by a call on a value of
/// the page's type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DefinitionKind {
    Constant,
    Function,
    Method,
}

impl DefinitionKind {
    const ALL: [Self; 3] = [Self::Constant, Self::Function, Self::Method];

    /// The kind that a type as a signature writes it gives a definition on the
    /// page of the type `owner`, or on a module's page.
    fn of_type(ty: &str, owner: Option<&str>) -> Self {
        let arrow = |rest: &str| rest.starts_with("->") || rest.starts_with("=>");
        let ty =
            &ty[..outside_brackets(ty, |rest| rest.starts_with(" where ")).unwrap_or(ty.len())];
        let Some(end) = outside_brackets(ty, arrow) else {
            return Self::Constant;
        };
        let parameters = ty[..end].trim();
        let parameters = parameters
            .strip_prefix('(')
            .and_then(|inner| inner.strip_suffix(')'))
            .unwrap_or(parameters);
        let first = outside_brackets(parameters, |rest| rest.starts_with(','))
            .map_or(parameters, |comma| &parameters[..comma]);
        let is_owner = owner
            .and_then(|owner| first.strip_prefix(owner))
            .is_some_and(|rest| rest.is_empty() || rest.starts_with('('));
        if is_owner && outside_brackets(first, arrow).is_none() {
            Self::Method
        } else {
            Self::Function
        }
    }

    const fn heading(self) -> &'static str {
        match self {
            Self::Constant => "Constants",
            Self::Function => "Functions",
            Self::Method => "Methods",
        }
    }

    const fn class(self) -> &'static str {
        match self {
            Self::Constant => "constant",
            Self::Function => "function",
            Self::Method => "method",
        }
    }
}

/// Where the rest of `text` first satisfies `found`, outside any brackets.
fn outside_brackets(text: &str, found: impl Fn(&str) -> bool) -> Option<usize> {
    let mut depth = 0_usize;
    for (at, character) in text.char_indices() {
        if depth == 0 && found(&text[at..]) {
            return Some(at);
        }
        match character {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    None
}

/// The page's definitions of each kind it has, in source order.
fn by_kind(page: &Page) -> Vec<(DefinitionKind, Vec<&Definition>)> {
    let owner = (page.kind == PageKind::Type).then_some(page.title.as_str());
    DefinitionKind::ALL
        .into_iter()
        .map(|kind| {
            let of_kind = page.definitions.iter().filter(|definition| {
                DefinitionKind::of_type(&signature_type(definition), owner) == kind
            });
            (kind, of_kind.collect::<Vec<_>>())
        })
        .filter(|(_, definitions)| !definitions.is_empty())
        .collect()
}

/// A signature without the name before it, which the result already shows.
fn signature_type(definition: &Definition) -> String {
    let signature = definition.signature.as_deref().unwrap_or("");
    let written = signature
        .split_once(" :")
        .map_or(signature, |(_, ty)| ty.trim_start());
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

#[cfg(test)]
mod tests {
    use super::DefinitionKind::{self, Constant, Function, Method};

    #[test]
    fn tells_constants_functions_and_methods_apart() {
        for (ty, kind) in [
            ("List(a)", Constant),
            ("[Nil, Cons(a, a -> b)]", Constant),
            ("a where a.zero : a & a.add : (a, a) -> a", Constant),
            ("Nat -> List(Nat)", Function),
            ("(a, List(a)) -> List(a)", Function),
            ("(List(a) -> b) -> b", Function),
            ("(List(a) -> b, a) -> b", Function),
            ("ListView(a) -> List(a)", Function),
            ("List(a) -> Nat", Method),
            ("(List(a), a -> b) -> List(b)", Method),
            ("(List(a), a => b) => {}", Method),
        ] {
            assert_eq!(DefinitionKind::of_type(ty, Some("List")), kind, "{ty}");
        }
        assert_eq!(DefinitionKind::of_type("List(a) -> Nat", None), Function);
    }
}
