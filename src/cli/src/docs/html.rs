//! The pages, the search index and the files they share.

use std::fmt::Write;

use super::definitions::{Definition, Origin};
use super::highlight::{escape, highlight};
use super::parts::{FENCE, blocks, members};
use super::variants::{On, Variants, runs};
use super::{Child, Links, PackageName, Page, PageKind};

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

/// The data that every page uses. `links` has the address of each name, and
/// `home` is the site that the header links to, if any.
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
            for definition in page.definitions.iter().map(Variants::first) {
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
                // Shows the address without its scheme and final slash.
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
                let shown = page.declaration.as_ref();
                let shown = shown.map_or("module", |declaration| declaration.first());
                entries.push([page.title.clone(), page.path.clone(), search_text(shown)]);
            }
            for definition in page.definitions.iter().map(Variants::first) {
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

    /// Writes the links beside a page: the package's pages, then the page's own
    /// definitions. Both lists are open in the HTML. If a narrow screen puts
    /// them in one column, `menu.js` folds the first.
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

    /// Writes links to the package's pages. What a module contains is listed
    /// only on the pages of that module.
    fn list_pages(&self, page: &Page, root: &str, html: &mut String) {
        let _ = write!(
            html,
            r#"<details class="pages" open><summary>All of {}</summary>"#,
            escape(self.package.in_sentence)
        );
        let index = &self.pages[0];
        for (heading, children) in under_headings(index) {
            if let Some(heading) = heading {
                let _ = write!(html, "<h3>{}</h3>", escape(heading));
            }
            html.push_str("<ul>");
            if heading.is_none() {
                list_page(page, &index.path, self.package.title, root, html);
            }
            for child in children {
                self.list_child(page, child, root, html);
            }
            html.push_str("</ul>");
        }
        html.push_str("</details>");
    }

    /// Writes the link to `child`. If `page` is in that module, also writes
    /// links to what the module contains.
    fn list_child(&self, page: &Page, child: &Child, root: &str, html: &mut String) {
        list_page(page, &child.path, &child.name, root, html);
        let directory = child.path.strip_suffix("index.html");
        if directory.is_some_and(|directory| page.path.starts_with(directory)) {
            let module = self.pages.iter().find(|other| other.path == child.path);
            for child in module.iter().flat_map(|module| &module.children) {
                self.list_child(page, child, root, html);
            }
        }
    }

    fn list_definitions(&self, page: &Page, html: &mut String) {
        let title = escape(&self.title_of(page));
        let _ = write!(html, r#"<div class="here"><h2>{title}</h2>"#);
        for (kind, definitions) in by_kind(page) {
            let (heading, class) = (kind.heading(), kind.class());
            let _ = write!(html, r#"<h3>{heading}</h3><ul class="{class}">"#);
            for definition in definitions {
                let name = escape(&definition.first().name);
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
        let targets = page.comment.targets();
        let mut html = format!(
            "<h1>{} <small>{kind}</small></h1>{}",
            escape(&self.title_of(page)),
            self.tag(&targets, &[])
        );
        if let Some(declaration) = &page.declaration {
            html.push_str(&self.declaration(declaration, root));
        }
        html.push_str(&self.prose(&page.comment, root, &qualified_prefix(page), &[]));
        self.children(page, root, &mut html);
        for (kind, definitions) in by_kind(page) {
            let _ = write!(html, "<h2>{}</h2>", kind.heading());
            for definition in definitions {
                html.push_str(&self.definition(
                    definition,
                    &targets,
                    root,
                    &qualified_prefix(page),
                ));
            }
        }
        html
    }

    /// Returns a label with the names of `targets`. It's empty if they equal
    /// `whole`, the targets of the surrounding part, or if the package is
    /// documented for only one target.
    fn tag(&self, targets: &[&str], whole: &[&str]) -> String {
        let is_told = targets != whole && self.pages[0].comment.targets().len() > 1;
        if !is_told {
            return String::new();
        }
        let names = escape(&targets.join(" · "));
        format!(r#"<span class="targets">{names}</span>"#)
    }

    /// Marks `html` as being on only some targets, by wrapping it in an
    /// `element` with a label. If `targets` equals `whole`, returns `html`
    /// unchanged.
    fn only(&self, element: &str, targets: &[&str], whole: &[&str], html: &str) -> String {
        let tag = self.tag(targets, whole);
        if tag.is_empty() {
            return html.to_owned();
        }
        format!(r#"<{element} class="only">{tag}{html}</{element}>"#)
    }

    /// Writes a declaration, and marks the fields or constructors that only
    /// some targets have. If the first or last lines differ, it writes each
    /// variant whole.
    fn declaration(&self, declaration: &Variants<String>, root: &str) -> String {
        let targets = declaration.targets();
        let mut parts = declaration.parts(|text| members(text));
        let is_everywhere =
            |part: Option<&On<String>>| part.is_some_and(|part| part.targets == targets);
        if !is_everywhere(parts.first()) || !is_everywhere(parts.last()) {
            parts = declaration.parts(|text| vec![text.clone()]);
        }
        let mut html = String::new();
        for On { targets: on, value } in runs(parts) {
            let lines: String = value.iter().flat_map(|member| [member, "\n"]).collect();
            let code = highlight(&lines, &self.links, root);
            html.push_str(&self.only("span", &on, &targets, &code));
        }
        format!(
            r#"<pre class="declaration"><code>{}</code></pre>"#,
            html.trim_end_matches('\n')
        )
    }

    fn children(&self, page: &Page, root: &str, html: &mut String) {
        let of_kind = |kind| {
            let children = page.children.iter();
            children
                .filter(|child| child.heading.is_none() && child.kind == kind)
                .collect()
        };
        let mut lists = vec![
            ("Types", of_kind(PageKind::Type)),
            ("Modules", of_kind(PageKind::Module)),
        ];
        let headed = under_headings(page).into_iter();
        lists.extend(headed.filter_map(|(heading, children)| Some((heading?, children))));
        for (heading, children) in lists {
            if children.is_empty() {
                continue;
            }
            let heading = escape(heading);
            let _ = write!(html, r#"<h2>{heading}</h2><dl class="children">"#);
            for child in children {
                let _ = write!(
                    html,
                    r#"<dt><a href="{root}{}">{}</a></dt><dd>{}{}</dd>"#,
                    child.path,
                    escape(&child.name),
                    self.prose(&child.summary, root, "", &[]),
                    self.tag(&child.summary.targets(), &[])
                );
            }
            html.push_str("</dl>");
        }
    }

    /// Writes a definition for a page on the targets `whole`. It has each
    /// signature with its source, then the comment, then the examples.
    fn definition(
        &self,
        definition: &Variants<Definition>,
        whole: &[&str],
        root: &str,
        prefix: &str,
    ) -> String {
        let targets = definition.targets();
        let mut html = format!(
            r#"<section class="definition" id="{}">"#,
            escape(&definition.first().name)
        );
        for signature in definition.parts(|variant| vec![variant.signature.clone()]) {
            let shown = definition
                .iter()
                .find(|variant| variant.signature == signature.value)
                .expect("a signature is one variant's");
            let _ = write!(
                html,
                r#"<div class="head">{}{}{}</div>"#,
                self.signature(shown, root),
                self.tag(&signature.targets, whole),
                self.source(shown, root)
            );
        }
        let parameters: Vec<String> = definition
            .iter()
            .flat_map(|variant| variant.parameters.clone())
            .collect();
        let comment = definition.map(|variant| variant.comment.clone());
        html.push_str(&self.prose(&comment, root, prefix, &parameters));
        for examples in runs(definition.parts(|variant| variant.examples.clone())) {
            let code = examples.value.join("\n");
            let examples_html = self.examples(&code, root);
            html.push_str(&self.only("div", &examples.targets, &targets, &examples_html));
        }
        html.push_str("</section>");
        html
    }

    fn examples(&self, code: &str, root: &str) -> String {
        let code = highlight(code, &self.links, root);
        format!(r#"<pre class="examples"><code>{code}</code></pre>"#)
    }

    /// Writes the signature. The name in it links to this definition.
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

    /// Writes a link to the definition's lines online. If they have no address,
    /// writes the source itself, folded. Both are labelled like `file.fn:12`.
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

    /// Writes a comment as paragraphs, lists and code, and links its code
    /// spans. On the page of `List`, `prefix` is `List.`, so that `map` links
    /// to `List.map`.
    fn prose(
        &self,
        comment: &Variants<String>,
        root: &str,
        prefix: &str,
        parameters: &[String],
    ) -> String {
        let targets = comment.targets();
        let runs = runs(comment.parts(|text| blocks(text)));
        if runs.is_empty() {
            return String::new();
        }
        let mut html = String::from(r#"<div class="prose">"#);
        for On { targets: on, value } in runs {
            let shown = self.blocks(&value, root, prefix, parameters);
            html.push_str(&self.only("div", &on, &targets, &shown));
        }
        html.push_str("</div>");
        html
    }

    fn blocks(&self, blocks: &[String], root: &str, prefix: &str, parameters: &[String]) -> String {
        let mut html = String::new();
        for block in blocks {
            if let Some(fenced) = block.strip_prefix(FENCE) {
                let (_, code) = fenced.split_once('\n').unwrap_or_default();
                let code = code.strip_suffix(FENCE).unwrap_or(code);
                html.push_str(&self.examples(code.trim_end(), root));
            } else if block.trim_start().starts_with("- ") {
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

/// Groups what a module's page links to by the headings in its export list. The
/// first group has no heading and may be empty.
fn under_headings(page: &Page) -> Vec<(Option<&str>, Vec<&Child>)> {
    let mut lists: Vec<(Option<&str>, Vec<&Child>)> = vec![(None, Vec::new())];
    for child in &page.children {
        let heading = child.heading.as_deref();
        match lists.iter_mut().find(|(known, _)| *known == heading) {
            Some((_, children)) => children.push(child),
            None => lists.push((heading, vec![child])),
        }
    }
    lists
}

/// Writes the link to the page at `path` in the navigation of `page`.
fn list_page(page: &Page, path: &str, title: &str, root: &str, html: &mut String) {
    let within = if path.trim_end_matches("/index.html").contains('/') {
        r#" class="within""#
    } else {
        ""
    };
    let current = if path == page.path {
        r#" aria-current="page""#
    } else {
        ""
    };
    let title = escape(title);
    let _ = write!(
        html,
        r#"<li{within}><a href="{root}{path}"{current}>{title}</a></li>"#
    );
}

/// Returns the prefix that names a definition from outside `page`, such as
/// `List.` for a method.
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

    /// Returns the kind of a definition whose type is `ty`, as a signature
    /// writes it. `owner` is the type whose page the definition is on, or
    /// `None` on a module's page.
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

/// Returns the first position outside brackets where the rest of `text`
/// satisfies `found`.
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

/// Returns the page's definitions by kind, in source order. Kinds without a
/// definition are left out.
fn by_kind(page: &Page) -> Vec<(DefinitionKind, Vec<&Variants<Definition>>)> {
    let owner = (page.kind == PageKind::Type).then_some(page.title.as_str());
    DefinitionKind::ALL
        .into_iter()
        .map(|kind| {
            let of_kind = page.definitions.iter().filter(|definition| {
                DefinitionKind::of_type(&signature_type(definition.first()), owner) == kind
            });
            (kind, of_kind.collect::<Vec<_>>())
        })
        .filter(|(_, definitions)| !definitions.is_empty())
        .collect()
}

/// Returns a signature without the name before it, since search results already
/// show the name.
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
