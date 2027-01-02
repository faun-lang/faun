//! Reads each definition's comment, signature, source and examples from a
//! module's source. The examples are the ones that `faun test` names.

use faun_frontend::ast::{
    Clause, DataDecl, Item, MethodItem, Module, Pattern, PatternId, SignatureDecl, Span, Tree,
};
use faun_frontend::examples::{Example, examples};

/// A function or value, as its module writes it.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Definition {
    pub name: String,
    /// The names bound in its clauses. In the definition's comment, they don't
    /// link to other definitions.
    pub parameters: Vec<String>,
    pub comment: String,
    pub signature: Option<String>,
    pub source: String,
    pub examples: Vec<String>,
    pub lines: Lines,
    /// The first place where its name is written.
    pub name_span: Span,
    /// True if the compiler writes its clauses, as it does for `equals`.
    pub is_derived: bool,
    pub origin: Origin,
}

/// The file a definition is written in.
#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct Origin {
    /// The file's name, such as `list.fn`.
    pub file: String,
    /// The address of the definition's lines online, if it's known.
    pub link: Option<String>,
}

/// The first and last lines of a definition, counted from one.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Lines {
    pub first: usize,
    pub last: usize,
}

/// A type, with its methods.
#[derive(Debug, PartialEq, Eq)]
pub(crate) struct TypeDefinition {
    pub comment: String,
    /// The declaration without its method block. It includes the constructors.
    pub declaration: String,
    /// The name and the parameters only, for a type whose constructors are
    /// private.
    pub sealed: String,
    pub methods: Vec<Definition>,
}

/// Returns the comment at the top of a module. It's empty if no blank line
/// separates the comment from what follows.
pub(crate) fn module_comment(source: &str) -> String {
    let lines: Vec<&str> = source
        .lines()
        .filter(|line| !is_layout_marker(line))
        .skip_while(|line| line.trim().is_empty())
        .collect();
    let length = lines
        .iter()
        .take_while(|line| line.trim_start().starts_with('#'))
        .count();
    let separated = lines.get(length).is_none_or(|line| line.trim().is_empty());
    if separated {
        comment_text(&lines[..length])
    } else {
        String::new()
    }
}

/// Returns the `package` or `export` line directly below the comment at the top
/// of a module. Without a blank line between them, the comment isn't the
/// module's.
pub(crate) fn header_below_comment(source: &str) -> Option<Span> {
    let mut start = 0;
    let mut has_comment = false;
    for line in source.split_inclusive('\n') {
        let text = line.trim();
        if text.starts_with('#') {
            has_comment |= !is_layout_marker(line);
        } else if has_comment || !text.is_empty() {
            let is_header = ["package ", "export "]
                .iter()
                .any(|keyword| line.starts_with(keyword));
            return (has_comment && is_header).then(|| Span::new(start, start + text.len()));
        }
        start += line.len();
    }
    None
}

/// The top-level definition of `module` named `name`, if it has one.
pub(crate) fn definition(module: &Module, source: &str, name: &str) -> Option<Definition> {
    let examples = examples(&module.items, &module.tree, source);
    let parts = module
        .items
        .iter()
        .map(|item| Part::new(item, &examples))
        .filter(|part| part.definition().is_some_and(|of| of.text(source) == name));
    group(parts, &module.tree, source).pop()
}

/// The type named `name`, if `module` declares one.
pub(crate) fn type_definition(module: &Module, source: &str, name: &str) -> Option<TypeDefinition> {
    module.items.iter().find_map(|item| match item {
        Item::Data(data) if data.name.text(source) == name => Some(data_definition(
            module,
            source,
            data,
            &examples(&module.items, &module.tree, source),
        )),
        Item::Alias(alias) if alias.name.text(source) == name => {
            Some(plain_type(source, alias.span))
        }
        Item::Constraints(constraints) if constraints.name.text(source) == name => {
            Some(plain_type(source, constraints.span))
        }
        _ => None,
    })
}

fn data_definition(
    module: &Module,
    source: &str,
    data: &DataDecl,
    examples: &[Example],
) -> TypeDefinition {
    let written = unmarked_lines_of(source, data.span);
    let declaration = written
        .find(".(")
        .map_or(written.as_str(), |at| &written[..at])
        .trim_end()
        .to_owned();
    let parameters: Vec<&str> = module.tree[data.params]
        .iter()
        .map(|name| name.text(source))
        .collect();
    let name = data.name.text(source);
    let sealed = if parameters.is_empty() {
        name.to_owned()
    } else {
        format!("{name}({})", parameters.join(", "))
    };
    let methods = module.tree[data.methods]
        .iter()
        .map(|method| Part::method(method, examples));
    TypeDefinition {
        comment: comment_above(source, data.span.start),
        declaration,
        sealed,
        methods: group(methods, &module.tree, source),
    }
}

fn plain_type(source: &str, span: Span) -> TypeDefinition {
    let written = unmarked_lines_of(source, span);
    TypeDefinition {
        comment: comment_above(source, span.start),
        declaration: written.clone(),
        sealed: written,
        methods: Vec::new(),
    }
}

/// The items that make up a definition, at the top level or in a type's
/// method block.
#[derive(Clone, Copy)]
enum Part {
    Signature(SignatureDecl),
    Clause(Clause),
    Example { of: Span, span: Span },
    Other,
}

impl Part {
    fn new(item: &Item, examples: &[Example]) -> Self {
        match item {
            Item::Signature(signature) => Self::Signature(*signature),
            Item::Clause(clause) => Self::Clause(*clause),
            Item::Expect(clause) => Self::example(clause, examples),
            _ => Self::Other,
        }
    }

    fn method(item: &MethodItem, examples: &[Example]) -> Self {
        match item {
            MethodItem::Signature(signature) => Self::Signature(*signature),
            MethodItem::Clause(clause) => Self::Clause(*clause),
            MethodItem::Expect(clause) => Self::example(clause, examples),
            MethodItem::Error(_) => Self::Other,
        }
    }

    /// The name of the definition that this is part of.
    const fn definition(self) -> Option<Span> {
        match self {
            Self::Signature(signature) => Some(signature.name.0),
            Self::Clause(clause) => Some(clause.name.0),
            Self::Example { of, .. } => Some(of),
            Self::Other => None,
        }
    }

    fn example(clause: &Clause, examples: &[Example]) -> Self {
        examples
            .iter()
            .find(|example| example.expect == clause.span)
            .map_or(Self::Other, |example| Self::Example {
                of: example.name.0,
                span: clause.span,
            })
    }
}

/// A definition that is still being read, and the span read so far.
struct Open {
    definition: Definition,
    span: Span,
}

fn collect_parameters(tree: &Tree, id: PatternId, source: &str, names: &mut Vec<String>) {
    if let Pattern::Bind(name) | Pattern::As { name, .. } = tree[id] {
        names.push(name.text(source).to_owned());
    }
    tree.for_each_subpattern(id, |child| collect_parameters(tree, child, source, names));
}

fn group(parts: impl Iterator<Item = Part>, tree: &Tree, source: &str) -> Vec<Definition> {
    let mut done = Vec::new();
    let mut open: Option<Open> = None;
    for part in parts {
        match part {
            Part::Signature(signature) => {
                done.extend(open.take().map(|open| close(open, source)));
                open = Some(start(source, signature.name.0, signature.span));
                if let Some(open) = &mut open {
                    open.definition.signature = Some(unmarked_lines_of(source, signature.span));
                    open.definition.is_derived = is_derivable(&open.definition.name);
                }
            }
            Part::Clause(clause) => {
                if open
                    .as_ref()
                    .is_some_and(|current| current.definition.name != clause.name.text(source))
                {
                    done.extend(open.take().map(|open| close(open, source)));
                }
                let current = open.get_or_insert_with(|| start(source, clause.name.0, clause.span));
                current.span.end = clause.span.end;
                current.definition.is_derived = false;
                for &pattern in &tree[clause.patterns] {
                    collect_parameters(tree, pattern, source, &mut current.definition.parameters);
                }
            }
            Part::Example { of, span } => {
                if let Some(current) = &mut open
                    && current.definition.name == of.text(source)
                {
                    let example = unmarked_lines_of(source, span);
                    current.definition.examples.push(example);
                }
            }
            Part::Other => done.extend(open.take().map(|open| close(open, source))),
        }
    }
    done.extend(open.map(|open| close(open, source)));
    done
}

fn is_derivable(name: &str) -> bool {
    matches!(name, "equals" | "compare" | "inspect" | "hash_into")
}

fn start(source: &str, name: Span, span: Span) -> Open {
    Open {
        definition: Definition {
            name: name.text(source).to_owned(),
            comment: comment_above(source, span.start),
            name_span: name,
            ..Definition::default()
        },
        span,
    }
}

fn close(open: Open, source: &str) -> Definition {
    Definition {
        source: lines_of(source, open.span),
        lines: Lines {
            first: line_number(source, open.span.start),
            last: line_number(source, open.span.end),
        },
        ..open.definition
    }
}

/// The whole lines `span` touches, without their common indentation.
fn lines_of(source: &str, span: Span) -> String {
    let start = line_start(source, offset(span.start));
    let end = source[offset(span.end)..]
        .find('\n')
        .map_or(source.len(), |at| offset(span.end) + at);
    let lines: Vec<&str> = source[start..end].lines().collect();
    let indent = lines
        .iter()
        .filter(|line| !line.trim().is_empty())
        .map(|line| line.len() - line.trim_start().len())
        .min()
        .unwrap_or(0);
    let dedented: Vec<&str> = lines
        .iter()
        .map(|line| line.get(indent..).unwrap_or(""))
        .collect();
    dedented.join("\n")
}

/// The whole lines `span` touches, without the formatter's markers.
fn unmarked_lines_of(source: &str, span: Span) -> String {
    let lines = lines_of(source, span);
    let unmarked: Vec<&str> = lines
        .lines()
        .filter(|line| !is_layout_marker(line))
        .collect();
    unmarked.join("\n")
}

/// Returns whether the line is a marker that turns `faun-fmt` off or on. A
/// marker isn't part of any comment on a definition.
fn is_layout_marker(line: &str) -> bool {
    matches!(line.trim(), "# fmt: off" | "# fmt: on")
}

/// The comment lines directly above the line that `at` is on.
fn comment_above(source: &str, at: u32) -> String {
    let mut comment: Vec<&str> = source[..line_start(source, offset(at))]
        .lines()
        .rev()
        .filter(|line| !is_layout_marker(line))
        .take_while(|line| line.trim_start().starts_with('#'))
        .collect();
    comment.reverse();
    comment_text(&comment)
}

/// Returns the heading in the text between two exports. The first line is
/// skipped, because a comment there belongs to the export before it.
pub(crate) fn heading(between: &str) -> Option<String> {
    let (_, lines) = between.split_once('\n')?;
    let comments: Vec<&str> = lines
        .lines()
        .filter(|line| line.trim_start().starts_with('#'))
        .collect();
    let text = comment_text(&comments).replace('\n', " ");
    (!text.is_empty()).then_some(text)
}

fn comment_text(lines: &[&str]) -> String {
    let text: Vec<&str> = lines
        .iter()
        .map(|line| {
            let line = line.trim_start().trim_start_matches('#');
            line.strip_prefix(' ').unwrap_or(line)
        })
        .collect();
    text.join("\n")
}

fn line_number(source: &str, at: u32) -> usize {
    source[..offset(at)].matches('\n').count() + 1
}

fn line_start(source: &str, at: usize) -> usize {
    source[..at].rfind('\n').map_or(0, |newline| newline + 1)
}

fn offset(at: u32) -> usize {
    usize::try_from(at).expect("u32 fits usize")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parsed(source: &str) -> Module {
        faun_frontend::parse(source).unwrap()
    }

    #[test]
    fn reads_comment_signature_source_and_examples() {
        let source = "# Twice `n`.\ndouble : Nat -> Nat\ndouble(n) -> n * 2\n\
                      expect double(2) == 4\nexpect double(0) == 0\n";
        let found = definition(&parsed(source), source, "double");
        assert_eq!(
            found,
            Some(Definition {
                name: "double".to_owned(),
                parameters: vec!["n".to_owned()],
                comment: "Twice `n`.".to_owned(),
                signature: Some("double : Nat -> Nat".to_owned()),
                source: "double : Nat -> Nat\ndouble(n) -> n * 2".to_owned(),
                examples: vec![
                    "expect double(2) == 4".to_owned(),
                    "expect double(0) == 0".to_owned()
                ],
                lines: Lines { first: 2, last: 3 },
                name_span: Span::new(13, 19),
                is_derived: false,
                origin: Origin::default(),
            })
        );
    }

    #[test]
    fn leaves_out_comments_and_tests_set_apart_by_a_blank_line() {
        let source = "# The module.\n\n# Not about one.\n\none : Nat\none = 1\n\n\
                      expect one == 1\n";
        let found = definition(&parsed(source), source, "one").unwrap();
        assert_eq!(module_comment(source), "The module.");
        assert_eq!(found.comment, "");
        assert!(found.examples.is_empty());
    }

    #[test]
    fn leaves_out_the_formatters_markers() {
        let source = "# fmt: off\n# The module.\n\n# Ranks.\n# fmt: off\nRank : [\n  \
                      # fmt: off\n  A, B,\n  # fmt: on\n].(\n  # The first.\n  # fmt: on\n  \
                      first : Rank\n  first = A\n)\n# fmt: on\n# A row.\nrow : {\n  \
                      # fmt: off\n  a: Nat,\n  # fmt: on\n}\nrow = {a: 1}\n";
        let module = parsed(source);
        assert_eq!(module_comment(source), "The module.");
        let rank = type_definition(&module, source, "Rank").unwrap();
        assert_eq!(rank.comment, "Ranks.");
        assert_eq!(rank.declaration, "Rank : [\n  A, B,\n]");
        assert_eq!(rank.methods[0].comment, "The first.");
        let row = definition(&module, source, "row").unwrap();
        assert_eq!(row.comment, "A row.");
        assert_eq!(row.signature.as_deref(), Some("row : {\n  a: Nat,\n}"));
    }

    #[test]
    fn reads_methods_without_their_indentation() {
        let source = "Box : [Box(Nat)].(\n  # The number inside.\n  get : Box -> Nat\n  \
                      get(Box(n)) -> n\n  expect Box(3).get() == 3\n)\n";
        let found = type_definition(&parsed(source), source, "Box").unwrap();
        assert_eq!(found.declaration, "Box : [Box(Nat)]");
        assert_eq!(found.sealed, "Box");
        assert_eq!(found.methods[0].comment, "The number inside.");
        assert_eq!(
            found.methods[0].source,
            "get : Box -> Nat\nget(Box(n)) -> n"
        );
        assert_eq!(found.methods[0].examples, ["expect Box(3).get() == 3"]);
    }
}
