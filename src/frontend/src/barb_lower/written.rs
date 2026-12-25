//! Where source wrote each definition and expression, for Barb to keep.

use std::cell::RefCell;

use barb::places::{
    DefinitionId, FileId, PlaceId, Places, Position, Text, TextSpan, Written, WrittenParameter,
    WrittenType,
};
use rustc_hash::FxHashMap as HashMap;

use crate::ast::Span;
use crate::check::{InferredScheme, Ty, View, written, written_scheme};
use crate::context::Context;
use crate::deferred::Deferred;
use crate::diagnostic::ModuleSite;
use crate::first_order::{Expr, ExprKind};
use crate::specialize::{FunctionKey, Instance};
use crate::typed::{self, Definition, WrittenSignature};
use crate::{ModuleId, Symbol};

/// What the source's definitions are, read before specialization drops their
/// names.
pub(crate) struct Definitions {
    functions: Vec<Named>,
    types: HashMap<Symbol, ModuleSite>,
}

struct Named {
    name: Symbol,
    site: ModuleSite,
    scheme: InferredScheme,
    signature: Option<Deferred<WrittenSignature>>,
    parameters: Vec<Parameter>,
}

#[derive(Clone, Copy)]
struct Parameter {
    /// Where it is given a name, unless it is only a pattern.
    span: Option<Span>,
    ty: Ty,
}

impl Definitions {
    pub(crate) fn of(program: &typed::Program) -> Self {
        let named = program.functions.iter().map(|function| Named {
            name: function.name,
            site: function.site(),
            scheme: InferredScheme::clone(&function.scheme),
            signature: function.signature.clone(),
            parameters: parameters(function),
        });
        let types = program.data.iter();
        let sited = types.map(|(&name, data)| {
            let (module, span) = (data.module, data.span);
            (name, ModuleSite { module, span })
        });
        Self {
            functions: named.collect(),
            types: sited.collect(),
        }
    }
}

fn parameters(function: &typed::Function) -> Vec<Parameter> {
    let View::Function(types, _) = function.scheme.ty.view() else {
        return Vec::new();
    };
    let clauses = match &function.definition {
        Definition::Body(clauses) => &clauses[..],
        Definition::External(_) => &[],
    };
    let named = |at: usize| {
        let mut patterns = clauses
            .iter()
            .filter(|clause| matches!(clause.patterns.get(at), Some(typed::Pattern::Bind(_))));
        patterns.find_map(|clause| clause.pattern_spans.get(at).copied())
    };
    let parameter = |(at, &ty): (usize, &Ty)| Parameter {
        span: named(at),
        ty,
    };
    types.iter().enumerate().map(parameter).collect()
}

/// Every definition by name, and the places written so far.
pub(super) struct Sources<'a> {
    cx: &'a Context,
    places: Places,
    named: HashMap<Symbol, (DefinitionId, Vec<Parameter>)>,
    types: HashMap<Symbol, ModuleSite>,
    files: RefCell<HashMap<ModuleId, File>>,
}

/// A file, and the byte each of its lines starts at.
#[derive(Clone)]
struct File {
    id: FileId,
    lines: std::rc::Rc<[usize]>,
}

impl<'a> Sources<'a> {
    pub(super) fn new(definitions: Definitions, cx: &'a Context, places: Places) -> Self {
        let mut sources = Self {
            cx,
            places,
            named: HashMap::default(),
            types: definitions.types,
            files: RefCell::default(),
        };
        for named in definitions.functions {
            let id = sources.define(&named);
            sources.named.insert(named.name, (id, named.parameters));
        }
        sources
    }

    /// Say where the type `name`, called `shown` in Barb, is declared.
    pub(super) fn declare_type(&self, name: Symbol, shown: &str) {
        if let Some(&site) = self.types.get(&name) {
            self.places.declare_type(WrittenType {
                name: shown.into(),
                at: self.text(site, site.span.start),
                in_package: self.cx.package.contains(&site.module),
            });
        }
    }

    fn define(&self, named: &Named) -> DefinitionId {
        let ModuleSite { module, span } = named.site;
        let text = self.cx.source(module).text();
        let types = named.signature.as_ref();
        let types = types.map_or(&[][..], |signature| &signature.parameters);
        let parameters = named.parameters.iter().enumerate();
        let parameters = parameters.map(|(at, parameter)| {
            let ty = types
                .get(at)
                .and_then(|&span| on_one_line(&text[bytes(span)]));
            WrittenParameter {
                name: parameter.span.and_then(|span| name(&text[bytes(span)])),
                ty: ty.unwrap_or_else(|| written(parameter.ty, &self.cx.symbols).into()),
            }
        });
        let signature = named.signature.as_ref().and_then(|signature| {
            let (_, ty) = text[bytes(signature.span)].split_once(':')?;
            on_one_line(ty)
        });
        let inferred = || written_scheme(&named.scheme, &self.cx.symbols).into();
        self.places.define(Written {
            name: self.cx.symbols.spelling(named.name).into(),
            at: self.text(named.site, span.start),
            in_package: self.cx.package.contains(&module),
            signature: signature.unwrap_or_else(inferred),
            parameters: parameters.collect(),
        })
    }

    /// Where `key` is defined, and which of the definition's parameters
    /// each parameter of it is.
    pub(super) fn function(
        &self,
        key: &FunctionKey,
        site: ModuleSite,
    ) -> Option<(PlaceId, Vec<Option<usize>>)> {
        let (definition, parameters) = self.named.get(&key.name)?;
        let text = self.text(site, site.span.start);
        let place = self.places.at(*definition, Some(text));
        let count = key.signature.parameters.len();
        let of = match key.instance {
            Instance::Written => (0..count).map(Some).collect(),
            Instance::Called(_) => without_callbacks(parameters, count),
            Instance::Lambda(_) | Instance::Join(_) => vec![None; count],
        };
        Some((place, of))
    }

    /// Where `expression` is written, in a copy of the definition `name`.
    pub(super) fn expression(&self, name: Symbol, expression: &Expr) -> Option<PlaceId> {
        let (definition, _) = self.named.get(&name)?;
        let site = expression.site();
        let word = word(self.cx.source(site.module).text(), expression);
        Some(self.places.at(*definition, Some(self.text(site, word))))
    }

    fn text(&self, site: ModuleSite, word: u32) -> Text {
        Text {
            file: self.file(site.module).id,
            span: text_span(site.span),
            line: self.position(site.module, site.span.start).line,
            word: self.position(site.module, word),
        }
    }

    fn position(&self, module: ModuleId, offset: u32) -> Position {
        let lines = self.file(module).lines;
        let text = self.cx.source(module).text();
        let at = usize::try_from(offset).map_or(text.len(), |at| at.min(text.len()));
        let line = lines.partition_point(|&start| start <= at);
        let before = text[lines[line - 1]..at].trim_start_matches('\u{feff}');
        let small = |count: usize| u32::try_from(count).expect("a file within 4 GiB");
        Position {
            offset,
            line: small(line),
            column: small(before.chars().count() + 1),
        }
    }

    fn file(&self, module: ModuleId) -> File {
        let mut files = self.files.borrow_mut();
        let file = files.entry(module).or_insert_with(|| {
            let source = self.cx.source(module);
            let ends = source.text().match_indices('\n').map(|(at, _)| at + 1);
            let id = self.places.file(&path(source.name()));
            self.places.note_source(id, source.text());
            File {
                id,
                lines: std::iter::once(0).chain(ends).collect(),
            }
        });
        file.clone()
    }
}

/// A pattern that is only a name.
fn name(pattern: &str) -> Option<Box<str>> {
    let mut characters = pattern.chars();
    let is_name = characters.next().is_some_and(char::is_alphabetic)
        && characters.all(|c| c.is_alphanumeric() || "_!".contains(c));
    is_name.then(|| pattern.into())
}

/// A type as source writes it, unless there is a comment in it.
fn on_one_line(ty: &str) -> Option<Box<str>> {
    let words: Vec<_> = ty.split_whitespace().collect();
    (!ty.contains('#')).then(|| words.join(" ").into())
}

/// The path a debugger opens. Only the standard library's files have a
/// relative one: diagnostics show them in `faun/`, and a checkout of the
/// compiler has them in `library/`.
fn path(path: &std::path::Path) -> std::borrow::Cow<'_, str> {
    path.strip_prefix("faun").map_or_else(
        |_| path.to_string_lossy(),
        |file| format!("library/{}", file.display()).into(),
    )
}

const fn text_span(span: Span) -> TextSpan {
    TextSpan {
        start: span.start,
        end: span.end,
    }
}

fn bytes(span: Span) -> std::ops::Range<usize> {
    let at = |offset| usize::try_from(offset).expect("a file in memory");
    at(span.start)..at(span.end)
}

/// A definition called with callbacks takes what they capture in place of
/// them, so only the parameters before the first and after the last are
/// known to be its own.
fn without_callbacks(parameters: &[Parameter], count: usize) -> Vec<Option<usize>> {
    let mut callbacks = parameters
        .iter()
        .enumerate()
        .filter(|(_, parameter)| matches!(parameter.ty.view(), View::Function(..)))
        .map(|(at, _)| at);
    let first = callbacks.next().unwrap_or(parameters.len());
    let last = callbacks.next_back().unwrap_or(first);
    let after = parameters.len().saturating_sub(last + 1);
    let source = |at: usize| {
        let from_end = count - at;
        if at < first {
            Some(at)
        } else {
            (from_end <= after).then(|| parameters.len() - from_end)
        }
    };
    (0..count).map(source).collect()
}

/// Where what `expression` does is named: past the receiver and the dot of a
/// method, past the left operand of an operator, and otherwise the start.
fn word(text: &str, expression: &Expr) -> u32 {
    let span = expression.span;
    let ExprKind::DirectCall(_, arguments) = &expression.kind else {
        return span.start;
    };
    let receiver = arguments
        .iter()
        .map(|argument| argument.span)
        .filter(|argument| argument.start == span.start && argument.end < span.end)
        .map(|argument| argument.end)
        .max();
    let Some(receiver) = receiver else {
        return span.start;
    };
    let after = Span {
        start: receiver,
        ..span
    };
    let mut rest = &text[bytes(after)];
    loop {
        rest = rest.trim_start_matches(|c: char| c.is_whitespace() || c == ')');
        let Some(comment) = rest.strip_prefix('#') else {
            break;
        };
        rest = comment.find('\n').map_or("", |end| &comment[end..]);
    }
    rest = rest.strip_prefix('.').unwrap_or(rest);
    if rest.is_empty() {
        return span.start;
    }
    span.end - u32::try_from(rest.len()).expect("a file within 4 GiB")
}
