//! Converts each line of a file to an item, such as an import or a clause.
//!
//! For `f(Some(n)) -> n`, the parser returns a [`Line::Clause`] whose argument,
//! `Some(n)`, is still an expression. [`ItemBuilder`] converts it to a
//! [pattern](super::patterns). In a type, `Pair(a, b) : …`, it converts `a` and
//! `b` to type variables.
//!
//! A line with an error becomes an [`Item::Error`], and the lines after it are
//! still converted. `f() -> 1` is one, because a function needs a parameter.

use super::ast::{
    AliasDecl, Clause, Constraint, ConstraintAliasDecl, DataDecl, DataRepresentation, ExportsDecl,
    Expr, ExprId, ExprKind, HeaderDecl, ImportDecl, Item, MethodItem, Name, Results, Run,
    SignatureDecl, Span, Tree, Type, TypeId, WrittenArrow,
};
use super::error::{LateCheck, SyntaxError};
use super::nearby::short;
use super::patterns::{Patterns, Taker};
use faun_diagnostics::syntax::definitions::{self, FileItem};

/// The start of a line, before its `->`, `=` or `:`. For `f(x, y) -> …` the
/// name is `f` and the arguments are `x` and `y`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Head {
    pub(crate) name: Name,
    /// `None` without parentheses. `f()` has an empty run.
    pub(crate) arguments: Option<Run<ExprId>>,
    pub(crate) span: Span,
}

#[derive(Debug)]
pub(crate) enum Line {
    Header(HeaderDecl),
    Import(ImportDecl),
    Exports(ExportsDecl),
    Expect(Span, ExprId),
    Clause {
        head: Head,
        results: Results,
        end: Span,
    },
    Value {
        head: Head,
        value: ExprId,
    },
    /// `size : Str -> Nat`.
    Signature(Head, Typed),
    /// `Pair(a, b) : (a, b)`.
    Data(Head, Typed),
    /// `Point = {x: Nat, y: Nat}`.
    Alias(Head, TypeId),
    /// `Ordered(a) = where a.compare : …`.
    Constraints(Head, WhereList),
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct WhereList {
    pub(crate) constraints: Run<Constraint>,
    pub(crate) end: Span,
}

/// A line and its position. `line` is `None` if the parser has already
/// reported an error in it.
#[derive(Debug)]
pub(crate) struct Read {
    pub(crate) line: Option<Line>,
    pub(crate) span: Span,
}

#[derive(Debug)]
pub(crate) struct MethodBlock {
    pub(crate) lines: Vec<Read>,
    pub(crate) open: Span,
    pub(crate) end: Span,
}

/// The part of a type or a signature after the `:`.
#[derive(Debug)]
pub(crate) struct Typed {
    /// The first token after the `:`.
    pub(crate) start: Span,
    pub(crate) parameters: Run<TypeId>,
    pub(crate) arrow: Option<WrittenArrow>,
    pub(crate) result: TypeId,
    pub(crate) constraints: Option<WhereList>,
    pub(crate) methods: Option<MethodBlock>,
}

impl Typed {
    /// The span of `(Nat, Nat) -> Nat`, without any `where` or methods after it.
    fn types(&self, tree: &Tree) -> Span {
        self.start.through(tree[self.result].span())
    }

    fn end(&self, tree: &Tree) -> Span {
        self.methods.as_ref().map_or_else(
            || {
                self.constraints
                    .as_ref()
                    .map_or_else(|| tree[self.result].span(), |constraints| constraints.end)
            },
            |methods| methods.end,
        )
    }
}

/// Converts lines, and keeps the first error it finds.
pub(crate) struct ItemBuilder<'s> {
    source: &'s str,
    first_error: Option<SyntaxError>,
}

/// An item that a method block can't contain, such as an import.
struct Misplaced {
    span: Span,
    item: FileItem,
}

impl<'s> ItemBuilder<'s> {
    pub(crate) const fn new(source: &'s str) -> Self {
        Self {
            source,
            first_error: None,
        }
    }

    pub(crate) fn into_first_error(self) -> Option<SyntaxError> {
        self.first_error
    }

    /// Returns an [`Item::Error`] if the line has an error.
    pub(crate) fn item(&mut self, tree: &mut Tree, read: Read) -> Item {
        let item = read.line.map(|line| self.build(tree, line));
        self.kept(item).unwrap_or(Item::Error(read.span))
    }

    /// Returns a [`MethodItem::Error`] if the line has an error or can't be in a
    /// method block.
    fn method(&mut self, tree: &mut Tree, read: Read) -> MethodItem {
        let item = read.line.map(|line| {
            let item = self.build(tree, line)?;
            method_item(item).map_err(|Misplaced { span, item }| {
                SyntaxError::late(
                    LateCheck::MethodBlockLine,
                    span,
                    definitions::item_in_method_block(item),
                )
            })
        });
        self.kept(item).unwrap_or(MethodItem::Error(read.span))
    }

    /// Returns the item. If there was an error, stores it and returns `None`.
    /// `built` is `None` if the parser has already reported one.
    fn kept<T>(&mut self, built: Option<Result<T, SyntaxError>>) -> Option<T> {
        match built? {
            Ok(item) => Some(item),
            Err(error) => {
                self.first_error.get_or_insert(error);
                None
            }
        }
    }

    fn build(&mut self, tree: &mut Tree, line: Line) -> Result<Item, SyntaxError> {
        Ok(match line {
            Line::Header(header) => Item::Header(header),
            Line::Import(import) => Item::Import(import),
            Line::Exports(exports) => Item::Exports(exports),
            Line::Expect(keyword, value) => Item::Expect(Clause {
                span: keyword.through(tree[value].span),
                name: Name(keyword),
                patterns: Run::empty(),
                results: Results::unguarded(value),
            }),
            Line::Clause { head, results, end } => {
                Item::Clause(self.clause(tree, head, results, end)?)
            }
            Line::Value { head, value } => Item::Clause(self.value(tree, head, value)?),
            Line::Signature(head, typed) => Item::Signature(self.signature(tree, head, &typed)?),
            Line::Data(head, typed) => Item::Data(self.data(tree, head, typed)?),
            Line::Alias(head, ty) => Item::Alias(self.alias(tree, head, ty)?),
            Line::Constraints(head, constraints) => {
                Item::Constraints(self.constraint_alias(tree, head, constraints)?)
            }
        })
    }

    fn clause(
        &self,
        tree: &mut Tree,
        head: Head,
        results: Results,
        end: Span,
    ) -> Result<Clause, SyntaxError> {
        let Head { name, .. } = head;
        let Some(arguments) = head.arguments.filter(|arguments| !arguments.is_empty()) else {
            return Err(self.clause_without_parameters(tree, head, results));
        };
        let patterns = Patterns {
            tree,
            source: self.source,
        }
        .parameters(Taker::Clause(name), arguments)?;
        Ok(Clause {
            span: name.0.through(end),
            name,
            patterns,
            results,
        })
    }

    /// Returns the error for `f -> 1` or `f() -> 1`.
    fn clause_without_parameters(&self, tree: &Tree, head: Head, results: Results) -> SyntaxError {
        let name = head.name.text(self.source);
        let is_effect = head.name.is_effect(self.source);
        let body = self.only_result(tree, results);
        let message = match (head.arguments, is_effect) {
            (None, true) => definitions::effect_arrow_needs_parameters(name, body),
            (None, false) => definitions::arrow_needs_parameters(name, body),
            (Some(_), true) => definitions::effect_needs_parameter(name, body),
            (Some(_), false) => definitions::function_needs_parameter(name),
        };
        SyntaxError::late(LateCheck::ClauseHead, head.name.0, message)
    }

    /// Returns the body of `f(n) -> n + 1`, to quote in an error, or `None` if it
    /// is long or has guards.
    fn only_result(&self, tree: &Tree, results: Results) -> Option<&'s str> {
        let body = results.otherwise.filter(|_| results.guarded.is_empty())?;
        self.short(tree[body].span)
    }

    fn short(&self, span: Span) -> Option<&'s str> {
        short(span, self.source)
    }

    fn value(&self, tree: &Tree, head: Head, value: ExprId) -> Result<Clause, SyntaxError> {
        let Head { name, span, .. } = head;
        let text = span.text(self.source);
        let written = self.short(tree[value].span);
        let message = if head.arguments.is_some() {
            Some(definitions::function_with_equals(text, written))
        } else {
            text.strip_suffix('!')
                .map(|pure| definitions::effect_as_value(text, pure, written))
        };
        if let Some(message) = message {
            return Err(SyntaxError::late(LateCheck::ClauseHead, span, message));
        }
        Ok(Clause {
            span: span.through(tree[value].span),
            name,
            patterns: Run::empty(),
            results: Results::unguarded(value),
        })
    }

    fn alias(&self, tree: &mut Tree, head: Head, ty: TypeId) -> Result<AliasDecl, SyntaxError> {
        Ok(AliasDecl {
            span: head.span.through(tree[ty].span()),
            name: head.name,
            params: self.declared_parameters(tree, head)?,
            ty,
        })
    }

    fn constraint_alias(
        &self,
        tree: &mut Tree,
        head: Head,
        list: WhereList,
    ) -> Result<ConstraintAliasDecl, SyntaxError> {
        let Head { name, span, .. } = head;
        let parameters = self.type_parameters(tree, head)?;
        if parameters.is_empty() {
            let first = tree[list.constraints].first();
            let bounded = first.map_or("a", |bound| match bound {
                Constraint::Member { variable, .. } => variable.text(self.source),
                Constraint::Alias { .. } => "a",
            });
            let bounds = first
                .and_then(|bound| self.short(bound.span().through(list.end)))
                .map(|bounds| format!("where {bounds}"));
            return Err(SyntaxError::late(
                LateCheck::TypeHead,
                span,
                definitions::named_bounds_need_parameter(
                    name.text(self.source),
                    bounded,
                    bounds.as_deref(),
                ),
            ));
        }
        Ok(ConstraintAliasDecl {
            span: span.through(list.end),
            name,
            parameters,
            constraints: list.constraints,
        })
    }

    /// Returns the parameters of `Pair(a, b)` or `Unit`, and rejects `Unit()`.
    fn declared_parameters(&self, tree: &mut Tree, head: Head) -> Result<Run<Name>, SyntaxError> {
        if head.arguments.is_some_and(Run::is_empty) {
            let name = head.name.0;
            return Err(SyntaxError::late(
                LateCheck::TypeHead,
                Span {
                    start: name.end,
                    end: head.span.end,
                },
                definitions::type_with_empty_parentheses(name.text(self.source)),
            ));
        }
        self.type_parameters(tree, head)
    }

    fn type_parameters(&self, tree: &mut Tree, head: Head) -> Result<Run<Name>, SyntaxError> {
        let arguments = head.arguments.unwrap_or_default();
        let parameters = tree[arguments]
            .iter()
            .map(|&argument| self.type_parameter(tree, argument))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(tree.run(&parameters))
    }

    fn type_parameter(&self, tree: &Tree, argument: ExprId) -> Result<Name, SyntaxError> {
        let Expr { span, kind } = tree[argument];
        match kind {
            ExprKind::Name(parameter)
                if !parameter.is_capitalised(self.source) && !parameter.is_effect(self.source) =>
            {
                Ok(parameter)
            }
            _ => Err(SyntaxError::late(
                LateCheck::TypeHead,
                span,
                definitions::not_a_type_parameter(span.text(self.source)),
            )),
        }
    }

    fn signature(
        &self,
        tree: &Tree,
        head: Head,
        typed: &Typed,
    ) -> Result<SignatureDecl, SyntaxError> {
        let Head { name, span, .. } = head;
        if head.arguments.is_some() {
            return Err(self.typed_parameters(tree, head, typed));
        }
        if let Some(MethodBlock { open, .. }) = &typed.methods {
            return Err(SyntaxError::late(
                LateCheck::SignatureHead,
                *open,
                definitions::signature_with_methods(name.text(self.source)),
            ));
        }
        Ok(SignatureDecl {
            span: span.through(typed.end(tree)),
            name,
            parameters: typed.parameters,
            arrow: typed.arrow,
            result: typed.result,
            constraints: typed
                .constraints
                .map_or_else(Run::empty, |constraints| constraints.constraints),
        })
    }

    /// Returns the error for `add(x) : Nat -> Nat`, which names a parameter in a
    /// signature.
    fn typed_parameters(&self, tree: &Tree, head: Head, typed: &Typed) -> SyntaxError {
        let Head { name, span, .. } = head;
        let whole = self
            .short(typed.types(tree))
            .filter(|_| typed.arrow.is_some());
        let result = self.short(tree[typed.result].span());
        SyntaxError::late(
            LateCheck::SignatureHead,
            Span {
                start: name.0.end,
                end: span.end,
            },
            definitions::signature_with_parameters(name.text(self.source), whole, result),
        )
    }

    fn data(&mut self, tree: &mut Tree, head: Head, typed: Typed) -> Result<DataDecl, SyntaxError> {
        let Head { name, span, .. } = head;
        let span = span.through(typed.end(tree));
        let params = self.declared_parameters(tree, head)?;
        if !typed.parameters.is_empty() {
            let function = typed.types(tree);
            return Err(SyntaxError::late(
                LateCheck::TypeHead,
                function,
                definitions::type_as_function(name.text(self.source), self.short(function)),
            ));
        }
        if let Some(WhereList { end, .. }) = typed.constraints {
            return Err(SyntaxError::late(
                LateCheck::TypeHead,
                end,
                definitions::type_with_bounds(name.text(self.source)),
            ));
        }
        let representation = representation(tree, typed.result, name.text(self.source))?;
        let methods = typed
            .methods
            .map_or_else(Run::empty, |methods| self.methods(tree, methods.lines));
        Ok(DataDecl {
            span,
            name,
            params,
            representation,
            methods,
        })
    }

    fn methods(&mut self, tree: &mut Tree, lines: Vec<Read>) -> Run<MethodItem> {
        let methods: Vec<_> = lines
            .into_iter()
            .map(|read| self.method(tree, read))
            .collect();
        tree.run(&methods)
    }
}

const fn method_item(item: Item) -> Result<MethodItem, Misplaced> {
    let (span, item) = match item {
        Item::Signature(signature) => return Ok(MethodItem::Signature(signature)),
        Item::Clause(clause) => return Ok(MethodItem::Clause(clause)),
        Item::Expect(example) => return Ok(MethodItem::Expect(example)),
        Item::Error(span) => return Ok(MethodItem::Error(span)),
        Item::Header(header) => (header.span, FileItem::PackageHeader),
        Item::Import(import) => (import.span, FileItem::Import),
        Item::Exports(exports) => (exports.span, FileItem::Export),
        Item::Data(data) => (data.span, FileItem::Type),
        Item::Alias(alias) => (alias.span, FileItem::Alias),
        Item::Constraints(bounds) => (bounds.span, FileItem::Bounds),
    };
    Err(Misplaced { span, item })
}

fn representation(
    tree: &Tree,
    result: TypeId,
    name: &str,
) -> Result<DataRepresentation, SyntaxError> {
    match tree[result] {
        // The `*` in `[A, B, *]` means there can be other tags, but a type has to
        // declare all of its own.
        Type::Variants {
            span, open: true, ..
        } => Err(SyntaxError::late(
            LateCheck::TypeHead,
            span,
            definitions::type_with_open_tags(name),
        )),
        Type::Variants { constructors, .. } => Ok(DataRepresentation::Sum(constructors)),
        _ => Ok(DataRepresentation::Wrapper(result)),
    }
}
