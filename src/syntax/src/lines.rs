//! Converts each line of a file to an item, such as an import or a clause.
//!
//! For `f(Some(n)) -> n`, the parser returns a [`Line::Clause`] whose head,
//! `f(Some(n))`, is still an expression. [`ItemBuilder`] takes the name `f` from
//! the head and converts `Some(n)` to a [pattern](super::patterns). In the head
//! of a type, `Pair(a, b) : …`, it takes `a` and `b` as type variables.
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

#[derive(Debug)]
pub(crate) enum Line {
    Header(HeaderDecl),
    Import(ImportDecl),
    Exports(ExportsDecl),
    Expect(Span, ExprId),
    Clause {
        head: ExprId,
        results: Results,
        end: Span,
    },
    Value {
        head: ExprId,
        value: ExprId,
    },
    Typed(ExprId, Typed),
    Alias(ExprId, TypeId),
    Constraints(ExprId, WhereList),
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

struct ClauseHead {
    name: Name,
    arguments: Run<ExprId>,
}

struct TypeHead {
    name: Name,
    params: Option<Vec<Name>>,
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
            Line::Typed(head, typed) => self.typed(tree, head, typed)?,
            Line::Alias(head, ty) => Item::Alias(self.alias(tree, head, ty)?),
            Line::Constraints(head, constraints) => {
                Item::Constraints(self.constraint_alias(tree, head, constraints)?)
            }
        })
    }

    fn clause(
        &self,
        tree: &mut Tree,
        head: ExprId,
        results: Results,
        end: Span,
    ) -> Result<Clause, SyntaxError> {
        let ClauseHead { name, arguments } = self.clause_head(tree, head, results)?;
        if arguments.is_empty() {
            let text = name.text(self.source);
            let body = self.only_result(tree, results);
            let message = if name.is_effect(self.source) {
                definitions::effect_needs_parameter(text, body)
            } else {
                definitions::function_needs_parameter(text)
            };
            return Err(SyntaxError::late(LateCheck::ClauseHead, name.0, message));
        }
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

    /// Returns the body of `f(n) -> n + 1`, to quote in an error, or `None` if it
    /// is long or has guards.
    fn only_result(&self, tree: &Tree, results: Results) -> Option<&'s str> {
        let body = results.otherwise.filter(|_| results.guarded.is_empty())?;
        self.short(tree[body].span)
    }

    fn short(&self, span: Span) -> Option<&'s str> {
        short(span, self.source)
    }

    fn value(&self, tree: &Tree, head: ExprId, value: ExprId) -> Result<Clause, SyntaxError> {
        let Expr { span, kind } = tree[head];
        let text = span.text(self.source);
        let ExprKind::Name(name) = kind else {
            return Err(SyntaxError::late(
                LateCheck::ClauseHead,
                span,
                definitions::function_with_equals(text, self.short(tree[value].span)),
            ));
        };
        if let Some(pure) = text.strip_suffix('!') {
            return Err(SyntaxError::late(
                LateCheck::ClauseHead,
                span,
                definitions::effect_as_value(text, pure, self.short(tree[value].span)),
            ));
        }
        Ok(Clause {
            span: name.0.through(tree[value].span),
            name,
            patterns: Run::empty(),
            results: Results::unguarded(value),
        })
    }

    fn alias(&self, tree: &mut Tree, head: ExprId, ty: TypeId) -> Result<AliasDecl, SyntaxError> {
        let TypeHead { name, params } = self.declared_type(tree, head)?;
        Ok(AliasDecl {
            span: tree[head].span.through(tree[ty].span()),
            name,
            params: tree.run(&params.unwrap_or_default()),
            ty,
        })
    }

    fn constraint_alias(
        &self,
        tree: &mut Tree,
        head: ExprId,
        list: WhereList,
    ) -> Result<ConstraintAliasDecl, SyntaxError> {
        let span = tree[head].span;
        let TypeHead { name, params } = self.type_head(tree, head)?;
        let Some(parameters) = params.filter(|parameters| !parameters.is_empty()) else {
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
        };
        Ok(ConstraintAliasDecl {
            span: span.through(list.end),
            name,
            parameters: tree.run(&parameters),
            constraints: list.constraints,
        })
    }

    fn clause_head(
        &self,
        tree: &Tree,
        head: ExprId,
        results: Results,
    ) -> Result<ClauseHead, SyntaxError> {
        let Expr { span, kind } = tree[head];
        if let ExprKind::Call(callee, arguments) = kind
            && let ExprKind::Name(name) = tree[callee].kind
            && !name.is_capitalised(self.source)
        {
            return Ok(ClauseHead { name, arguments });
        }
        let name = span.text(self.source);
        let body = self.only_result(tree, results);
        let message = if name.ends_with('!') {
            definitions::effect_arrow_needs_parameters(name, body)
        } else {
            definitions::arrow_needs_parameters(name, body)
        };
        Err(SyntaxError::late(LateCheck::ClauseHead, span, message))
    }

    fn type_name(&self, tree: &Tree, expr: ExprId) -> Option<Name> {
        match tree[expr].kind {
            ExprKind::Name(name) if name.is_capitalised(self.source) => Some(name),
            _ => None,
        }
    }

    /// Reads the head `Pair(a, b)` or `Unit`, and rejects `Unit()`.
    fn declared_type(&self, tree: &Tree, head: ExprId) -> Result<TypeHead, SyntaxError> {
        let declared = self.type_head(tree, head)?;
        if declared.params.as_ref().is_some_and(Vec::is_empty) {
            let name = declared.name.0;
            return Err(SyntaxError::late(
                LateCheck::TypeHead,
                Span {
                    start: name.end,
                    end: tree[head].span.end,
                },
                definitions::type_with_empty_parentheses(name.text(self.source)),
            ));
        }
        Ok(declared)
    }

    fn type_head(&self, tree: &Tree, head: ExprId) -> Result<TypeHead, SyntaxError> {
        let Expr { span, kind } = tree[head];
        if let Some(name) = self.type_name(tree, head) {
            return Ok(TypeHead { name, params: None });
        }
        let named = match kind {
            ExprKind::Call(callee, arguments) => {
                self.type_name(tree, callee).map(|name| (name, arguments))
            }
            _ => None,
        };
        let Some((name, arguments)) = named else {
            return Err(SyntaxError::late(
                LateCheck::TypeHead,
                span,
                definitions::not_a_type_name(span.text(self.source)),
            ));
        };
        let parameters = tree[arguments]
            .iter()
            .map(|&argument| self.type_parameter(tree, argument))
            .collect::<Result<_, _>>()?;
        Ok(TypeHead {
            name,
            params: Some(parameters),
        })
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

    fn typed(&mut self, tree: &mut Tree, head: ExprId, typed: Typed) -> Result<Item, SyntaxError> {
        let Expr { span, kind } = tree[head];
        let callee = match kind {
            ExprKind::Call(callee, _) => Some(tree[callee].kind),
            _ => None,
        };
        match (kind, callee) {
            (ExprKind::Name(name), _) if !name.is_capitalised(self.source) => {
                if let Some(MethodBlock { open, .. }) = typed.methods {
                    return Err(SyntaxError::late(
                        LateCheck::SignatureHead,
                        open,
                        definitions::signature_with_methods(name.text(self.source)),
                    ));
                }
                let span = span.through(typed.end(tree));
                let constraints = typed
                    .constraints
                    .map_or_else(Run::empty, |constraints| constraints.constraints);
                Ok(Item::Signature(SignatureDecl {
                    span,
                    name,
                    parameters: typed.parameters,
                    arrow: typed.arrow,
                    result: typed.result,
                    constraints,
                }))
            }
            (_, Some(ExprKind::Name(name))) if !name.is_capitalised(self.source) => {
                Err(self.typed_parameters(tree, name, span, &typed))
            }
            _ => self.data(tree, head, typed).map(Item::Data),
        }
    }

    /// Returns the error for `add(x) : Nat -> Nat`, which names a parameter in a
    /// signature.
    fn typed_parameters(&self, tree: &Tree, name: Name, head: Span, typed: &Typed) -> SyntaxError {
        let whole = self
            .short(typed.types(tree))
            .filter(|_| typed.arrow.is_some());
        let result = self.short(tree[typed.result].span());
        SyntaxError::late(
            LateCheck::SignatureHead,
            Span {
                start: name.0.end,
                end: head.end,
            },
            definitions::signature_with_parameters(name.text(self.source), whole, result),
        )
    }

    fn data(
        &mut self,
        tree: &mut Tree,
        head: ExprId,
        typed: Typed,
    ) -> Result<DataDecl, SyntaxError> {
        let span = tree[head].span.through(typed.end(tree));
        let TypeHead { name, params } = self.declared_type(tree, head)?;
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
            params: tree.run(&params.unwrap_or_default()),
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
