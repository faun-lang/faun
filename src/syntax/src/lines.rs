//! Builds a file's items from its lines, one item per line.
//!
//! The token after a line's name and arguments decides what the line is:
//! `: type` declares, `= value` names a value, and `-> value` is a clause.
//! A body of several lines is a block, and commas separate a `where` list's
//! constraints, so each line is a whole item. The parser reads a [`Line`]
//! with its head still an expression, `f(Some(n))`. [`Items`] finds the name
//! in the head, and what is a parameter's [pattern](super::patterns) or a
//! type's variable.
//!
//! A line that is no item is an error in its place, and the lines after it
//! are still read.

use super::ast::{
    AliasDecl, Clause, Constraint, ConstraintAliasDecl, DataDecl, DataRepresentation, ExportsDecl,
    Expr, ExprId, ExprKind, HeaderDecl, ImportDecl, Item, MethodItem, Name, Results, Run,
    SignatureDecl, Span, Tree, Type, TypeId, WrittenArrow,
};
use super::error::{LateCheck, SyntaxError};
use super::nearby::short;
use super::patterns::Patterns;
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

/// What a line was read as, and where. `line` is `None` where the line could
/// not be parsed, which the parser has reported.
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
    /// From the first parameter's type, or the parentheses around several, to
    /// the result.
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

/// A binding's head stays an expression until the whole block is parsed.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Written {
    Value(ExprId),
    Binding {
        pattern: ExprId,
        value: ExprId,
    },
    Else {
        span: Span,
        condition: ExprId,
        early_return: ExprId,
    },
    If {
        span: Span,
        condition: ExprId,
        early_return: ExprId,
    },
}

impl Written {
    pub(crate) fn span(self, tree: &Tree) -> Span {
        match self {
            Self::Value(value) => tree[value].span,
            Self::Binding { pattern, value } => tree[pattern].span.through(tree[value].span),
            Self::Else { span, .. } | Self::If { span, .. } => span,
        }
    }
}

/// Builds items from lines, and keeps the first error in one.
pub(crate) struct Items<'s> {
    source: &'s str,
    first_error: Option<SyntaxError>,
}

/// What a method block may not contain.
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

impl<'s> Items<'s> {
    pub(crate) const fn new(source: &'s str) -> Self {
        Self {
            source,
            first_error: None,
        }
    }

    pub(crate) fn first_error(self) -> Option<SyntaxError> {
        self.first_error
    }

    /// The item that `read` is, or an [`Item::Error`] in its place.
    pub(crate) fn item(&mut self, tree: &mut Tree, read: Read) -> Item {
        let item = read.line.map(|line| self.build(tree, line));
        self.kept(item).unwrap_or(Item::Error(read.span))
    }

    /// The method that `read` is, or a [`MethodItem::Error`] in its place.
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

    /// What was built, if a line was read and it could be.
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
        .parameters(Some(name), arguments)?;
        Ok(Clause {
            span: name.0.through(end),
            name,
            patterns,
            results,
        })
    }

    /// The body of a clause with no guards, where it is short.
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

    /// The head of a type or an alias, which has no parentheses or has a
    /// parameter in them.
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

    /// The error for `name(x) : A -> B`, whose head is at `head`.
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
        let methods = typed
            .methods
            .map_or_else(Run::empty, |methods| self.methods(tree, methods.lines));
        let representation = representation(tree, typed.result, name.text(self.source))?;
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

/// `item` as a method block's, where it may contain it.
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
        // No caller may add constructors to a declared type.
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
