//! Builds a file's items from its lines, one item per line.
//!
//! The token after a line's name and arguments decides what the line is:
//! `: type` declares, `= value` names a value, and `-> value` is a clause.
//! A body of several lines is a block, and commas separate a `where` list's
//! constraints, so each line is a whole item. A pattern is written as the
//! expression that would build what it matches, so arguments, parameters and
//! bindings are parsed as expressions and converted to patterns here. An
//! expression may contain a pattern-only form, because it is parsed before
//! its role is known; such a form is an error wherever it stays an expression.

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

/// `line` is `None` where the line could not be parsed.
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

pub(crate) struct Grouping<'s> {
    source: &'s str,
    owner: Option<Name>,
    items: Vec<Item>,
    first_error: Option<SyntaxError>,
}

pub(crate) struct Grouped {
    pub(crate) items: Vec<Item>,
    pub(crate) first_error: Option<SyntaxError>,
}

struct ClauseHead {
    name: Name,
    arguments: Run<ExprId>,
}

struct TypeHead {
    name: Name,
    params: Option<Vec<Name>>,
}

impl<'s> Grouping<'s> {
    pub(crate) const fn new(source: &'s str, owner: Option<Name>) -> Self {
        Self {
            source,
            owner,
            items: Vec::new(),
            first_error: None,
        }
    }

    fn group(mut self, tree: &mut Tree, lines: Vec<Read>) -> Self {
        self.items.reserve(lines.len());
        for Read { line, span } in lines {
            self.add_line(tree, line, span);
        }
        self
    }

    pub(crate) fn finish(self) -> Grouped {
        Grouped {
            items: self.items,
            first_error: self.first_error,
        }
    }

    pub(crate) fn add_line(&mut self, tree: &mut Tree, line: Option<Line>, span: Span) {
        match line.map(|line| self.line(tree, line)) {
            Some(Ok(())) => {}
            Some(Err(error)) => {
                self.error_item(span);
                self.first_error.get_or_insert(error);
            }
            None => self.error_item(span),
        }
    }

    fn line(&mut self, tree: &mut Tree, line: Line) -> Result<(), SyntaxError> {
        match line {
            Line::Header(header) => self.item(header.span, Item::Header(header)),
            Line::Import(import) => self.item(import.span, Item::Import(import)),
            Line::Exports(exports) => self.item(exports.span, Item::Exports(exports)),
            Line::Expect(keyword, value) => self.expect(tree, keyword, value),
            Line::Clause { head, results, end } => self.clause(tree, head, results, end),
            Line::Value { head, value } => self.value(tree, head, value),
            Line::Typed(head, typed) => self.typed(tree, head, typed),
            Line::Alias(head, ty) => {
                let span = tree[head].span.through(tree[ty].span());
                let TypeHead { name, params } = self.declared_type(tree, head)?;
                self.item(
                    span,
                    Item::Alias(AliasDecl {
                        span,
                        name,
                        params: tree.run(&params.unwrap_or_default()),
                        ty,
                    }),
                )
            }
            Line::Constraints(head, constraints) => self.constraint_alias(tree, head, constraints),
        }
    }

    fn expect(&mut self, tree: &Tree, keyword: Span, value: ExprId) -> Result<(), SyntaxError> {
        self.item(
            keyword,
            Item::Expect(Clause {
                span: keyword.through(tree[value].span),
                name: Name(keyword),
                patterns: Run::empty(),
                results: Results::unguarded(value),
            }),
        )
    }

    fn clause(
        &mut self,
        tree: &mut Tree,
        head: ExprId,
        results: Results,
        end: Span,
    ) -> Result<(), SyntaxError> {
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
        self.item(
            name.0,
            Item::Clause(Clause {
                span: name.0.through(end),
                name,
                patterns,
                results,
            }),
        )
    }

    /// The body of a clause with no guards, where it is short.
    fn only_result(&self, tree: &Tree, results: Results) -> Option<&'s str> {
        let body = results.otherwise.filter(|_| results.guarded.is_empty())?;
        self.short(tree[body].span)
    }

    fn short(&self, span: Span) -> Option<&'s str> {
        short(span, self.source)
    }

    fn value(&mut self, tree: &Tree, head: ExprId, value: ExprId) -> Result<(), SyntaxError> {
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
        self.item(
            name.0,
            Item::Clause(Clause {
                span: name.0.through(tree[value].span),
                name,
                patterns: Run::empty(),
                results: Results::unguarded(value),
            }),
        )
    }

    fn constraint_alias(
        &mut self,
        tree: &mut Tree,
        head: ExprId,
        list: WhereList,
    ) -> Result<(), SyntaxError> {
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
        self.item(
            span,
            Item::Constraints(ConstraintAliasDecl {
                span: span.through(list.end),
                name,
                parameters: tree.run(&parameters),
                constraints: list.constraints,
            }),
        )
    }

    fn item(&mut self, span: Span, item: Item) -> Result<(), SyntaxError> {
        let misplaced = match item {
            Item::Signature(_) | Item::Clause(_) | Item::Expect(_) | Item::Error(_) => None,
            Item::Header(_) => Some(FileItem::PackageHeader),
            Item::Import(_) => Some(FileItem::Import),
            Item::Exports(_) => Some(FileItem::Export),
            Item::Data(_) => Some(FileItem::Type),
            Item::Alias(_) => Some(FileItem::Alias),
            Item::Constraints(_) => Some(FileItem::Bounds),
        };
        if let Some(misplaced) = misplaced.filter(|_| self.owner.is_some()) {
            return Err(SyntaxError::late(
                LateCheck::MethodBlockLine,
                span,
                definitions::item_in_method_block(misplaced),
            ));
        }
        self.items.push(item);
        Ok(())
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

    fn typed(&mut self, tree: &mut Tree, head: ExprId, typed: Typed) -> Result<(), SyntaxError> {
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
                self.item(
                    span,
                    Item::Signature(SignatureDecl {
                        span,
                        name,
                        parameters: typed.parameters,
                        arrow: typed.arrow,
                        result: typed.result,
                        constraints,
                    }),
                )
            }
            (_, Some(ExprKind::Name(name))) if !name.is_capitalised(self.source) => {
                Err(self.typed_parameters(tree, name, span, &typed))
            }
            _ => self.data(tree, head, typed),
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

    fn data(&mut self, tree: &mut Tree, head: ExprId, typed: Typed) -> Result<(), SyntaxError> {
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
        let methods = typed.methods.map_or_else(Run::empty, |methods| {
            self.methods(tree, name, methods.lines)
        });
        let representation = representation(tree, typed.result, name.text(self.source))?;
        self.item(
            span,
            Item::Data(DataDecl {
                span,
                name,
                params: tree.run(&params.unwrap_or_default()),
                representation,
                methods,
            }),
        )
    }

    fn methods(&mut self, tree: &mut Tree, owner: Name, lines: Vec<Read>) -> Run<MethodItem> {
        let Grouped { items, first_error } = Grouping::new(self.source, Some(owner))
            .group(tree, lines)
            .finish();
        if let Some(first_error) = first_error {
            self.first_error.get_or_insert(first_error);
        }
        let methods: Vec<_> = items
            .into_iter()
            .map(|item| match item {
                Item::Signature(signature) => MethodItem::Signature(signature),
                Item::Clause(clause) => MethodItem::Clause(clause),
                Item::Expect(expect) => MethodItem::Expect(expect),
                Item::Error(span) => MethodItem::Error(span),
                _ => {
                    unreachable!("a method block may contain only signatures, clauses and examples")
                }
            })
            .collect();
        tree.run(&methods)
    }

    fn error_item(&mut self, span: Span) {
        self.items.push(Item::Error(span));
    }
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
