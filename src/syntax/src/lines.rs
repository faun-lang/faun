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
    AliasDecl, BinaryOp, Bound, Clause, Constraint, ConstraintAliasDecl, DataDecl,
    DataRepresentation, ExportsDecl, Expr, ExprId, ExprKind, HeaderDecl, ImportDecl, Item,
    MethodItem, Name, NumeralKind, Pattern, PatternField, PatternId, Results, Run, SignatureDecl,
    Span, Statement, StringPart, Tree, Type, TypeId, UnaryOp, WrittenArrow,
};
use super::discarded::{Discard, discarded};
use super::error::{LateCheck, SyntaxError};
use super::nearby::is_short;
use super::ungrouped::Ungrouped;
use faun_diagnostics::syntax::conditions::{self, Skipped, Test};
use faun_diagnostics::syntax::definitions::{self, FileItem};
use faun_diagnostics::syntax::patterns as pattern_errors;
use faun_diagnostics::syntax::{blocks, foreign};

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

pub(crate) fn is_type_name(name: Name, source: &str) -> bool {
    name.is_capitalised(source)
}

pub(crate) fn validate(items: &[Item], tree: &mut Tree, source: &str) -> Result<(), SyntaxError> {
    tree.find_suspects();
    // A guard may hold a step that it could skip.
    let checked = |clause: &Clause| {
        let guarded = || {
            tree.branches(clause.results)
                .any(|branch| branch.guard.is_some())
        };
        if tree.has_suspect_within(clause.span) || guarded() {
            clause_expressions(tree, clause, source)
        } else {
            Ok(())
        }
    };
    let result = items.iter().try_for_each(|item| match item {
        Item::Clause(clause) | Item::Expect(clause) => checked(clause),
        // Errors in a type's examples are reported after those in its methods.
        Item::Data(data) => {
            tree[data.methods]
                .iter()
                .try_for_each(|method| match method {
                    MethodItem::Clause(clause) => checked(clause),
                    MethodItem::Signature(_) | MethodItem::Expect(_) | MethodItem::Error(_) => {
                        Ok(())
                    }
                })?;
            tree[data.methods]
                .iter()
                .try_for_each(|method| match method {
                    MethodItem::Expect(clause) => checked(clause),
                    MethodItem::Signature(_) | MethodItem::Clause(_) | MethodItem::Error(_) => {
                        Ok(())
                    }
                })
        }
        _ => Ok(()),
    });
    tree.forget_suspects();
    result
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
        let patterns = parameters(tree, Some(name), arguments, self.source)?;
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
            && !is_type_name(name, self.source)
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
            ExprKind::Name(name) if is_type_name(name, self.source) => Some(name),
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
                if !is_type_name(parameter, self.source) && !parameter.is_effect(self.source) =>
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
            (ExprKind::Name(name), _) if !is_type_name(name, self.source) => {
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
            (_, Some(ExprKind::Name(name))) if !is_type_name(name, self.source) => {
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

/// Errors in the lines after the first early return are reported before
/// errors in the lines ahead of it.
pub(crate) fn statements(
    tree: &mut Tree,
    lines: &[Written],
    source: &str,
) -> Result<Run<Statement>, SyntaxError> {
    let statements = tree.reserve(lines.len());
    write_statements(tree, statements, 0, lines, source)?;
    Ok(statements)
}

fn write_statements(
    tree: &mut Tree,
    statements: Run<Statement>,
    at: usize,
    lines: &[Written],
    source: &str,
) -> Result<(), SyntaxError> {
    let first_return = lines
        .iter()
        .position(|line| matches!(line, Written::Else { .. } | Written::If { .. }));
    let ahead = match first_return {
        Some(first_return) => {
            write_statements(
                tree,
                statements,
                at + first_return + 1,
                &lines[first_return + 1..],
                source,
            )?;
            first_return + 1
        }
        None => lines.len(),
    };
    for (offset, &line) in lines[..ahead].iter().enumerate() {
        let statement = statement(tree, line, source)?;
        tree.set(statements, at + offset, statement);
    }
    Ok(())
}

fn statement(tree: &mut Tree, line: Written, source: &str) -> Result<Statement, SyntaxError> {
    Ok(match line {
        Written::Value(value) => Statement::Value(value),
        Written::Binding {
            pattern: bound,
            value,
        } => Statement::Binding {
            pattern: bound_pattern(tree, bound, value, source)?,
            value,
        },
        Written::Else {
            span,
            condition,
            early_return,
        } => Statement::Else {
            span,
            condition,
            early_return,
        },
        Written::If {
            span,
            condition,
            early_return,
        } => Statement::If {
            span,
            condition,
            early_return,
        },
    })
}

/// The pattern of `bound = value`. `record.field = value` changes a field in
/// other languages.
fn bound_pattern(
    tree: &mut Tree,
    bound: ExprId,
    value: ExprId,
    source: &str,
) -> Result<PatternId, SyntaxError> {
    let mut record = bound;
    while let ExprKind::Member(inner, field) = tree[record].kind
        && !is_type_name(field, source)
    {
        record = inner;
    }
    let Expr { span, kind } = tree[bound];
    let is_changed = record != bound
        && matches!(tree[record].kind, ExprKind::Name(name) if !is_type_name(name, source));
    if !is_changed || !matches!(kind, ExprKind::Member(..)) {
        return pattern(tree, bound, source);
    }
    let path = Span {
        start: tree[record].span.end + 1,
        end: span.end,
    };
    Err(SyntaxError::late(
        LateCheck::ValueAsPattern,
        span,
        blocks::field_bound_again(
            tree[record].span.text(source),
            path.text(source),
            short(tree[value].span, source),
        ),
    ))
}

/// The code at `span`, where a help can show it.
fn short(span: Span, source: &str) -> Option<&str> {
    Some(span.text(source)).filter(|code| is_short(code))
}

/// The lines of the tree's blocks whose values nothing reads, in source order.
pub(crate) fn discarded_values(tree: &Tree, source: &str) -> Vec<Discard> {
    let mut discards: Vec<_> = tree
        .blocks()
        .flat_map(|lines| BlockLines::of(&tree[lines]).before)
        .filter_map(|&line| match line {
            Statement::Value(value) if !tree.may_stand_alone(value, source) => {
                Some(discarded(tree, value, source))
            }
            _ => None,
        })
        .collect();
    discards.sort_by_key(|discard| discard.error.span);
    discards
}

struct BlockLines<'a> {
    /// The lines that run before the result or the first early return.
    before: &'a [Statement],
    result: Option<ExprId>,
    first_return: Option<usize>,
}

impl<'a> BlockLines<'a> {
    fn of(lines: &'a [Statement]) -> Self {
        let first_return = lines.iter().position(|line| line.is_early_return());
        let (before, result) = match (first_return, lines.split_last()) {
            (Some(first_return), _) => (&lines[..first_return], None),
            (None, Some((&Statement::Value(result), before))) => (before, Some(result)),
            (None, _) => (lines, None),
        };
        Self {
            before,
            result,
            first_return,
        }
    }
}

/// Only an effect, or a lambda, which has no `clause`, may take a callback
/// parameter named with `!`, since calling the callback is an effect.
///
/// Such a parameter must be a whole parameter, never part of a pattern.
pub(crate) fn parameters(
    tree: &mut Tree,
    clause: Option<Name>,
    exprs: Run<ExprId>,
    source: &str,
) -> Result<Run<PatternId>, SyntaxError> {
    let patterns = tree.reserve(exprs.len());
    for at in 0..exprs.len() {
        let expr = tree.get(exprs, at);
        let Expr { span, kind } = tree[expr];
        let parameter = match kind {
            ExprKind::Name(name) if name.is_effect(source) => {
                if let Some(clause) = clause.filter(|clause| !clause.is_effect(source)) {
                    return Err(SyntaxError::late(
                        LateCheck::ClauseHead,
                        span,
                        definitions::effect_passed_to_pure(clause.text(source), name.text(source)),
                    ));
                }
                tree.add_pattern(Pattern::Bind(name))
            }
            _ => pattern(tree, expr, source)?,
        };
        tree.set(patterns, at, parameter);
    }
    Ok(patterns)
}

pub(crate) fn patterns(
    tree: &mut Tree,
    exprs: Run<ExprId>,
    source: &str,
) -> Result<Run<PatternId>, SyntaxError> {
    let patterns = tree.reserve(exprs.len());
    for at in 0..exprs.len() {
        let pattern = pattern(tree, tree.get(exprs, at), source)?;
        tree.set(patterns, at, pattern);
    }
    Ok(patterns)
}

fn not_a_pattern(Expr { span, kind }: Expr, source: &str) -> SyntaxError {
    let text = span.text(source);
    let message = match kind {
        ExprKind::Number(_) => pattern_errors::decimal_as_pattern(text),
        ExprKind::Call(_, arguments)
            if arguments.is_empty() && text.starts_with(char::is_uppercase) =>
        {
            pattern_errors::empty_call_as_pattern(text)
        }
        _ => pattern_errors::value_as_pattern(text),
    };
    SyntaxError::late(LateCheck::ValueAsPattern, span, message)
}

#[expect(
    clippy::too_many_lines,
    reason = "one arm for each expression a pattern is spelled as"
)]
pub(crate) fn pattern(
    tree: &mut Tree,
    expr: ExprId,
    source: &str,
) -> Result<PatternId, SyntaxError> {
    let Expr { span, kind } = tree[expr];
    let constructor = |tree: &mut Tree, qualifier: Option<Name>, name: Name, fields| {
        if !is_type_name(name, source) {
            return Err(not_a_pattern(tree[expr], source));
        }
        let fields = patterns(tree, fields, source)?;
        Ok(Pattern::Constructor {
            span,
            qualifier,
            name,
            fields,
        })
    };
    let qualifier = |tree: &Tree, receiver: ExprId| match tree[receiver].kind {
        ExprKind::Name(qualifier) if is_type_name(qualifier, source) => Some(qualifier),
        _ => None,
    };
    let built = match kind {
        ExprKind::Wild => Pattern::Wild(span),
        ExprKind::Equal(name) => Pattern::Equal { span, name },
        ExprKind::Name(name) if is_type_name(name, source) => {
            constructor(tree, None, name, Run::empty())?
        }
        ExprKind::Name(name) if name.is_effect(source) => {
            return Err(not_a_pattern(tree[expr], source));
        }
        ExprKind::Name(name) => Pattern::Bind(name),
        ExprKind::Number(numeral) if numeral.kind != NumeralKind::Decimal => Pattern::Number {
            span,
            numeral,
            negative: false,
        },
        ExprKind::Unary(UnaryOp::Negate, value) => match tree[value].kind {
            ExprKind::Number(numeral) if numeral.kind != NumeralKind::Decimal => Pattern::Number {
                span,
                numeral,
                negative: true,
            },
            _ => return Err(not_a_pattern(tree[expr], source)),
        },
        ExprKind::Range {
            start: None,
            end: None,
        } => {
            return Err(SyntaxError::late(
                LateCheck::UselessRange,
                span,
                pattern_errors::range_without_ends(),
            ));
        }
        ExprKind::Range { start, end } => {
            // A malformed end is reported when literals are validated.
            if let Some((low, high)) = start.zip(end)
                && bound_value(low, source)
                    .zip(bound_value(high, source))
                    .is_some_and(|(low, high)| low > high)
            {
                let written = |bound: Bound| {
                    let sign = if bound.negative { "-" } else { "" };
                    format!("{sign}{}", bound.numeral.span.text(source))
                };
                return Err(SyntaxError::late(
                    LateCheck::UselessRange,
                    span,
                    pattern_errors::reversed_range(&written(low), &written(high)),
                ));
            }
            Pattern::Range { span, start, end }
        }
        ExprKind::String(parts) => {
            let texts = tree.reserve(parts.len());
            for at in 0..parts.len() {
                match tree.get(parts, at) {
                    StringPart::Text(text) => tree.set(texts, at, text),
                    StringPart::Interpolation(interpolation) => {
                        return Err(SyntaxError::late(
                            LateCheck::ValueAsPattern,
                            tree[interpolation].span,
                            pattern_errors::interpolation_in_pattern(),
                        ));
                    }
                }
            }
            Pattern::String { span, parts: texts }
        }
        ExprKind::List(elements, rest) => {
            if rest.is_none() {
                no_bar_before_rest(tree, span, elements, source)?;
            }
            let elements = patterns(tree, elements, source)?;
            let rest = rest.map(|rest| pattern(tree, rest, source)).transpose()?;
            Pattern::List {
                span,
                elements,
                rest,
            }
        }
        ExprKind::Ending(front, last) => {
            if let Some(&second) = tree[last]
                .iter()
                .find(|&&element| matches!(tree[element].kind, ExprKind::Spread(_)))
            {
                return Err(SyntaxError::late(
                    LateCheck::ValueAsPattern,
                    tree[second].span,
                    pattern_errors::second_star_in_pattern(),
                ));
            }
            let front = pattern(tree, front, source)?;
            let last = patterns(tree, last, source)?;
            Pattern::Ending { span, front, last }
        }
        ExprKind::Record(fields) => record(tree, span, fields, false, source)?,
        ExprKind::Update(fields, base) => {
            if !matches!(tree[base].kind, ExprKind::Wild) {
                let rest = tree[base].span;
                let written = short(span, source).map(|_| {
                    let [before, after] = [
                        Span {
                            end: rest.start,
                            ..span
                        },
                        Span {
                            start: rest.end,
                            ..span
                        },
                    ];
                    format!("{}{}", before.text(source), after.text(source))
                });
                return Err(SyntaxError::late(
                    LateCheck::ValueAsPattern,
                    rest,
                    pattern_errors::named_record_rest(written.as_deref()),
                ));
            }
            record(tree, span, fields, true, source)?
        }
        ExprKind::Paren(inner) => Pattern::Paren {
            span,
            pattern: pattern(tree, inner, source)?,
        },
        ExprKind::Tuple(members) => Pattern::Tuple {
            span,
            members: patterns(tree, members, source)?,
        },
        ExprKind::Call(callee, fields) if !fields.is_empty() => match tree[callee].kind {
            ExprKind::Name(name) => constructor(tree, None, name, fields)?,
            _ => return Err(not_a_pattern(tree[expr], source)),
        },
        ExprKind::Member(receiver, name) => match qualifier(tree, receiver) {
            Some(qualifier) => constructor(tree, Some(qualifier), name, Run::empty())?,
            None => return Err(not_a_pattern(tree[expr], source)),
        },
        ExprKind::Method {
            receiver,
            name,
            arguments: fields,
        } if !fields.is_empty() => match qualifier(tree, receiver) {
            Some(qualifier) => constructor(tree, Some(qualifier), name, fields)?,
            None => return Err(not_a_pattern(tree[expr], source)),
        },
        ExprKind::Is(value, inner) => match tree[value].kind {
            ExprKind::Name(name) if !is_type_name(name, source) => Pattern::As {
                span,
                name,
                pattern: inner,
            },
            _ => {
                return Err(SyntaxError::late(
                    LateCheck::ValueAsPattern,
                    tree[value].span,
                    pattern_errors::is_needs_name(),
                ));
            }
        },
        ExprKind::Binary {
            op: BinaryOp::Or,
            left,
            right,
        } => {
            let mut alternatives = Vec::new();
            for side in [left, right] {
                let side = pattern(tree, side, source)?;
                match tree[side] {
                    Pattern::Or {
                        alternatives: more, ..
                    } => alternatives.extend_from_slice(&tree[more]),
                    _ => alternatives.push(side),
                }
            }
            Pattern::Or {
                span,
                alternatives: tree.run(&alternatives),
            }
        }
        _ => return Err(not_a_pattern(tree[expr], source)),
    };
    Ok(tree.add_pattern(built))
}

fn record(
    tree: &mut Tree,
    span: Span,
    fields: Run<super::ast::Field>,
    open: bool,
    source: &str,
) -> Result<Pattern, SyntaxError> {
    if let Some(field) = tree[fields].iter().find(|field| field.path.len() != 1) {
        let value = tree[field.value].span;
        return Err(nested_path(&tree[field.path], value, source));
    }
    if let Some(field) = tree[fields]
        .iter()
        .find(|field| tree.get(field.path, 0).text(source) == "_")
    {
        return Err(SyntaxError::late(
            LateCheck::ValueAsPattern,
            tree.get(field.path, 0).0,
            pattern_errors::wild_field_in_pattern(),
        ));
    }
    let pattern_fields = tree.reserve(fields.len());
    for at in 0..fields.len() {
        let field = tree.get(fields, at);
        let name = tree.get(field.path, 0);
        let pattern = pattern(tree, field.value, source)?;
        tree.set(pattern_fields, at, PatternField { name, pattern });
    }
    Ok(Pattern::Record {
        span,
        fields: pattern_fields,
        open,
    })
}

/// `[x | rest]`, whose `rest` its left side does not bind.
fn no_bar_before_rest(
    tree: &Tree,
    list: Span,
    elements: Run<ExprId>,
    source: &str,
) -> Result<(), SyntaxError> {
    let Some(&ending) = tree[elements].last() else {
        return Ok(());
    };
    let ExprKind::Binary {
        op: BinaryOp::Or,
        left,
        right,
    } = tree[ending].kind
    else {
        return Ok(());
    };
    let (ExprKind::Name(first), ExprKind::Name(rest)) = (tree[left].kind, tree[right].kind) else {
        return Ok(());
    };
    if [first, rest].map(|name| is_type_name(name, source)) != [false; 2]
        || first.text(source) == rest.text(source)
    {
        return Ok(());
    }
    let before = Span {
        end: first.0.end,
        ..list
    };
    let (before, rest) = (before.text(source), rest.text(source));
    let message = foreign::list_rest_with_bar(&format!("{before}, *{rest}]"));
    Err(SyntaxError::late(
        LateCheck::ValueAsPattern,
        tree[ending].span,
        message,
    ))
}

fn nested_path(path: &[Name], value: Span, source: &str) -> SyntaxError {
    let last = path.last().expect("a field has a name");
    let names: Vec<&str> = path.iter().map(|name| name.text(source)).collect();
    SyntaxError::late(
        LateCheck::ValueAsPattern,
        path[0].0.through(last.0),
        pattern_errors::nested_field_in_pattern(&names, short(value, source)),
    )
}

fn clause_expressions(tree: &Tree, clause: &Clause, source: &str) -> Result<(), SyntaxError> {
    tree.branches(clause.results).try_for_each(|branch| {
        if let Some(guard) = branch.guard {
            guard_expression(tree, guard, source, Skipped::ClauseGuard)?;
        }
        body_expressions(tree, branch.result, source)
    })
}

fn body_expressions(tree: &Tree, body: ExprId, source: &str) -> Result<(), SyntaxError> {
    match tree[body].kind {
        ExprKind::Block(lines) => lines_expressions(tree, &tree[lines], source, Placement::Whole),
        _ => expression(tree, body, source, Placement::Whole),
    }
}

fn lines_expressions(
    tree: &Tree,
    lines: &[Statement],
    source: &str,
    block: Placement,
) -> Result<(), SyntaxError> {
    let BlockLines {
        before: bound,
        result,
        first_return,
    } = BlockLines::of(lines);
    for line in bound {
        if let Statement::Value(value) | Statement::Binding { value, .. } = *line {
            expression(tree, value, source, Placement::Whole)?;
        }
    }
    if let Some(first_return) = first_return {
        let (Statement::Else {
            condition,
            early_return,
            ..
        }
        | Statement::If {
            condition,
            early_return,
            ..
        }) = lines[first_return]
        else {
            unreachable!("the selected statement must return early")
        };
        if block == Placement::Inner {
            return Err(SyntaxError::late(
                LateCheck::ReturnInsideExpression,
                tree[early_return].span,
                conditions::line_returns_inside_expression(),
            ));
        }
        expression(tree, condition, source, Placement::Inner)?;
        return_expressions(tree, early_return, source)?;
        return lines_expressions(tree, &lines[first_return + 1..], source, block);
    }
    result.map_or(Ok(()), |result| expression(tree, result, source, block))
}

#[expect(
    clippy::too_many_lines,
    reason = "one arm for each kind of expression, to reach every one it holds"
)]
fn expression(
    tree: &Tree,
    expr: ExprId,
    source: &str,
    whole: Placement,
) -> Result<(), SyntaxError> {
    let Expr { span, kind } = tree[expr];
    match kind {
        ExprKind::Wild => Err(SyntaxError::late(
            LateCheck::PatternAsValue,
            span,
            pattern_errors::wild_as_value(),
        )),
        ExprKind::Equal(_) => {
            let text = span.text(source);
            Err(SyntaxError::late(
                LateCheck::PatternAsValue,
                span,
                pattern_errors::comparison_without_left(text, text.trim_start_matches("==")),
            ))
        }
        ExprKind::Range { start, end } => Err(SyntaxError::late(
            LateCheck::PatternAsValue,
            span,
            pattern_errors::range_as_value(
                span.text(source),
                listed_range(start, end, source).as_deref(),
            ),
        )),
        ExprKind::List(elements, rest) if lone_range(tree, elements, rest, source).is_some() => {
            let listed = lone_range(tree, elements, rest, source).unwrap_or_default();
            Err(SyntaxError::late(
                LateCheck::PatternAsValue,
                span,
                pattern_errors::range_in_list(span.text(source), &listed),
            ))
        }
        ExprKind::List(_, Some(rest)) if unnamed_copy(tree, rest).is_some() => {
            let star = unnamed_copy(tree, rest).unwrap_or(span);
            Err(SyntaxError::late(
                LateCheck::PatternAsValue,
                star,
                pattern_errors::star_needs_list(named_copy(span, star, "list", source).as_deref()),
            ))
        }
        ExprKind::Update(_, base) if matches!(tree[base].kind, ExprKind::Wild) => {
            let star = tree[base].span;
            Err(SyntaxError::late(
                LateCheck::PatternAsValue,
                star,
                pattern_errors::star_needs_record(
                    named_copy(span, star, "record", source).as_deref(),
                ),
            ))
        }
        ExprKind::Lambda(_, body) => expression(tree, body, source, Placement::Whole)
            .map_err(|error| pattern_in_body(tree, expr, source).unwrap_or(error)),
        ExprKind::Section(body) => expression(tree, body, source, Placement::Whole),
        ExprKind::Paren(inner) => expression(tree, inner, source, whole),
        ExprKind::Block(lines) => lines_expressions(tree, &tree[lines], source, whole),
        ExprKind::Binary {
            op: operator @ (BinaryOp::And | BinaryOp::Or),
            left,
            right,
        } => {
            if operator == BinaryOp::Or
                && is_test(tree, left)
                && is_constructor(tree, right, source)
            {
                return Err(ungrouped_alternative(tree, left, right, source));
            }
            if let Some(step) = step_within(tree, right, source) {
                return Err(step.skipped(Skipped::RightSide, source));
            }
            tree.try_for_each_child(expr, |inner| {
                expression(tree, inner, source, Placement::Inner)
            })
        }
        ExprKind::Arms(arms) => Err(SyntaxError::late(
            LateCheck::ArmsWithoutIs,
            tree[arms]
                .first()
                .map_or(span, |arm| tree[arm.pattern].span()),
            conditions::arms_need_value(),
        )),
        ExprKind::Match(value, arms) => {
            expression(tree, value, source, Placement::Inner)?;
            let branches = tree[arms].iter().flat_map(|arm| tree.branches(arm.results));
            for branch in branches {
                if let Some(guard) = branch.guard {
                    guard_expression(tree, guard, source, Skipped::ArmGuard)?;
                }
                let error = || {
                    SyntaxError::late(
                        LateCheck::ReturnInsideExpression,
                        tree[branch.result].span,
                        conditions::arm_returns_inside_expression(),
                    )
                };
                result_expressions(tree, branch.result, source, whole, error)?;
            }
            Ok(())
        }
        ExprKind::If { condition, yes, no } => {
            expression(tree, condition, source, Placement::Inner)?;
            expression(tree, yes, source, whole)?;
            expression(tree, no, source, whole)
        }
        ExprKind::Return(_) => Err(SyntaxError::late(
            LateCheck::ReturnInsideExpression,
            span,
            conditions::return_needs_condition(),
        )),
        _ => tree.try_for_each_child(expr, |inner| {
            expression(tree, inner, source, Placement::Inner)
        }),
    }
}

/// The call that lists the numbers of a range with two natural ends.
fn listed_range(start: Option<Bound>, end: Option<Bound>, source: &str) -> Option<String> {
    let ends = start.zip(end).filter(|(start, end)| {
        [start, end]
            .into_iter()
            .all(|end| !end.negative && end.numeral.kind == NumeralKind::Number)
    });
    let (first, last) = ends?;
    let (first, last) = (bound_value(first, source)?, bound_value(last, source)?);
    if first > last {
        return None;
    }
    let count = &last - &first + 1;
    Some(if first == num_bigint::BigInt::ZERO {
        format!("List.range({count})")
    } else {
        format!("List.range({count}).map(|x| x + {first})")
    })
}

/// The call for `[0..9]`, which lists a range's numbers in other languages.
fn lone_range(
    tree: &Tree,
    elements: Run<ExprId>,
    rest: Option<ExprId>,
    source: &str,
) -> Option<String> {
    match (&tree[elements], rest) {
        (&[only], None) => match tree[only].kind {
            ExprKind::Range { start, end } => listed_range(start, end, source),
            _ => None,
        },
        _ => None,
    }
}

/// The first `*` in a list's rest with no list after it.
fn unnamed_copy(tree: &Tree, rest: ExprId) -> Option<Span> {
    let last = match tree[rest].kind {
        ExprKind::Ending(_, last) => &tree[last],
        _ => &[],
    };
    let spread = last.iter().filter_map(|&element| match tree[element].kind {
        ExprKind::Spread(copied) => Some(copied),
        _ => None,
    });
    std::iter::once(front(tree, rest))
        .chain(spread)
        .find(|&copied| matches!(tree[copied].kind, ExprKind::Wild))
        .map(|copied| tree[copied].span)
}

/// The code at `whole` with `name` after the `*` at `star`.
fn named_copy(whole: Span, star: Span, name: &str, source: &str) -> Option<String> {
    short(whole, source)?;
    let before = Span {
        end: star.end,
        ..whole
    };
    let after = Span {
        start: star.end,
        ..whole
    };
    Some(format!(
        "{}{name}{}",
        before.text(source),
        after.text(source)
    ))
}

/// The list a rest copies, before any elements written after it.
fn front(tree: &Tree, rest: ExprId) -> ExprId {
    match tree[rest].kind {
        ExprKind::Ending(front, _) => front,
        _ => rest,
    }
}

fn ungrouped_alternative(tree: &Tree, test: ExprId, tag: ExprId, source: &str) -> SyntaxError {
    let tag = tree[tag].span;
    let test = match tree[test].kind {
        ExprKind::Is(value, pattern) => Some(Test {
            value: tree[value].span.text(source),
            pattern: tree[pattern].span().text(source),
        }),
        _ => None,
    };
    SyntaxError::late(
        LateCheck::UngroupedAlternative,
        tag,
        conditions::ungrouped_alternative(test, tag.text(source)),
    )
}

/// `|A(n) | B(n, _)| n`, whose body begins with what only a pattern can be.
fn pattern_in_body(tree: &Tree, lambda: ExprId, source: &str) -> Option<SyntaxError> {
    let ungrouped = Ungrouped::of(tree, lambda, source)?;
    let is_pattern = |&alternative: &ExprId| {
        expression(tree, alternative, source, Placement::Inner)
            .is_err_and(|error| error.late == Some(LateCheck::PatternAsValue))
    };
    ungrouped.alternatives.iter().any(is_pattern).then(|| {
        SyntaxError::late(
            LateCheck::UngroupedAlternative,
            ungrouped.at,
            ungrouped.message,
        )
    })
}

/// `Whole` also covers a branch of a line's whole value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Placement {
    Whole,
    Inner,
}

/// A branch may return early wherever a line could, and `inside` is the error
/// for one that is not a line's whole value.
fn result_expressions(
    tree: &Tree,
    result: ExprId,
    source: &str,
    whole: Placement,
    inside: impl FnOnce() -> SyntaxError,
) -> Result<(), SyntaxError> {
    if !matches!(tree[result].kind, ExprKind::Return(_)) {
        return expression(tree, result, source, whole);
    }
    match whole {
        Placement::Inner => Err(inside()),
        Placement::Whole => return_expressions(tree, result, source),
    }
}

fn return_expressions(tree: &Tree, early_return: ExprId, source: &str) -> Result<(), SyntaxError> {
    match tree[early_return].kind {
        ExprKind::Return(value) => expression(tree, value, source, Placement::Whole),
        _ => unreachable!("an early return is parsed as one"),
    }
}

fn is_test(tree: &Tree, expr: ExprId) -> bool {
    match tree[tree.bare(expr)].kind {
        ExprKind::Is(..) => true,
        ExprKind::Binary {
            op: BinaryOp::And,
            right,
            ..
        } => is_test(tree, right),
        _ => false,
    }
}

fn is_constructor(tree: &Tree, expr: ExprId, source: &str) -> bool {
    match tree[tree.bare(expr)].kind {
        ExprKind::Name(name) => is_type_name(name, source),
        ExprKind::Call(head, _) => is_constructor(tree, head, source),
        _ => false,
    }
}

fn guard_expression(
    tree: &Tree,
    guard: ExprId,
    source: &str,
    place: Skipped,
) -> Result<(), SyntaxError> {
    if let Some(step) = step_within(tree, guard, source) {
        return Err(step.skipped(place, source));
    }
    if let Some(span) = return_within(tree, guard) {
        return Err(SyntaxError::late(
            LateCheck::ReturnInsideExpression,
            span,
            conditions::guard_returns(),
        ));
    }
    expression(tree, guard, source, Placement::Inner)
}

/// The first `return` that leaves `expr` itself, not a lambda in it.
fn return_within(tree: &Tree, expr: ExprId) -> Option<Span> {
    match tree[expr].kind {
        ExprKind::Return(_) => return Some(tree[expr].span),
        ExprKind::Lambda(..) | ExprKind::Section(_) => return None,
        _ => {}
    }
    tree.try_for_each_child(expr, |inner| return_within(tree, inner).map_or(Ok(()), Err))
        .err()
}

/// A step is a `?` or an effect's call, which a reader counts on running
/// where it is written: one may stand anywhere in an expression but where
/// it might be skipped.
#[derive(Clone, Copy)]
enum Step {
    Try(Span),
    Effect(Span, Name),
}

impl Step {
    fn skipped(self, place: Skipped, source: &str) -> SyntaxError {
        let (span, message) = match self {
            Self::Try(span) => (span, conditions::skipped_try(place)),
            Self::Effect(span, name) => {
                (span, conditions::skipped_effect(name.text(source), place))
            }
        };
        SyntaxError::late(LateCheck::SkippedStep, span, message)
    }
}

/// Whether `expr` has a step, which no guard can.
pub(crate) fn takes_step(tree: &Tree, expr: ExprId, source: &str) -> bool {
    step_within(tree, expr, source).is_some()
}

/// The first step that `expr` takes: a lambda's steps are its own, taken
/// where it is called, so they are not counted.
fn step_within(tree: &Tree, expr: ExprId, source: &str) -> Option<Step> {
    let Expr { span, kind } = tree[expr];
    match kind {
        ExprKind::Try(_) => return Some(Step::Try(span)),
        ExprKind::Lambda(..) | ExprKind::Section(_) => return None,
        ExprKind::Method { name, .. } if name.is_effect(source) => {
            return Some(Step::Effect(span, name));
        }
        ExprKind::Call(head, _) => {
            if let ExprKind::Name(name) | ExprKind::Member(_, name) = tree[tree.bare(head)].kind
                && name.is_effect(source)
            {
                return Some(Step::Effect(span, name));
            }
        }
        _ => {}
    }
    tree.try_for_each_child(expr, |inner| {
        step_within(tree, inner, source).map_or(Ok(()), Err)
    })
    .err()
}

fn bound_value(bound: Bound, source: &str) -> Option<num_bigint::BigInt> {
    let magnitude =
        num_bigint::BigInt::from(crate::literal::magnitude(bound.numeral, source).ok()?);
    Some(if bound.negative {
        -magnitude
    } else {
        magnitude
    })
}
