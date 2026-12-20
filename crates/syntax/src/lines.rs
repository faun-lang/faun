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
    DataRepresentation, Example, Expect, ExportsDecl, Expr, ExprId, ExprKind, HeaderDecl,
    ImportDecl, Item, MethodItem, Name, NumeralKind, Pattern, PatternField, PatternId, Results,
    Run, SignatureDecl, Span, Statement, StringPart, Tree, Type, TypeId, UnaryOp, WrittenArrow,
};
use super::error::{Advised, LateCheck, SyntaxError};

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
    pub(crate) parameters: Run<TypeId>,
    pub(crate) arrow: Option<WrittenArrow>,
    pub(crate) result: TypeId,
    pub(crate) constraints: Option<WhereList>,
    pub(crate) methods: Option<MethodBlock>,
}

impl Typed {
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
        Item::Clause(clause) | Item::Expect(Expect { clause, .. }) => checked(clause),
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
                    MethodItem::Expect(Expect { clause, .. }) => checked(clause),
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
    /// The definition that an `expect` directly below would be an example of.
    above: Option<Above>,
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

#[derive(Clone, Copy, Debug)]
struct Above {
    name: Name,
    end: u32,
}

impl<'s> Grouping<'s> {
    pub(crate) const fn new(source: &'s str, owner: Option<Name>) -> Self {
        Self {
            source,
            owner,
            items: Vec::new(),
            above: None,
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
                let TypeHead { name, params } = self.type_head(tree, head)?;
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
        let example_of = self.example_of(keyword);
        if self.owner.is_some() && example_of.is_none() {
            return Err(SyntaxError::late(
                LateCheck::MethodBlockLine,
                keyword,
                "this `expect` has no method directly above it",
            )
            .help("move it directly below a method's clauses, or out of the method block"));
        }
        self.item(
            keyword,
            Item::Expect(Expect {
                clause: Clause {
                    span: keyword.through(tree[value].span),
                    name: Name(keyword),
                    patterns: Run::empty(),
                    results: Results::unguarded(value),
                },
                example_of,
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
        let ClauseHead { name, arguments } = self.clause_head(tree, head)?;
        if arguments.is_empty() {
            let text = name.text(self.source);
            return Err(if name.is_effect(self.source) {
                SyntaxError::late(
                    LateCheck::ClauseHead,
                    name.0,
                    format!("effect `{text}` needs a parameter"),
                )
                .help(format!("take the host: `{text}(host) -> …`"))
            } else {
                SyntaxError::late(
                    LateCheck::ClauseHead,
                    name.0,
                    format!("function `{text}` needs a parameter"),
                )
                .help(format!("define a value: `{text} = …`"))
            });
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

    fn value(&mut self, tree: &Tree, head: ExprId, value: ExprId) -> Result<(), SyntaxError> {
        let Expr { span, kind } = tree[head];
        let text = span.text(self.source);
        let ExprKind::Name(name) = kind else {
            return Err(SyntaxError::late(
                LateCheck::ClauseHead,
                span,
                format!("function `{text}` needs `->`, not `=`"),
            )
            .help(format!("write `{text} -> …`")));
        };
        if let Some(pure) = text.strip_suffix('!') {
            return Err(SyntaxError::late(
                LateCheck::ClauseHead,
                span,
                format!("value `{text}` cannot be an effect"),
            )
            .help(format!("remove the `!`: `{pure} = …`"))
            .help(format!(
                "define an effect with parameters: `{text}(host) -> …`"
            )));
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
        let TypeHead {
            name,
            params: Some(parameters),
        } = self.type_head(tree, head)?
        else {
            let name = span.text(self.source);
            return Err(SyntaxError::late(
                LateCheck::TypeHead,
                span,
                format!("constraint alias `{name}` needs a parameter"),
            )
            .help(format!("write `{name}(a) = where …`")));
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
            Item::Header(_) => Some("a package header"),
            Item::Import(_) => Some("an import"),
            Item::Exports(_) => Some("an export"),
            Item::Data(_) => Some("a type"),
            Item::Alias(_) => Some("an alias"),
            Item::Constraints(_) => Some("a constraint alias"),
        };
        if let Some(misplaced) = misplaced.filter(|_| self.owner.is_some()) {
            return Err(SyntaxError::late(
                LateCheck::MethodBlockLine,
                span,
                format!("this method block cannot contain {misplaced}"),
            )
            .help("move it out of the block"));
        }
        self.above = match &item {
            Item::Clause(clause) => Some(Above {
                name: clause.name,
                end: clause.span.end,
            }),
            Item::Data(data) => Some(Above {
                name: data.name,
                end: data.span.end,
            }),
            Item::Expect(Expect {
                clause,
                example_of: Some(example),
            }) => Some(Above {
                name: example.name,
                end: clause.span.end,
            }),
            _ => None,
        };
        self.items.push(item);
        Ok(())
    }

    /// An `expect` is an example of the definition directly above it only if
    /// no blank line separates them.
    ///
    /// A comment between them, or the end of a block, does not separate them.
    fn example_of(&self, keyword: Span) -> Option<Example> {
        let Above { name, end } = self.above?;
        let between = Span {
            start: end,
            end: keyword.start,
        }
        .text(self.source);
        let lines: Vec<&str> = between.split('\n').collect();
        // The first piece ends the line above, and the last starts the line
        // of the `expect`.
        let inner = lines.get(1..lines.len() - 1)?;
        inner
            .iter()
            .all(|line| !line.trim().is_empty())
            .then_some(Example {
                owner: self.owner,
                name,
            })
    }

    fn clause_head(&self, tree: &Tree, head: ExprId) -> Result<ClauseHead, SyntaxError> {
        let Expr { span, kind } = tree[head];
        if let ExprKind::Call(callee, arguments) = kind
            && let ExprKind::Name(name) = tree[callee].kind
            && !is_type_name(name, self.source)
        {
            return Ok(ClauseHead { name, arguments });
        }
        let name = span.text(self.source);
        let error = SyntaxError::late(
            LateCheck::ClauseHead,
            span,
            format!("`{name}` needs parameters before its `->`"),
        );
        Err(if name.ends_with('!') {
            error.help(format!("write its parameters: `{name}(host) -> …`"))
        } else {
            error
                .help(format!("define a value: `{name} = …`"))
                .help(format!("define a function: `{name}(x) -> …`"))
        })
    }

    fn type_name(&self, tree: &Tree, expr: ExprId) -> Option<Name> {
        match tree[expr].kind {
            ExprKind::Name(name) if is_type_name(name, self.source) => Some(name),
            _ => None,
        }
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
            let text = span.text(self.source);
            return Err(SyntaxError::late(
                LateCheck::TypeHead,
                span,
                format!("`{text}` is not a type's name"),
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
            _ => {
                let text = span.text(self.source);
                Err(SyntaxError::late(
                    LateCheck::TypeHead,
                    span,
                    format!("`{text}` cannot be a type parameter"),
                )
                .help("write a lowercase name: `a`"))
            }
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
                        format!(
                            "signature `{}` cannot have a method block",
                            name.text(self.source)
                        ),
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
                Err(signature_with_parameters(name, span, self.source))
            }
            _ => self.data(tree, head, typed),
        }
    }

    fn data(&mut self, tree: &mut Tree, head: ExprId, typed: Typed) -> Result<(), SyntaxError> {
        let span = tree[head].span.through(typed.end(tree));
        let TypeHead { name, params } = self.type_head(tree, head)?;
        if let Some(&parameter) = tree[typed.parameters].first() {
            return Err(SyntaxError::late(
                LateCheck::TypeHead,
                tree[parameter].span().through(tree[typed.result].span()),
                format!("type `{}` cannot be a function", name.text(self.source)),
            ));
        }
        if let Some(WhereList { end, .. }) = typed.constraints {
            return Err(SyntaxError::late(
                LateCheck::TypeHead,
                end,
                format!(
                    "type `{}` cannot have `where` constraints",
                    name.text(self.source)
                ),
            )
            .help("move them to the signatures that need them"));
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
        self.above = None;
    }
}

fn signature_with_parameters(name: Name, head: Span, source: &str) -> SyntaxError {
    let parameters = Span {
        start: name.0.end,
        end: head.end,
    };
    let name = name.text(source);
    SyntaxError::late(
        LateCheck::SignatureHead,
        parameters,
        format!("signature `{name}` cannot name parameters"),
    )
    .help(format!("write only the types: `{name} : … -> …`"))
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
            format!("type `{name}` cannot end its tags with `*`"),
        )
        .help("list every tag here, and write `*` in the signatures that take more")),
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
            pattern: pattern(tree, bound, source)?,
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

fn reject_discarded_values(
    tree: &Tree,
    lines: &[Statement],
    source: &str,
) -> Result<(), SyntaxError> {
    for &line in lines {
        let Statement::Value(value) = line else {
            continue;
        };
        if !tree.is_unit_valued(value) && !tree.is_effect_call(value, source) {
            let error = SyntaxError::late(
                LateCheck::DiscardedValue,
                tree[value].span,
                "this expression's result is discarded",
            )
            .label("unused");
            return Err(match tree[value].kind {
                ExprKind::Binary {
                    op: BinaryOp::Equal,
                    left,
                    ..
                } if matches!(tree[left].kind, ExprKind::Name(_)) => error.help(format!(
                    "bind the name with one `=`: `{} = …`",
                    tree[left].span.text(source)
                )),
                _ => error.help("remove the line, or bind the value to a name"),
            });
        }
    }
    Ok(())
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
                    let function = clause.text(source);
                    return Err(SyntaxError::late(
                        LateCheck::ClauseHead,
                        span,
                        format!(
                            "`{function}` is pure, so it cannot take the effect `{}`",
                            name.text(source)
                        ),
                    )
                    .help(format!(
                        "rename `{function}` to `{function}!`, here and where it is called"
                    )));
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
    let not_a_pattern = || {
        let text = span.text(source);
        let error = SyntaxError::late(
            LateCheck::ValueAsPattern,
            span,
            format!("`{text}` is not a pattern"),
        );
        match kind {
            ExprKind::Number(_) => error.help(format!("compare it in a guard: `x if x == {text}`")),
            ExprKind::Call(_, arguments) if arguments.is_empty() && text.starts_with(char::is_uppercase) => {
                error.help("remove the parentheses")
            }
            _ => error.note("a pattern is a name, `_`, a constructor, a literal, a range, a list, a record or a tuple"),
        }
    };
    let constructor = |tree: &mut Tree, qualifier: Option<Name>, name: Name, fields| {
        if !is_type_name(name, source) {
            return Err(not_a_pattern());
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
        ExprKind::Name(name) if name.is_effect(source) => return Err(not_a_pattern()),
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
            _ => return Err(not_a_pattern()),
        },
        ExprKind::Range {
            start: None,
            end: None,
        } => {
            return Err(SyntaxError::late(
                LateCheck::UselessRange,
                span,
                "this range has no start and no end",
            )
            .help("write `_` to match every value"));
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
                let (first, last) = (written(low), written(high));
                return Err(SyntaxError::late(
                    LateCheck::UselessRange,
                    span,
                    format!("range `{first}..{last}` is reversed"),
                )
                .label("this matches nothing")
                .help(format!("write the smaller end first: `{last}..{first}`")));
            }
            Pattern::Range { span, start, end }
        }
        ExprKind::String(parts) => {
            let texts = tree.reserve(parts.len());
            for at in 0..parts.len() {
                match tree.get(parts, at) {
                    StringPart::Text(text) => tree.set(texts, at, text),
                    StringPart::Splice(splice, _) => {
                        return Err(SyntaxError::late(
                            LateCheck::ValueAsPattern,
                            tree[splice].span,
                            "this string pattern cannot contain `${…}`",
                        )
                        .help("name the string, and compare it in a guard"));
                    }
                }
            }
            Pattern::String { span, parts: texts }
        }
        ExprKind::List(elements, rest) => {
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
                    "this list pattern cannot contain a second `*`",
                )
                .note("which elements each `*` matches would be ambiguous"));
            }
            let front = pattern(tree, front, source)?;
            let last = patterns(tree, last, source)?;
            Pattern::Ending { span, front, last }
        }
        ExprKind::Record(fields) => record(tree, span, fields, false, source)?,
        ExprKind::Update(fields, base) => {
            if !matches!(tree[base].kind, ExprKind::Wild) {
                return Err(SyntaxError::late(
                    LateCheck::ValueAsPattern,
                    tree[base].span,
                    "this record pattern cannot name its rest",
                )
                .help("write `*` alone to ignore the other fields: `{x, *}`"));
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
            _ => return Err(not_a_pattern()),
        },
        ExprKind::Member(receiver, name) => match qualifier(tree, receiver) {
            Some(qualifier) => constructor(tree, Some(qualifier), name, Run::empty())?,
            None => return Err(not_a_pattern()),
        },
        ExprKind::Method {
            receiver,
            name,
            arguments: fields,
        } if !fields.is_empty() => match qualifier(tree, receiver) {
            Some(qualifier) => constructor(tree, Some(qualifier), name, fields)?,
            None => return Err(not_a_pattern()),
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
                    "this pattern needs a name before `is`",
                )
                .help("write a name for the whole value: `name is pattern`"));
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
        _ => return Err(not_a_pattern()),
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
        return Err(nested_path(&tree[field.path], source));
    }
    if let Some(field) = tree[fields]
        .iter()
        .find(|field| tree.get(field.path, 0).text(source) == "_")
    {
        return Err(SyntaxError::late(
            LateCheck::ValueAsPattern,
            tree.get(field.path, 0).0,
            "this pattern cannot match a field named `_`",
        )
        .help("name the field, or match the fields not named with `*`"));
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

fn nested_path(path: &[Name], source: &str) -> SyntaxError {
    let (last, outer) = path.split_last().expect("a field has a name");
    let nested = outer
        .iter()
        .rev()
        .fold(last.text(source).to_owned(), |inner, name| {
            format!("{}: {{{inner}, *}}", name.text(source))
        });
    let span = path[0].0.through(last.0);
    SyntaxError::late(
        LateCheck::ValueAsPattern,
        span,
        "this pattern cannot name a field of a field",
    )
    .help(format!("write a pattern inside the pattern: `{nested}`"))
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
        ExprKind::Block(lines) => lines_expressions(tree, &tree[lines], source),
        _ => expression(tree, body, source, Placement::Whole),
    }
}

fn lines_expressions(tree: &Tree, lines: &[Statement], source: &str) -> Result<(), SyntaxError> {
    let first_return = lines.iter().position(|line| line.is_early_return());
    let (bound, result) = match (first_return, lines.split_last()) {
        (Some(first_return), _) => (&lines[..first_return], None),
        (None, Some((&Statement::Value(result), before))) => (before, Some(result)),
        (None, _) => (lines, None),
    };
    reject_discarded_values(tree, bound, source)?;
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
        expression(tree, condition, source, Placement::Inner)?;
        return_expressions(tree, early_return, source)?;
        return lines_expressions(tree, &lines[first_return + 1..], source);
    }
    result.map_or(Ok(()), |result| {
        expression(tree, result, source, Placement::Whole)
    })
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
            "`_` is a pattern, not a value",
        )),
        ExprKind::Equal(_) => {
            let text = span.text(source);
            Err(SyntaxError::late(
                LateCheck::PatternAsValue,
                span,
                format!("`{text}` is a pattern, not a value"),
            )
            .help(format!(
                "write a value on both sides to compare: `value == {}`",
                text.trim_start_matches("==")
            )))
        }
        ExprKind::Range { .. } => Err(SyntaxError::late(
            LateCheck::PatternAsValue,
            span,
            format!("`{}` is a pattern, not a value", span.text(source)),
        )),
        ExprKind::List(_, Some(copied)) | ExprKind::Spread(copied)
            if matches!(tree[front(tree, copied)].kind, ExprKind::Wild) =>
        {
            Err(SyntaxError::late(
                LateCheck::PatternAsValue,
                tree[front(tree, copied)].span,
                "this `*` needs a list after it",
            )
            .help("write the list to copy: `[x, *list]`"))
        }
        ExprKind::Update(_, base) if matches!(tree[base].kind, ExprKind::Wild) => {
            Err(SyntaxError::late(
                LateCheck::PatternAsValue,
                tree[base].span,
                "this `*` needs a record after it",
            )
            .help("write the record to copy: `{x: 1, *record}`"))
        }
        ExprKind::Lambda(_, body) | ExprKind::Section(body) => {
            expression(tree, body, source, Placement::Whole)
        }
        ExprKind::Paren(inner) => expression(tree, inner, source, whole),
        ExprKind::Block(lines) => lines_expressions(tree, &tree[lines], source),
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
            "these arms need a value to match",
        )
        .help("write the value and `is` before them: `value is (pattern then result …)`")),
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
                        "this arm cannot return early from inside an expression",
                    )
                    .help("bind the result of the `is` on its own line, and use its name here")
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
            "this `return` needs a condition",
        )
        .help("return early on a line of its own: `if condition return …`")),
        _ => tree.try_for_each_child(expr, |inner| {
            expression(tree, inner, source, Placement::Inner)
        }),
    }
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
    let grouped = match tree[test].kind {
        ExprKind::Is(value, pattern) => format!(
            "{} is ({} | {})",
            tree[value].span.text(source),
            tree[pattern].span().text(source),
            tag.text(source)
        ),
        _ => "x is (A | B)".to_owned(),
    };
    SyntaxError::late(
        LateCheck::UngroupedAlternative,
        tag,
        "this alternative is outside the `is` before it",
    )
    .label("this is read as a condition")
    .help(format!("group the alternatives: `{grouped}`"))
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
        _ => Err(SyntaxError::late(
            LateCheck::ReturnInsideExpression,
            tree[early_return].span,
            "this early return needs `return` and a value",
        )),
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
    expression(tree, guard, source, Placement::Inner)
}

/// A step is a `?` or an effect's call, which a reader counts on running
/// where it is written: one may stand anywhere in an expression but where
/// it might be skipped.
#[derive(Clone, Copy)]
enum Step {
    Try(Span),
    Effect(Span, Name),
}

/// Where a step might be skipped, and so may not stand.
#[derive(Clone, Copy)]
enum Skipped {
    /// The right of `&` or `|`, which on `Bool` runs only where the left
    /// does not decide.
    RightSide,
    /// A clause's guard, tried only where the patterns before it match.
    ClauseGuard,
    /// An arm's guard, tried only where its pattern matches.
    ArmGuard,
}

impl Step {
    fn skipped(self, place: Skipped, source: &str) -> SyntaxError {
        let (span, message, help) = match self {
            Self::Try(span) => {
                let (message, help) = match place {
                    Skipped::RightSide => (
                        "`?` cannot return early from the right side of `&` or `|`",
                        "bind the value with `?` on the line above, and use its name here",
                    ),
                    Skipped::ClauseGuard => (
                        "this guard cannot return early with `?`",
                        "match the `Result` in the clause's body",
                    ),
                    Skipped::ArmGuard => (
                        "this guard cannot return early with `?`",
                        "bind the value with `?` above the `is`, and use its name here",
                    ),
                };
                (span, message.to_owned(), help)
            }
            Self::Effect(span, name) => {
                let name = name.text(source);
                let (message, help) = match place {
                    Skipped::RightSide => (
                        format!("effect `{name}` cannot run on the right side of `&` or `|`"),
                        "call it on the line above, and use its result here",
                    ),
                    Skipped::ClauseGuard => (
                        format!("effect `{name}` cannot run in a guard"),
                        "call it in the clause's body, and test its result there",
                    ),
                    Skipped::ArmGuard => (
                        format!("effect `{name}` cannot run in a guard"),
                        "call it above the `is`, and use its result here",
                    ),
                };
                (span, message, help)
            }
        };
        SyntaxError::late(LateCheck::SkippedStep, span, message)
            .note(place.why())
            .help(help)
    }
}

impl Skipped {
    const fn why(self) -> &'static str {
        match self {
            Self::RightSide => "this side runs only where the left does not decide",
            Self::ClauseGuard | Self::ArmGuard => {
                "a guard runs only where the patterns before it match"
            }
        }
    }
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
