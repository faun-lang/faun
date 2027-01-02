//! The types of patterns, expressions and the lines of a block.
use super::terms::{Head, Kind, T, TagConflict, Term, Terms};
use super::{Constraint, Infer};
use crate::{index::Trace, standard::ty};
use faun_syntax::ast::{
    self, BinaryOp, ExprId, ExprKind, Field, NumeralKind, Pattern, PatternId, Results, Run,
    Statement, UnaryOp,
};

/// The body that inference is reading.
pub(super) struct Body<'a> {
    /// The enclosing type of a method or an expectation.
    pub(super) owner: Option<u32>,
    pub(super) literals: Vec<(u32, T)>,
    pub(super) empties: Vec<(u32, T)>,
    pub(super) file: usize,
    pub(super) source: &'a str,
    pub(super) tree: &'a ast::Tree,
    pub(super) level: u32,
    pub(super) locals: Vec<(&'a str, T)>,
    /// Earlier locals belong to a different block and cannot be rebound.
    outer: usize,
    /// While reading a binding pattern, the locals and expression before it.
    update: Option<(usize, ExprId)>,
    /// What `return` and `?` leave with.
    pub(super) result: T,
    /// Whether a signature gives the result, so that a value can have fewer tags.
    pub(super) signed: bool,
    /// The type variables of the signature, and what its `where` says about them.
    pub(super) names: Vec<(&'a str, T)>,
    pub(super) bounds: std::rc::Rc<[Constraint<'a>]>,
    /// What waits for a type, and the use of a definition that it comes from.
    pub(super) constraints: Vec<(Constraint<'a>, u32)>,
    /// The sets with a pattern for one tag, and the types with a pattern for any
    /// value.
    tested: Vec<T>,
    any: Vec<T>,
    /// The expression being read, and the first error.
    pub(super) at: ast::Span,
    pub(super) error: Option<(ast::Span, String)>,
    /// The numbers, and the arithmetic that can be on them.
    pub(super) numbers: Vec<(ExprId, T)>,
}

impl<'a> Body<'a> {
    pub(super) fn new(
        owner: Option<u32>,
        file: usize,
        source: &'a str,
        tree: &'a ast::Tree,
    ) -> Self {
        Self {
            owner,
            literals: Vec::new(),
            empties: Vec::new(),
            file,
            source,
            tree,
            level: 1,
            locals: Vec::new(),
            outer: 0,
            update: None,
            result: Terms::CLOSED,
            signed: false,
            names: Vec::new(),
            bounds: [].into(),
            constraints: Vec::new(),
            tested: Vec::new(),
            any: Vec::new(),
            at: ast::Span::default(),
            error: None,
            numbers: Vec::new(),
        }
    }
}

impl<'a> Infer<'a> {
    pub(super) fn fresh(&mut self) -> T {
        self.variable(Kind::Value)
    }

    pub(super) fn argument(&mut self) -> T {
        self.variable(Kind::Any)
    }

    fn variable(&mut self, kind: Kind) -> T {
        self.terms.add(Term::Variable(self.body.level, kind))
    }

    pub(super) fn library(&mut self, name: &'static str, args: &[T]) -> T {
        match self.library_type(name) {
            Some(id) => self.terms.apply(Head::Named(id), args),
            None => self.fresh(),
        }
    }

    fn unit(&mut self) -> T {
        self.terms.record(&[], Terms::CLOSED)
    }

    fn list(&mut self, item: T) -> T {
        self.library(ty::LIST, &[item])
    }

    fn test(&mut self, a: T, b: T) {
        // A method such as List.get can add errors to the value being tested.
        if !self.body.constraints.is_empty() {
            self.solve();
        }
        self.terms.testing = true;
        self.equate(a, b);
        self.terms.testing = false;
    }

    /// Two types of one value.
    pub(super) fn equate(&mut self, a: T, b: T) {
        self.terms.mismatch = None;
        self.terms.conflict = None;
        if self.terms.unify(a, b).is_none() {
            let (a, b) = self.terms.mismatch.unwrap_or((a, b));
            let reason = self.mismatch(a, b);
            if let Some(conflict) = self.terms.conflict {
                let message = match conflict {
                    TagConflict::Fields(name) => {
                        format!("incompatible fields of `{name}` ({reason})")
                    }
                    TagConflict::Missing => reason,
                };
                self.conflict
                    .get_or_insert_with(|| (self.body.file, self.body.at, message.clone()));
                return self.fail(message);
            }
            self.fail(reason);
        }
    }

    pub(super) fn fail(&mut self, message: impl Into<String>) {
        let at = self.body.at;
        self.body.error.get_or_insert_with(|| (at, message.into()));
    }

    /// The type of two paths that meet. One that never ends has the other's type.
    fn join(&mut self, a: T, b: T) -> T {
        if self.terms.never(a) {
            return b;
        }
        if !self.terms.never(b) {
            self.equate(a, b);
        }
        a
    }

    // Patterns.

    pub(super) fn pattern(&mut self, id: PatternId, t: T) {
        let outer = std::mem::replace(&mut self.body.at, self.body.tree[id].span());
        self.match_pattern(id, t);
        self.body.at = outer;
    }

    #[expect(
        clippy::too_many_lines,
        reason = "each kind of pattern has a short arm"
    )]
    fn match_pattern(&mut self, id: PatternId, t: T) {
        let (tree, source) = (self.body.tree, self.body.source);
        match tree[id] {
            Pattern::Wild(_) => self.body.any.push(t),
            Pattern::Bind(name) => {
                self.body.any.push(t);
                self.bind(name.text(source), t);
            }
            Pattern::Constructor {
                qualifier,
                name,
                fields,
                ..
            } => self.constructor_pattern(qualifier, name, fields, t),
            Pattern::Number {
                numeral, negative, ..
            } => {
                let number = self.number(numeral.kind, negative);
                self.equate(t, number);
            }
            Pattern::Range { start, end, .. } => {
                for bound in [start, end].into_iter().flatten() {
                    let number = self.number(bound.numeral.kind, bound.negative);
                    self.equate(t, number);
                }
            }
            Pattern::List { elements, rest, .. } => {
                let item = self.fresh();
                let list = self.list(item);
                self.equate(t, list);
                self.patterns(elements, item);
                if let Some(rest) = rest {
                    self.pattern(rest, list);
                }
            }
            Pattern::Ending { front, last, .. } => {
                let item = self.fresh();
                let list = self.list(item);
                self.equate(t, list);
                self.pattern(front, list);
                self.patterns(last, item);
            }
            Pattern::Record { fields, open, .. } => self.record_pattern(fields, open, t),
            Pattern::Tuple { members, .. } => {
                let types: Vec<_> = tree[members].iter().map(|_| self.fresh()).collect();
                let tuple = self.terms.apply(Head::Tuple, &types);
                self.equate(t, tuple);
                for (&member, t) in tree[members].iter().zip(types) {
                    self.pattern(member, t);
                }
            }
            Pattern::String { .. } => {
                let text = self.library(ty::STR, &[]);
                self.equate(t, text);
            }
            Pattern::Equal { name, .. } => {
                let other = self.name(name.text(source));
                self.equate(t, other);
            }
            Pattern::As { name, pattern, .. } => {
                self.bind(name.text(source), t);
                self.pattern(pattern, t);
            }
            Pattern::Or { alternatives, .. } => self.alternatives(alternatives, t),
            Pattern::Paren { pattern, .. } => self.pattern(pattern, t),
        }
    }

    fn patterns(&mut self, all: Run<PatternId>, t: T) {
        for &id in &self.body.tree[all] {
            self.pattern(id, t);
        }
    }

    /// `A(n) | B(n)`, whose alternatives bind the same names.
    fn alternatives(&mut self, all: Run<PatternId>, t: T) {
        let start = self.body.locals.len();
        let mut first = vec![];
        for (i, &id) in self.body.tree[all].iter().enumerate() {
            self.pattern(id, t);
            let mut bound = self.body.locals.split_off(start);
            bound.sort_unstable_by_key(|b| b.0);
            if i == 0 {
                first = bound;
                continue;
            }
            if first.iter().map(|n| n.0).ne(bound.iter().map(|n| n.0)) {
                self.fail("alternatives must bind the same names");
            }
            for (&(_, a), (_, b)) in first.iter().zip(bound) {
                self.equate(a, b);
            }
        }
        self.body.locals.extend(first);
    }

    fn record_pattern(&mut self, fields: Run<ast::PatternField>, open: bool, t: T) {
        let (tree, source) = (self.body.tree, self.body.source);
        let types: Vec<_> = tree[fields].iter().map(|_| self.fresh()).collect();
        let row = tree[fields].iter().zip(&types);
        let row: Vec<_> = row.map(|(f, &t)| (f.name.text(source), t)).collect();
        let rest = if open { self.fresh() } else { Terms::CLOSED };
        let record = self.terms.record(&row, rest);
        self.equate(t, record);
        for (field, t) in tree[fields].iter().zip(types) {
            self.pattern(field.pattern, t);
        }
    }

    fn constructor_pattern(
        &mut self,
        qualifier: Option<ast::Name>,
        name: ast::Name,
        fields: Run<PatternId>,
        t: T,
    ) {
        let (tree, source) = (self.body.tree, self.body.source);
        let qualifier = qualifier.map(|q| q.text(source));
        let (at, name) = (name.0.start, name.text(source));
        let types = if let Some((ty, types)) = self.constructor(qualifier, name) {
            self.equate(t, ty);
            types
        } else {
            let types: Vec<_> = tree[fields].iter().map(|_| self.fresh()).collect();
            let tags = self.tag(name, &types);
            self.test(t, tags);
            self.body.tested.push(t);
            self.body.empties.push((at, t));
            types
        };
        if types.len() != tree[fields].len() {
            self.fail("wrong number of fields");
        }
        for (&field, t) in tree[fields].iter().zip(types) {
            self.pattern(field, t);
        }
    }

    /// A match without a pattern for any value covers every tag there is.
    fn close(&mut self, (tested, any): (usize, usize)) {
        let mut any = self.body.any.split_off(any);
        let mut next = 0;
        while let Some(&t) = any.get(next) {
            // A pattern for any tuple is one for any of its members.
            next += 1;
            let t = self.terms.find(t);
            if let Term::Apply(Head::Tuple, members) = self.terms.get(t) {
                any.extend_from_slice(&self.terms[members]);
            }
        }
        for set in self.body.tested.split_off(tested) {
            let root = self.terms.find(set);
            if any.iter().any(|&t| self.terms.find(t) == root) {
                continue;
            }
            let (_, rest) = self.terms.row(set);
            if self.terms.tail(rest) {
                self.fail("an open row needs a catch-all pattern");
            } else if self.terms.variable(rest).is_some() {
                self.equate(rest, Terms::CLOSED);
            }
        }
    }

    const fn marks(&self) -> (usize, usize) {
        (self.body.tested.len(), self.body.any.len())
    }

    // Results.

    /// A clause for each list of patterns, over the same parameters.
    pub(super) fn clauses(&mut self, clauses: &[ast::Clause], parameters: &[T]) {
        let tree = self.body.tree;
        let marks = self.marks();
        for clause in clauses {
            let any = self.body.any.len();
            for (&pattern, &t) in tree[clause.patterns].iter().zip(parameters) {
                self.pattern(pattern, t);
            }
            self.results(clause.results, any, None);
            self.body.locals.clear();
        }
        self.close(marks);
    }

    /// The results of a clause, or of an arm if there is a type to `join`.
    fn results(&mut self, results: Results, any: usize, mut join: Option<T>) -> Option<T> {
        let tree = self.body.tree;
        let start = self.body.locals.len();
        let returns = join.is_none();
        if results.otherwise.is_none() {
            // The next clause can still get any value.
            self.body.any.truncate(any);
        }
        let mut add = |infer: &mut Self, id: ExprId| {
            if returns {
                infer.returned(id);
            } else {
                let t = infer.expr(id);
                join = join.map(|j| infer.join(j, t));
            }
        };
        for guarded in &tree[results.guarded] {
            let test = self.expr(guarded.condition);
            let bool = self.library(ty::BOOL, &[]);
            self.equate(test, bool);
            add(self, guarded.result);
            self.body.locals.truncate(start);
        }
        if let Some(id) = results.otherwise {
            add(self, id);
        }
        join
    }

    fn arms(&mut self, value: ExprId, arms: Run<ast::Arm>, mut join: Option<T>) -> Option<T> {
        let t = self.expr(value);
        let marks = self.marks();
        let locals = self.body.locals.len();
        for arm in &self.body.tree[arms] {
            let any = self.body.any.len();
            self.pattern(arm.pattern, t);
            join = self.results(arm.results, any, join);
            self.body.locals.truncate(locals);
        }
        self.close(marks);
        join
    }

    /// A value that the body returns. Each path is checked on its own.
    fn returned(&mut self, id: ExprId) {
        let tree = self.body.tree;
        self.body.at = tree[id].span;
        let outer = self.body.outer;
        let start = self.body.locals.len();
        match tree[id].kind {
            ExprKind::Paren(inner) | ExprKind::Return(inner) => return self.returned(inner),
            ExprKind::If { condition, yes, no } => {
                self.body.outer = start;
                self.condition(condition);
                self.returned(yes);
                self.body.locals.truncate(start);
                self.returned(no);
            }
            ExprKind::Match(value, arms) => {
                self.body.outer = start;
                self.arms(value, arms, None);
            }
            ExprKind::Block(lines) => {
                if let Some(Statement::Value(last)) = self.lines(lines) {
                    self.returned(last);
                } else {
                    let unit = self.unit();
                    self.flow(unit, self.body.result);
                }
            }
            _ => {
                let t = self.value(id);
                self.flow(t, self.body.result);
            }
        }
        self.body.outer = outer;
        self.body.locals.truncate(start);
    }

    /// Give a value to a place that can have more tags, if a signature names them.
    fn flow(&mut self, from: T, to: T) {
        if self.terms.never(from) {
            return;
        }
        if !self.body.signed {
            return self.equate(to, from);
        }
        match (self.terms.get(from), self.terms.get(to)) {
            (Term::Apply(Head::Named(a), xs), Term::Apply(Head::Named(b), ys))
                if a == b && xs.len() == 2 && self.is_result(a) =>
            {
                for (x, y) in xs.range().zip(ys.range()) {
                    self.flow(self.terms.part(x), self.terms.part(y));
                }
            }
            (Term::Tags(..), Term::Tags(..)) => {
                let ((ours, end), (theirs, rest)) = (self.terms.row(from), self.terms.row(to));
                if rest != Terms::CLOSED || end != rest {
                    return self.equate(to, from);
                }
                for (name, types) in ours {
                    let Some((_, others)) = theirs.iter().find(|t| t.0 == name) else {
                        return self.fail(format!("result has no tag `{name}`"));
                    };
                    if types.len() != others.len() {
                        return self.fail(format!("wrong number of fields in `{name}`"));
                    }
                    for (x, y) in types.range().zip(others.range()) {
                        self.equate(self.terms.part(x), self.terms.part(y));
                    }
                }
            }
            _ => self.equate(to, from),
        }
    }

    pub(super) fn is_result(&self, id: u32) -> bool {
        let ty = &self.types[crate::wide(id)];
        ty.file.is_none() && ty.name == ty::RESULT
    }

    fn bind(&mut self, name: &'a str, t: T) {
        if let Some(old) = self.body.locals.iter().rposition(|p| p.0 == name)
            && !self.updates(old, name)
        {
            self.fail(format!("duplicate binding {name}"));
        }
        self.body.locals.push((name, t));
    }

    fn updates(&self, old: usize, name: &str) -> bool {
        let Some((start, value)) = self.body.update else {
            return false;
        };
        if old < self.body.outer || old >= start {
            return false;
        }
        let file = self.files[self.body.file].file.index;
        let span = self.body.tree[value].span;
        let start = file.tokens.partition_point(|t| t.start < span.start);
        let end = file.tokens.partition_point(|t| t.start < span.end);
        file.reads(&file.tokens[start..end]).any(|n| n == name)
    }

    fn binding(&mut self, pattern: PatternId, value: ExprId) {
        let locals = self.body.locals.len();
        let outer = std::mem::replace(&mut self.body.outer, locals);
        let t = self.stored(value);
        self.body.outer = outer;
        self.body.locals.truncate(locals);
        self.body.update = Some((locals, value));
        self.pattern(pattern, t);
        self.body.update = None;
    }

    /// Read every line but the last, and return that one if it is a value.
    fn lines(&mut self, lines: Run<Statement>) -> Option<Statement> {
        let lines = &self.body.tree[lines];
        for (i, &line) in lines.iter().enumerate() {
            let locals = self.body.locals.len();
            match line {
                Statement::Value(_) if i + 1 == lines.len() => return Some(line),
                Statement::Value(value) => _ = self.expr(value),
                Statement::Binding { pattern, value } => {
                    self.binding(pattern, value);
                }
                Statement::Else {
                    condition,
                    early_return,
                    ..
                } => {
                    self.condition(condition);
                    let names = self.body.locals.split_off(locals);
                    self.returned(early_return);
                    self.body.locals.extend(names);
                }
                Statement::If {
                    condition,
                    early_return,
                    ..
                } => {
                    self.condition(condition);
                    self.returned(early_return);
                    self.body.locals.truncate(locals);
                }
            }
        }
        None
    }

    fn condition(&mut self, id: ExprId) {
        let test = self.expr(id);
        let bool = self.library(ty::BOOL, &[]);
        self.equate(test, bool);
    }

    // Expressions.

    fn stored(&mut self, id: ExprId) -> T {
        let t = self.expr(id);
        match self.terms.get(t) {
            Term::Variable(level, Kind::Any) => {
                let root = self.terms.find(t);
                self.terms.set(root, Term::Variable(level, Kind::Value));
            }
            Term::Apply(Head::Function, _) => {
                self.body.at = self.body.tree[id].span;
                self.fail("a function cannot be used as a value");
            }
            _ => (),
        }
        t
    }

    fn exprs(&mut self, ids: Run<ExprId>) -> Vec<T> {
        let ids = self.body.tree[ids].iter();
        ids.map(|&id| self.stored(id)).collect()
    }

    /// The arguments of a call. One such as `Malformed` can be a tag or make one.
    pub(super) fn arguments(&mut self, ids: Run<ExprId>) -> Vec<T> {
        let ids = self.body.tree[ids].iter();
        let types = ids.map(|&id| match self.tag_name(id) {
            Some(name) => {
                let ty = self.argument();
                self.require(Constraint::Tag { name, ty });
                let at = self.body.tree[id].span.start;
                self.body.empties.push((at, ty));
                ty
            }
            None => self.value(id),
        });
        types.collect()
    }

    /// Keep the type of a literal passed to a call, stored in a list or
    /// returned from a body. Sorting a list can need it before a later use
    /// says whether the items are signed.
    pub(super) fn value(&mut self, id: ExprId) -> T {
        let t = self.expr(id);
        // Only follow blocks in a value position. A block in arithmetic
        // can still be an exact numeral, even if its type is known.
        let tree = self.body.tree;
        let mut literal = tree.bare(id);
        while let ExprKind::Block(lines) = tree[literal].kind
            && let Some(Statement::Value(last)) = tree[lines].last()
        {
            literal = tree.bare(*last);
        }
        let ast::Expr { kind, span } = tree[literal];
        if matches!(kind, ExprKind::Number(n) if n.kind != NumeralKind::Decimal) {
            self.body.literals.push((span.start, t));
        }
        t
    }

    fn number(&mut self, kind: NumeralKind, negative: bool) -> T {
        match kind {
            NumeralKind::Decimal => self.library(ty::F64, &[]),
            _ if negative => self.variable(Kind::Negative),
            _ => self.variable(Kind::Numeral),
        }
    }

    pub(super) fn expr(&mut self, id: ExprId) -> T {
        let outer = std::mem::replace(&mut self.body.at, self.body.tree[id].span);
        let t = self.expression(id);
        if matches!(
            self.body.tree[id].kind,
            ExprKind::Number(_) | ExprKind::Binary { .. }
        ) {
            self.body.numbers.push((id, t));
        }
        let ast::Expr { kind, span } = self.body.tree[id];
        let written = match kind {
            ExprKind::List(items, None) => items.is_empty(),
            ExprKind::Record(_) => true,
            ExprKind::Call(f, _) => match self.terms.get(t) {
                Term::Record(..) => matches!(self.body.tree[f].kind, ExprKind::Name(_)),
                Term::Tags(..) => true,
                _ => false,
            },
            ExprKind::Name(_) => matches!(self.terms.get(t), Term::Tags(..)),
            ExprKind::Member(owner, _) => matches!(
                self.body.tree[owner].kind,
                ExprKind::Name(name) if name.text(self.body.source).starts_with(char::is_uppercase)
            ),
            _ => false,
        };
        if written {
            self.body.empties.push((span.start, t));
        }
        self.body.at = outer;
        t
    }

    #[expect(
        clippy::too_many_lines,
        reason = "each kind of expression has a short arm"
    )]
    fn expression(&mut self, id: ExprId) -> T {
        let (tree, source) = (self.body.tree, self.body.source);
        match tree[id].kind {
            ExprKind::Name(name) => self.name(name.text(source)),
            ExprKind::Number(n) => self.number(n.kind, false),
            ExprKind::String(parts) => {
                for part in &tree[parts] {
                    if let ast::StringPart::Interpolation(value) = *part {
                        self.printable(value);
                    }
                }
                self.library(ty::STR, &[])
            }
            ExprKind::List(items, rest) => self.list_of(items, rest),
            ExprKind::Ending(front, last) => self.list_of(last, Some(front)),
            ExprKind::Spread(inner) | ExprKind::Paren(inner) => self.expr(inner),
            ExprKind::Record(fields) => self.record(fields),
            ExprKind::Update(fields, base) => self.update(fields, base),
            ExprKind::Tuple(members) => {
                let members = self.exprs(members);
                self.terms.apply(Head::Tuple, &members)
            }
            ExprKind::Lambda(parameters, body) => {
                let types: Vec<_> = tree[parameters].iter().map(|_| self.argument()).collect();
                self.lambda(&types, |infer| {
                    for (&p, &t) in tree[parameters].iter().zip(&types) {
                        infer.pattern(p, t);
                    }
                    infer.returned(body);
                })
            }
            ExprKind::Section(body) => {
                let old = self.argument();
                self.lambda(&[old], |infer| {
                    infer.body.locals.push((".", old));
                    infer.returned(body);
                })
            }
            ExprKind::Call(function, args) => self.call(function, args),
            ExprKind::Build { function, record } => self.builder(function, record),
            ExprKind::Member(value, name) => self.member(value, name.text(source)),
            ExprKind::Method {
                receiver,
                name,
                arguments,
            } => self.method(receiver, name.text(source), arguments),
            ExprKind::Unary(op, value) => self.unary(op, value),
            ExprKind::Binary { op, left, right } => self.binary(op, left, right),
            ExprKind::Try(value) => self.attempt(value),
            ExprKind::Return(value) => {
                self.returned(value);
                self.terms.nothing()
            }
            ExprKind::Is(value, pattern) => {
                let t = self.expr(value);
                let marks = self.marks();
                self.pattern(pattern, t);
                self.body.tested.truncate(marks.0);
                self.body.any.truncate(marks.1);
                self.library(ty::BOOL, &[])
            }
            ExprKind::If { .. } | ExprKind::Match(..) | ExprKind::Block(_) => self.branches(id),
            ExprKind::Arms(_) | ExprKind::Wild | ExprKind::Equal(_) | ExprKind::Range { .. } => {
                self.fresh()
            }
        }
    }

    fn branches(&mut self, id: ExprId) -> T {
        let tree = self.body.tree;
        let outer = self.body.outer;
        let start = self.body.locals.len();
        let t = match tree[id].kind {
            ExprKind::If { condition, yes, no } => {
                self.body.outer = start;
                self.condition(condition);
                let yes = self.expr(yes);
                self.body.locals.truncate(start);
                let no = self.expr(no);
                self.join(yes, no)
            }
            ExprKind::Match(value, arms) => {
                self.body.outer = start;
                let never = self.terms.nothing();
                self.arms(value, arms, Some(never)).unwrap_or(never)
            }
            ExprKind::Block(lines) => match self.lines(lines) {
                Some(Statement::Value(last)) => self.expr(last),
                _ => self.unit(),
            },
            _ => self.fresh(),
        };
        self.body.outer = outer;
        self.body.locals.truncate(start);
        t
    }

    /// The type of a function whose body returns on its own.
    fn lambda(&mut self, parameters: &[T], read: impl FnOnce(&mut Self)) -> T {
        let result = self.fresh();
        let outer = std::mem::replace(&mut self.body.result, result);
        let signed = std::mem::replace(&mut self.body.signed, false);
        let (locals, marks) = (self.body.locals.len(), self.marks());
        let base = std::mem::replace(&mut self.body.outer, locals);
        read(self);
        self.body.outer = base;
        self.close(marks);
        self.body.locals.truncate(locals);
        (self.body.result, self.body.signed) = (outer, signed);
        let all: Vec<_> = parameters.iter().copied().chain([result]).collect();
        self.terms.apply(Head::Function, &all)
    }

    /// `[a, b, *rest]`, or a part of `[*front, a, *rest]`.
    fn list_of(&mut self, items: Run<ExprId>, rest: Option<ExprId>) -> T {
        let tree = self.body.tree;
        let mut item = self.fresh();
        let mut lists: Vec<_> = rest.into_iter().collect();
        for &id in &tree[items] {
            if let ExprKind::Spread(inner) = tree[id].kind {
                lists.push(inner);
            } else {
                let t = self.value(id);
                item = self.join(t, item);
            }
        }
        let list = self.list(item);
        for id in lists {
            let t = self.expr(id);
            self.equate(t, list);
        }
        list
    }

    fn record(&mut self, fields: Run<Field>) -> T {
        let (tree, source) = (self.body.tree, self.body.source);
        let fields = tree[fields].iter().filter_map(|f| {
            let t = self.stored(f.value);
            Some((tree[f.path].first()?.text(source), t))
        });
        let fields: Vec<_> = fields.collect();
        self.terms.record(&fields, Terms::CLOSED)
    }

    fn update(&mut self, fields: Run<Field>, base: ExprId) -> T {
        let (tree, source) = (self.body.tree, self.body.source);
        let base = self.expr(base);
        let fields = &tree[fields];
        for (i, field) in fields.iter().enumerate() {
            // Two paths cannot replace the same field or one of its parents.
            let path = &tree[field.path];
            if fields[..i].iter().any(|other| {
                path.iter()
                    .zip(&tree[other.path])
                    .all(|(a, b)| a.text(source) == b.text(source))
            }) {
                self.fail("overlapping fields in a record update");
            }
            let mut t = base;
            for name in path {
                t = self.field(t, name.text(source));
            }
            let locals = self.body.locals.len();
            if field.reads_old {
                self.body.locals.push((".", t));
            }
            let value = self.expr(field.value);
            self.body.locals.truncate(locals);
            self.equate(t, value);
        }
        let result = self.fresh();
        self.require(Constraint::Copy { base, result });
        result
    }

    fn field(&mut self, of: T, name: &'a str) -> T {
        let ty = self.fresh();
        self.require(Constraint::Field { of, name, ty });
        ty
    }

    /// Call a function of a known type, or of one that the call decides.
    pub(super) fn applied(&mut self, function: T, args: &[T]) -> T {
        let result = self.fresh();
        let all: Vec<_> = args.iter().copied().chain([result]).collect();
        let call = self.terms.apply(Head::Function, &all);
        self.equate(function, call);
        result
    }

    fn printable(&mut self, value: ExprId) -> T {
        let t = self.expr(value);
        let shown = self.method_of(t, "inspect", &[t]);
        let text = self.library(ty::STR, &[]);
        self.equate(shown, text);
        t
    }

    fn call(&mut self, function: ExprId, args: Run<ExprId>) -> T {
        let (tree, source) = (self.body.tree, self.body.source);
        if let ExprKind::Name(name) = tree[function].kind
            && let [form @ .., value] = &tree[args]
            && name.text(source) == "dbg"
        {
            let added = self.files[self.body.file].file.index.trace == Trace::Parts;
            if form.is_empty() || added {
                let locals = self.body.locals.len();
                let t = if form.is_empty() {
                    self.printable(*value)
                } else {
                    self.expr(*value)
                };
                // `dbg(r is Ok(x))` binds no names for the code after it.
                self.body.locals.truncate(locals);
                return t;
            }
        }
        if let Some(name) = self.tag_name(function) {
            let args = self.exprs(args);
            return self.tag(name, &args);
        }
        // A constructor stores each argument. A bare tag in a field is a value.
        let constructor = matches!(tree[function].kind, ExprKind::Name(n)
            if n.text(source).starts_with(char::is_uppercase));
        let args = if constructor {
            tree[args].iter().map(|&id| self.value(id)).collect()
        } else {
            self.arguments(args)
        };
        let function = self.expr(function);
        self.applied(function, &args)
    }

    pub(super) fn tag(&mut self, name: &'a str, fields: &[T]) -> T {
        let rest = self.fresh();
        let tag = (name, self.terms.list(fields));
        self.terms.tags(&[tag], rest, false)
    }

    /// The name of `Malformed` in `Malformed(3)`, if no type declares it.
    fn tag_name(&mut self, function: ExprId) -> Option<&'a str> {
        let ExprKind::Name(name) = self.body.tree[function].kind else {
            return None;
        };
        let name = name.text(self.body.source);
        let tag = name.starts_with(char::is_uppercase) && self.constructor(None, name).is_none();
        tag.then_some(name)
    }

    /// `f.{a: x, b: y}`, which combines the fields in order.
    fn builder(&mut self, function: ExprId, record: ExprId) -> T {
        let (tree, source) = (self.body.tree, self.body.source);
        let ExprKind::Record(fields) = tree[record].kind else {
            return self.fresh();
        };
        let mut so_far = None;
        let mut row = Vec::new();
        let last = fields.len().saturating_sub(1);
        for (i, field) in tree[fields].iter().enumerate() {
            let value = self.expr(field.value);
            let name = tree[field.path].first().map_or("_", |n| n.text(source));
            let Some(before) = so_far else {
                so_far = Some(value);
                row.push((name, self.fresh()));
                continue;
            };
            let (a, b) = (if i == 1 { row[0].1 } else { self.fresh() }, self.fresh());
            row.push((name, b));
            let c = if i == last {
                row.retain(|f| f.0 != "_");
                self.terms.record(&row, Terms::CLOSED)
            } else {
                self.fresh()
            };
            let with = self.terms.apply(Head::Function, &[a, b, c]);
            let function = self.expr(function);
            so_far = Some(self.applied(function, &[before, value, with]));
        }
        if fields.len() < 2 {
            self.fail("a record builder needs two fields or more");
        }
        so_far.unwrap_or_else(|| self.fresh())
    }

    fn unary(&mut self, op: UnaryOp, value: ExprId) -> T {
        let t = self.expr(value);
        if let (UnaryOp::Negate, Some((level, _))) = (op, self.terms.variable(t))
            && matches!(
                self.body.tree[self.body.tree.bare(value)].kind,
                ExprKind::Number(_)
            )
        {
            self.terms.set(t, Term::Variable(level, Kind::Negative));
            return t;
        }
        let name = if op == UnaryOp::Negate { "neg" } else { "not" };
        self.method_of(t, name, &[t])
    }

    fn operands(&mut self, op: BinaryOp, left: ExprId, right: ExprId) -> (T, T) {
        let start = self.body.locals.len();
        let a = self.expr(left);
        if op != BinaryOp::Or {
            return (a, self.expr(right));
        }
        // A name has a value only if both sides bind it.
        let names = self.body.locals.split_off(start);
        let b = self.expr(right);
        let right = self.body.locals.split_off(start);
        for (name, t) in right {
            if let Some(&(_, other)) = names.iter().find(|n| n.0 == name) {
                self.equate(other, t);
                self.body.locals.push((name, t));
            }
        }
        (a, b)
    }

    fn binary(&mut self, op: BinaryOp, left: ExprId, right: ExprId) -> T {
        use BinaryOp::{
            Add, And, Divide, Equal, Greater, GreaterEqual, Less, LessEqual, Multiply, NotEqual,
            Or, Remainder, ShiftLeft, ShiftRight, Subtract, Xor,
        };
        let (a, b) = self.operands(op, left, right);
        let name = match op {
            Equal | NotEqual | Less | LessEqual | Greater | GreaterEqual => {
                self.test(a, b);
                if self.terms.variable(a).is_none_or(|(_, k)| !k.numeric()) {
                    let equal = matches!(op, Equal | NotEqual);
                    self.method_of(a, if equal { "equals" } else { "compare" }, &[a, b]);
                }
                return self.library(ty::BOOL, &[]);
            }
            And => "and",
            Or => "or",
            Xor => "xor",
            ShiftLeft => "shift_left",
            ShiftRight => "shift_right",
            Add => "add",
            Subtract => "sub",
            Multiply => "mul",
            Divide => "div",
            Remainder => "mod",
        };
        if !matches!(op, ShiftLeft | ShiftRight) {
            self.equate(a, b);
        }
        // Only arithmetic works at every integer type a numeral can take.
        if matches!(op, Add | Subtract | Multiply | Divide | Remainder)
            && self.terms.variable(a).is_some_and(|v| v.1.numeric())
        {
            return a;
        }
        self.method_of(a, name, &[a, b])
    }

    /// The errors of a declared set, to which what a function returns can add others.
    fn more_errors(&mut self, error: T) -> T {
        let Term::Tags(..) = self.terms.get(error) else {
            return error;
        };
        let (tags, rest) = self.terms.row(error);
        if self.body.signed || rest != Terms::CLOSED || tags.is_empty() {
            return error;
        }
        let rest = self.fresh();
        self.terms.tags(&tags, rest, false)
    }

    /// The value in `r?`. The body returns the error.
    fn attempt(&mut self, value: ExprId) -> T {
        let t = self.expr(value);
        let (ok, error) = (self.fresh(), self.fresh());
        let result = self.library(ty::RESULT, &[ok, error]);
        self.equate(t, result);
        if self.body.signed && self.terms.variable(error).is_some() {
            // What the methods of the arguments return can decide the error.
            self.solve();
        }
        let error = self.more_errors(error);
        let other = self.fresh();
        let returned = self.library(ty::RESULT, &[other, error]);
        self.flow(returned, self.body.result);
        ok
    }
}
