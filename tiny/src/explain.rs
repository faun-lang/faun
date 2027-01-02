//! Rewrites false expectations so that running them again shows their parts.
//!
//! `expect size(xs) == 3` becomes `expect dbg(2, 1, dbg(1, size(dbg(0, xs))) == 3)`.
//! Each call evaluates its last argument, returns it and writes it after the
//! number, which is the place of its [`Mark`]. See [`Form`] for the argument
//! between them. Names don't have to mean the same after the change, so the
//! compiler reads the whole program again.
use crate::wide;
use faun_diagnostics::{Failure, Seen};
use faun_syntax::ast::{
    BinaryOp, Expr, ExprId, ExprKind, Field, Pattern, PatternId, Results, Run, Span, Statement,
    StringPart, Tree, UnaryOp,
};

/// Each record is the number of a mark, then `:` and a value or `!` and a type
/// without `inspect`. Only the number is there for [`Form::RAN`].
pub(crate) const START: char = '\x1f';
pub(crate) const END: char = '\x1e';

/// The argument of `dbg` between the number and the value.
pub(crate) struct Form;

impl Form {
    /// Write only the number, which shows that the expression ran.
    pub(crate) const RAN: &str = "0";
    /// After the result of a comparison, write its sides as two more records.
    pub(crate) const SIDES: &str = "1";
}

/// What a record shows.
struct Mark {
    /// The expectation, by its place among the false ones.
    failure: usize,
    branch: usize,
    shown: Shown,
}

enum Shown {
    /// A value, and whether to say so if its type has no `inspect`.
    Value(Span, bool),
    /// The sides of a comparison, with the place of each that has to be shown there.
    /// The third says whether the comparison can decide the expectation.
    Comparison(Span, [Option<Span>; 2], bool),
    Nothing,
}

/// Code that runs only if a condition holds.
struct Branch {
    failure: usize,
    outer: usize,
    /// What to mark if it didn't run.
    span: Option<Span>,
}

#[derive(Default)]
pub(crate) struct Plan {
    marks: Vec<Mark>,
    branches: Vec<Branch>,
}

impl Plan {
    /// Adds what the program wrote to the failures.
    pub(crate) fn read(&self, written: &str, failures: &mut [Failure]) {
        let mut ran = vec![false; self.branches.len()];
        let mut records = records(written);
        while let Some((number, seen)) = records.next() {
            let Some(mark) = number.and_then(|n| self.marks.get(n)) else {
                continue;
            };
            let mut branch = mark.branch;
            while !ran[branch] {
                ran[branch] = true;
                branch = self.branches[branch].outer;
            }
            let failure = &mut failures[mark.failure];
            match mark.shown {
                Shown::Value(span, remark) => {
                    if remark || matches!(seen, Seen::Value(_)) {
                        failure.add(span, seen);
                    }
                }
                Shown::Comparison(span, places, decides) => {
                    let differ = decides && seen == Seen::Value("False".to_owned());
                    failure.add(span, seen);
                    let (Some((_, left)), Some((_, right))) = (records.next(), records.next())
                    else {
                        return;
                    };
                    for (place, side) in places.into_iter().zip([&left, &right]) {
                        if let Some(place) = place {
                            failure.add(place, side.clone());
                        }
                    }
                    if let (true, Seen::Value(left), Seen::Value(right)) = (differ, left, right) {
                        failure.add(span, Seen::Left(left));
                        failure.add(span, Seen::Right(right));
                    }
                }
                Shown::Nothing => {}
            }
        }
        self.skipped(&ran, failures);
    }

    /// Mark the code that didn't run in a branch that did.
    fn skipped(&self, ran: &[bool], failures: &mut [Failure]) {
        for (branch, _) in self.branches.iter().zip(ran).filter(|b| !b.1) {
            if let Some(span) = branch.span
                && ran[branch.outer]
            {
                failures[branch.failure].add(span, Seen::Skipped);
            }
        }
    }
}

/// The number of each mark that the program wrote, and what came with it.
fn records(written: &str) -> impl Iterator<Item = (Option<usize>, Seen)> {
    let records = written.split(END);
    let records = records.filter_map(|r| Some(r.rsplit_once(START)?.1));
    records.map(|record| {
        let end = record.find([':', '!']).unwrap_or(record.len());
        let (number, text) = record.split_at(end);
        let seen = text.strip_prefix(':').map_or_else(
            || Seen::Unshown(text.trim_start_matches('!').to_owned()),
            |value| Seen::Value(value.to_owned()),
        );
        (number.parse().ok(), seen)
    })
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Show {
    /// The value is shown where its name is read.
    No,
    Yes,
    /// The value is a side of a comparison.
    Side,
}

/// What a name means, if it's something else than a value or a type.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Named {
    Function,
    /// A constructor whose name no type has.
    Constructor,
}

pub(crate) struct Rewriter<'a, F> {
    source: &'a str,
    tree: &'a Tree,
    /// What a name means, or a member of a type.
    names: F,
    plan: &'a mut Plan,
    /// What to insert, and where.
    edits: Vec<(u32, String)>,
    failure: usize,
    branch: usize,
}

impl<'a, F: Fn(Option<&str>, &str) -> Option<Named>> Rewriter<'a, F> {
    pub(crate) const fn new(source: &'a str, tree: &'a Tree, names: F, plan: &'a mut Plan) -> Self {
        Self {
            source,
            tree,
            names,
            plan,
            edits: vec![],
            failure: 0,
            branch: 0,
        }
    }

    /// Rewrites the expectation with these results.
    pub(crate) fn expectation(&mut self, failure: usize, results: Results) {
        self.failure = failure;
        self.branch = self.plan.branches.len();
        self.plan.branches.push(Branch {
            failure,
            outer: self.branch,
            span: None,
        });
        if let Some(value) = results.otherwise {
            self.value(value, Show::Yes, true);
        }
    }

    /// The file with the changes.
    pub(crate) fn finish(mut self) -> String {
        self.edits.sort_by_key(|e| e.0);
        let mut text = String::with_capacity(self.source.len() * 2);
        let mut from = 0;
        for (at, added) in self.edits {
            text.push_str(&self.source[from..wide(at)]);
            text.push_str(&added);
            from = wide(at);
        }
        text.push_str(&self.source[from..]);
        text
    }

    /// Write the value of `span` after `read` has done the same for its parts.
    fn wrap(&mut self, span: Span, form: &str, shown: Shown, read: impl FnOnce(&mut Self)) {
        let edit = self.edits.len();
        self.edits.push((span.start, String::new()));
        read(self);
        let number = self.plan.marks.len();
        self.plan.marks.push(Mark {
            failure: self.failure,
            branch: self.branch,
            shown,
        });
        let comma = if form.is_empty() { "" } else { ", " };
        self.edits[edit].1 = format!("dbg({number}, {form}{comma}");
        self.edits.push((span.end, ")".to_owned()));
    }

    /// Show a value at `at`, if its place shows any.
    fn shown(&mut self, span: Span, at: Option<u32>, show: Show, read: impl FnOnce(&mut Self)) {
        match at {
            Some(at) if show != Show::No => {
                let shown = Shown::Value(point(at), show == Show::Side);
                self.wrap(span, "", shown, read);
            }
            _ => read(self),
        }
    }

    /// `decides` says whether the value is the expectation's result, or an operand of
    /// `&` or `|` in it.
    #[expect(clippy::too_many_lines, reason = "Each expression has one arm.")]
    fn value(&mut self, id: ExprId, show: Show, decides: bool) {
        let tree = self.tree;
        let Expr { span, kind } = tree[id];
        let start = Some(span.start);
        match kind {
            ExprKind::Paren(inner) => self.value(inner, show, decides),
            ExprKind::Name(name) => {
                let function = (self.names)(None, name.text(self.source)) == Some(Named::Function);
                if !name.is_capitalised(self.source) && !function {
                    self.shown(span, start, show, |_| {});
                }
            }
            ExprKind::String(parts) => {
                let inner: Vec<_> = tree[parts]
                    .iter()
                    .filter_map(|part| match *part {
                        StringPart::Interpolation(id) => Some(id),
                        StringPart::Text(_) => None,
                    })
                    .collect();
                let at = start.filter(|_| !inner.is_empty());
                self.shown(span, at, show, |this| this.each(inner));
            }
            ExprKind::Block(lines) => self.block(lines, show, decides),
            ExprKind::If { condition, yes, no } => {
                self.condition(condition, false);
                self.branch(yes, show, decides);
                self.branch(no, show, decides);
            }
            ExprKind::Match(value, arms) => {
                self.value(value, Show::Yes, false);
                for &arm in &tree[arms] {
                    for branch in tree.branches(arm.results) {
                        self.branch(branch.result, show, decides);
                    }
                }
            }
            ExprKind::Is(value, _) => {
                let at = self.after(value);
                self.shown(span, Some(at), show, |this| {
                    this.value(value, Show::Yes, false);
                });
            }
            ExprKind::Binary { op, left, right } => {
                self.binary(span, (op, left, right), show, decides);
            }
            ExprKind::Unary(op, inner) => {
                let at = start.filter(|_| op == UnaryOp::Not || !self.is_literal(inner));
                self.shown(span, at, show, |this| this.value(inner, Show::Yes, false));
            }
            ExprKind::Call(head, arguments) => {
                let at = start.filter(|_| !self.is_constructor(head));
                self.shown(span, at, show, |this| this.each(tree[arguments].to_vec()));
            }
            ExprKind::Method {
                receiver,
                name,
                arguments,
            } => {
                let at = if !self.is_type(receiver) {
                    Some(name.0.start)
                } else if name.is_capitalised(self.source) {
                    None
                } else {
                    start
                };
                self.shown(span, at, show, |this| {
                    this.value(receiver, Show::Yes, false);
                    this.each(tree[arguments].to_vec());
                });
            }
            ExprKind::Member(value, name) if !self.is_type(value) => {
                self.shown(span, Some(name.0.start), show, |this| {
                    this.value(value, Show::Yes, false);
                });
            }
            ExprKind::Member(ty, name) if !name.is_capitalised(self.source) => {
                let ty = tree[ty].span.text(self.source);
                let named = (self.names)(Some(ty), name.text(self.source));
                let at = start.filter(|_| named != Some(Named::Function));
                self.shown(span, at, show, |_| {});
            }
            ExprKind::Build { .. } => self.shown(span, start, show, |_| {}),
            ExprKind::List(items, rest) => self.each(tree[items].iter().copied().chain(rest)),
            ExprKind::Tuple(items) => self.each(tree[items].to_vec()),
            ExprKind::Record(fields) => self.fields(fields),
            ExprKind::Update(fields, base) => {
                self.fields(fields);
                self.value(base, Show::Yes, false);
            }
            ExprKind::Number(_)
            | ExprKind::Member(..)
            | ExprKind::Lambda(..)
            | ExprKind::Section(_)
            | ExprKind::Try(_)
            | ExprKind::Arms(_)
            | ExprKind::Return(_)
            | ExprKind::Wild
            | ExprKind::Equal(_)
            | ExprKind::Range { .. }
            | ExprKind::Ending(..)
            | ExprKind::Spread(_) => {}
        }
    }

    fn each(&mut self, values: impl IntoIterator<Item = ExprId>) {
        for id in values {
            self.value(id, Show::Yes, false);
        }
    }

    fn fields(&mut self, fields: Run<Field>) {
        let tree = self.tree;
        for field in tree[fields].iter().filter(|field| !field.reads_old) {
            let start = tree[field.value].span.start;
            // `{count}` is short for `{count: count}`.
            if let [name] = tree[field.path]
                && name.0.start == start
            {
                self.edits
                    .push((start, format!("{}: ", name.text(self.source))));
            }
            self.value(field.value, Show::Yes, false);
        }
    }

    fn binary(
        &mut self,
        span: Span,
        (op, left, right): (BinaryOp, ExprId, ExprId),
        show: Show,
        decides: bool,
    ) {
        use BinaryOp as B;
        let at = self.after(left);
        if matches!(op, B::And | B::Or) {
            self.shown(span, Some(at), show, |this| {
                this.condition(left, decides);
                this.branch(right, Show::Yes, decides);
            });
            return;
        }
        let compares = matches!(
            op,
            B::Equal | B::NotEqual | B::Less | B::LessEqual | B::Greater | B::GreaterEqual
        );
        if !compares || show == Show::No {
            self.shown(span, Some(at), show, |this| this.each([left, right]));
            return;
        }
        let places = [left, right].map(|side| self.written_out(side));
        let decides = decides && op == B::Equal;
        let read = |this: &mut Self| {
            this.value(left, Show::Side, false);
            this.value(right, Show::Side, false);
        };
        if decides || places.iter().any(Option::is_some) {
            let shown = Shown::Comparison(point(at), places, decides);
            self.wrap(span, Form::SIDES, shown, read);
        } else {
            self.shown(span, Some(at), show, read);
        }
    }

    /// The place to show a list, tuple, record or constructor that isn't made of
    /// literals. A call around it would hide what type a comparison expects of it.
    fn written_out(&self, id: ExprId) -> Option<Span> {
        let id = self.tree.bare(id);
        let Expr { span, kind } = self.tree[id];
        let data = match kind {
            ExprKind::List(..)
            | ExprKind::Tuple(_)
            | ExprKind::Record(_)
            | ExprKind::Update(..) => true,
            ExprKind::Call(head, _) => self.is_constructor(head),
            ExprKind::Method { receiver, name, .. } => {
                self.is_type(receiver) && name.is_capitalised(self.source)
            }
            _ => false,
        };
        // The closing bracket of several lines has room below it.
        let several = span.text(self.source).contains('\n');
        let at = if several { span.end - 1 } else { span.start };
        (data && !self.is_literal(id)).then(|| point(at))
    }

    /// The names that `r is Ok(x)` binds have to stay bound after it, so the test is
    /// there twice: inside a call and then as it was.
    fn condition(&mut self, id: ExprId, decides: bool) {
        match self.binds(id) {
            Binds::Nothing => self.value(id, Show::Yes, decides),
            Binds::All => {
                self.value(id, Show::Yes, decides);
                let span = self.tree[id].span;
                let text = format!(" & {}", span.text(self.source));
                self.edits.push((span.end, text));
            }
            Binds::Either => {}
        }
    }

    fn binds(&self, id: ExprId) -> Binds {
        match self.tree[id].kind {
            ExprKind::Is(_, pattern) if self.names(pattern) => Binds::All,
            ExprKind::Binary {
                op: op @ (BinaryOp::And | BinaryOp::Or),
                left,
                right,
            } => match (self.binds(left), self.binds(right)) {
                (Binds::Nothing, Binds::Nothing) => Binds::Nothing,
                (Binds::Either, _) | (_, Binds::Either) => Binds::Either,
                _ if op == BinaryOp::Or => Binds::Either,
                _ => Binds::All,
            },
            _ => Binds::Nothing,
        }
    }

    fn names(&self, pattern: PatternId) -> bool {
        let mut found = matches!(self.tree[pattern], Pattern::Bind(_) | Pattern::As { .. });
        self.tree
            .for_each_subpattern(pattern, |part| found |= self.names(part));
        found
    }

    /// Rewrite code that may not run, so that something shows whether it did.
    fn branch(&mut self, id: ExprId, show: Show, decides: bool) {
        let (value, span) = match self.tree[id].kind {
            ExprKind::Return(value) => (value, None),
            _ => (id, Some(self.tree[id].span)),
        };
        let outer = self.enter(span);
        let count = self.plan.marks.len();
        self.value(value, show, decides);
        self.note(count, value);
        self.branch = outer;
    }

    fn enter(&mut self, span: Option<Span>) -> usize {
        let branch = self.plan.branches.len();
        self.plan.branches.push(Branch {
            failure: self.failure,
            outer: self.branch,
            span,
        });
        std::mem::replace(&mut self.branch, branch)
    }

    /// Show that `value` ran if nothing since the mark `count` does.
    fn note(&mut self, count: usize, value: ExprId) {
        if self.plan.marks.len() == count {
            let span = self.tree[value].span;
            self.wrap(span, Form::RAN, Shown::Nothing, |_| {});
        }
    }

    fn block(&mut self, lines: Run<Statement>, show: Show, decides: bool) {
        let tree = self.tree;
        let outer = self.branch;
        let lines = &tree[lines];
        let mut notes = vec![];
        for (i, &line) in lines.iter().enumerate() {
            let last = i + 1 == lines.len();
            match line {
                Statement::Value(value) if last => self.value(value, show, decides),
                Statement::Value(value) => self.value(value, Show::Yes, false),
                Statement::Binding { pattern, value } => self.binding(pattern, value),
                Statement::If {
                    condition,
                    early_return,
                    ..
                }
                | Statement::Else {
                    condition,
                    early_return,
                    ..
                } => {
                    self.condition(condition, false);
                    self.branch(early_return, show, decides);
                    if let (Some(&next), Some(&end)) = (lines.get(i + 1), lines.last()) {
                        let span = self.line(next).through(self.line(end));
                        self.enter(Some(span));
                        notes.push(self.plan.marks.len());
                    }
                }
            }
        }
        if let (Some(&count), Some(&Statement::Value(value))) = (notes.last(), lines.last()) {
            self.note(count, value);
        }
        self.branch = outer;
    }

    fn line(&self, line: Statement) -> Span {
        match line {
            Statement::Value(value) => self.tree[value].span,
            Statement::Binding { pattern, value } => {
                self.tree[pattern].span().through(self.tree[value].span)
            }
            Statement::Else { span, .. } | Statement::If { span, .. } => span,
        }
    }

    fn binding(&mut self, pattern: PatternId, value: ExprId) {
        let named = matches!(self.tree[self.tree.bare_pattern(pattern)], Pattern::Bind(_));
        self.value(value, if named { Show::No } else { Show::Yes }, false);
    }

    fn is_type(&self, id: ExprId) -> bool {
        matches!(self.tree[id].kind, ExprKind::Name(name) if name.is_capitalised(self.source)
            && !(self.names)(None, name.text(self.source)).is_some_and(|n| n == Named::Constructor))
    }

    fn is_constructor(&self, id: ExprId) -> bool {
        match self.tree[self.tree.bare(id)].kind {
            ExprKind::Name(name) | ExprKind::Member(_, name) => name.is_capitalised(self.source),
            _ => false,
        }
    }

    /// Whether the source writes the value itself, as `[1, 2]` does.
    fn is_literal(&self, id: ExprId) -> bool {
        let tree = self.tree;
        let all = |ids: &[ExprId]| ids.iter().all(|&id| self.is_literal(id));
        match tree[id].kind {
            ExprKind::Number(_) => true,
            ExprKind::String(parts) => tree[parts]
                .iter()
                .all(|part| matches!(part, StringPart::Text(_))),
            ExprKind::Name(_) | ExprKind::Member(..) => self.is_constructor(id),
            ExprKind::Paren(inner) | ExprKind::Unary(_, inner) => self.is_literal(inner),
            ExprKind::Call(head, parts) => self.is_constructor(head) && all(&tree[parts]),
            ExprKind::Method {
                receiver,
                name,
                arguments,
            } => {
                self.is_type(receiver) && name.is_capitalised(self.source) && all(&tree[arguments])
            }
            ExprKind::Tuple(items) => all(&tree[items]),
            ExprKind::List(items, rest) => {
                all(&tree[items]) && rest.is_none_or(|rest| self.is_literal(rest))
            }
            ExprKind::Record(fields) => tree[fields].iter().all(|f| self.is_literal(f.value)),
            _ => false,
        }
    }

    /// The place of the operator or the `is` after a value, past any closing
    /// parentheses, spaces and comments.
    fn after(&self, value: ExprId) -> u32 {
        let mut at = wide(self.tree[value].span.end);
        while let Some(next) = self.source[at..].chars().next() {
            at += match next {
                '#' => self.source[at..].find('\n').unwrap_or(1),
                ')' => 1,
                _ if next.is_whitespace() => next.len_utf8(),
                _ => break,
            };
        }
        crate::ssa::narrow(at)
    }
}

/// How a condition binds names for the code after it.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Binds {
    Nothing,
    All,
    /// Both sides of a `|` bind them.
    Either,
}

const fn point(at: u32) -> Span {
    Span {
        start: at,
        end: at + 1,
    }
}
