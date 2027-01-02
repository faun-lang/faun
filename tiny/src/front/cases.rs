//! Compile clauses and arms whose patterns can fail at any depth.
//!
//! `f(Add(Num(0), y)) -> …` checks two constructors. Each check ends a block.
//! If it fails, the next clause runs, so all of a clause's failed checks lead
//! to the block that starts the next one. The last clause needs no checks once
//! the clauses are known to cover every value.
use super::records::Shape;
use super::{
    Arg, EXPR_DEPTH, Errors, Front, Value, boxed::untyped, pairs::closing, signature::Bindings,
};
use crate::{
    check::{
        BOOL, BYTES, ERRORS, F64, FAILED, HOST, INT, NAT, NATS, NUM, TEXT, TUPLES, Ty, U32, U64,
        integer, variable,
    },
    index::{Constructor, NAMED_FIELD, SCHEMA},
    ssa::{Bin, BlockId, Host, Inst, Val, narrow},
    standard::ty,
};
use faun_syntax::lex::Kind::{
    self, Arrow, Bar, CallParen, Char, Colon, Comma, Dot, EffectIdent, EqEq, Ident, KwElse, KwIf,
    KwIs, KwReturn, KwThen, LBrace, LBracket, LParen, Minus, Number, RBrace, RBracket, RParen,
    Star, StrEnd, StrStart, StrText, TypeIdent, Wild,
};
use std::mem::take;

// A record has at most 63 words with its mask. A wide constructor puts its
// remaining fields in a second record at the last slot. Slot zero holds the
// constructor tag.
const TAIL: usize = 61;

/// The blocks that end with a check of the same clause.
#[derive(Default)]
pub(super) struct Failed {
    first: Option<BlockId>,
    rest: Vec<BlockId>,
    /// How many of `Front::known` were read before the first check.
    pub(super) known: usize,
}

impl Failed {
    pub(super) const fn is_empty(&self) -> bool {
        self.first.is_none()
    }

    fn blocks(&self) -> impl Iterator<Item = BlockId> {
        self.first.iter().chain(&self.rest).copied()
    }

    pub(super) fn append(&mut self, other: Self) {
        if self.is_empty() {
            *self = other;
        } else {
            self.rest.extend(other.blocks());
        }
    }
}

/// The failed checks of an expression. Few have any, and a pointer is quick to pass.
pub(super) type Checks = Option<Box<Failed>>;

/// What a pattern matches, without the names that it binds.
#[derive(Clone)]
pub(super) enum Pat {
    Any,
    /// Values that coverage doesn't count.
    Some,
    Equal,
    Text(String),
    /// An integer, Zero, or a pattern under Succ.
    Number(i64, i64),
    /// A range can hide later rows but cannot prove completeness.
    Range(i64, i64),
    /// One of this many cases, or of infinitely many if zero.
    /// Omit trailing fields that match everything.
    Case(u64, usize, Vec<Self>),
    Or(Vec<Self>),
    /// The consecutive items after a list pattern’s star.
    End(Vec<Self>),
}

impl Pat {
    fn counts(&self) -> bool {
        match self {
            Self::Any | Self::Text(_) | Self::Number(..) | Self::Range(..) => true,
            Self::Some | Self::Equal => false,
            Self::Case(_, _, fields) | Self::Or(fields) | Self::End(fields) => {
                fields.iter().all(Self::counts)
            }
        }
    }

    /// The part of it that coverage counts, if any.
    fn counted(self) -> Option<Self> {
        Some(match self {
            Self::Any | Self::Text(_) | Self::Number(..) | Self::Range(..) => self,
            Self::Some | Self::Equal => return None,
            Self::Case(tag, n, fields) => {
                let fields = fields.into_iter().map(Self::counted);
                Self::Case(tag, n, fields.collect::<Option<_>>()?)
            }
            Self::End(items) => Self::End(
                items
                    .into_iter()
                    .map(Self::counted)
                    .collect::<Option<_>>()?,
            ),
            Self::Or(all) => {
                let all: Vec<_> = all.into_iter().filter_map(Self::counted).collect();
                (!all.is_empty()).then_some(Self::Or(all))?
            }
        })
    }

    fn has_range(&self) -> bool {
        match self {
            Self::Range(..) => true,
            Self::Case(_, _, fields) | Self::Or(fields) | Self::End(fields) => {
                fields.iter().any(Self::has_range)
            }
            _ => false,
        }
    }

    /// Lift a pattern on n to Succ(n). Literals this large use a separate
    /// representation in the builder, leaving MAX for an open end.
    fn successor(self) -> Self {
        match self {
            Self::Any => Self::Number(1, i64::MAX),
            Self::Number(a, b) => Self::Number(a + 1, b.saturating_add(1)),
            Self::Range(a, b) => Self::Range(a.max(0) + 1, b.saturating_add(1)),
            Self::Or(ps) => Self::Or(ps.into_iter().map(Self::successor).collect()),
            _ => Self::Some,
        }
    }

    /// How far a list pattern looks from either end.
    fn extent(&self, before: usize, first: &mut usize, last: &mut usize) {
        *first = (*first).max(before);
        self.each(&mut |p| match p {
            Self::Case(1, _, fields) if fields.len() == 2 => {
                fields[1].extent(before + 1, first, last);
            }
            Self::End(items) => *last = (*last).max(items.len()),
            _ => (),
        });
    }

    /// For lists at least as long as `size`, no prefix meets any suffix.
    /// Removing the middle preserves every match in this column. Shorter lists
    /// need one alternative for each way the first and last items can overlap.
    fn align(&mut self, size: usize) {
        match self {
            Self::Or(all) => all.iter_mut().for_each(|p| p.align(size)),
            Self::Case(1, _, fields) if fields.len() == 2 => fields[1].align(size - 1),
            Self::End(items) => {
                let ending = |tail| {
                    items.iter().rev().fold(tail, |rest, item| {
                        Self::Case(1, 2, vec![item.clone(), rest])
                    })
                };
                let mut pat = ending(Self::Any);
                for _ in items.len()..size {
                    let exact = ending(Self::Case(0, 2, vec![]));
                    pat = Self::Or(vec![exact, Self::Case(1, 2, vec![Self::Any, pat])]);
                }
                *self = pat;
            }
            _ => (),
        }
    }

    /// The alternatives at the head of a column.
    fn each<'a>(&'a self, f: &mut impl FnMut(&'a Self)) {
        match self {
            Self::Or(all) => all.iter().for_each(|p| p.each(f)),
            _ => f(self),
        }
    }
}

/// Can the last row match? If it ends the clauses, do they cover every value?
fn reach(rows: &[Pat], width: usize, last: bool) -> (bool, bool) {
    let at = rows.len() - width;
    // When every row tests one tag in the same column, earlier rows
    // have distinct tags. Their count gives coverage.
    let mut seen = false;
    let column = rows[at..].iter().position(|p| !matches!(p, Pat::Any));
    if let Some(i) = column
        && let Pat::Case(tag, n, _) = &rows[at + i]
        && rows.iter().enumerate().all(|(j, p)| {
            if j % width != i {
                return matches!(p, Pat::Any);
            }
            let Pat::Case(t, _, fields) = p else {
                return false;
            };
            seen |= j < at && t == tag;
            fields.iter().all(|f| matches!(f, Pat::Any))
        })
    {
        return (!seen, rows.len() / width == *n);
    }
    let all: Vec<_> = rows.iter().collect();
    (
        useful(&all[..at], &all[at..]),
        last && !useful(&all, &vec![&Pat::Any; width]),
    )
}

/// Is the match still exhaustive with the clause at `i` removed?
fn redundant(rows: &[Pat], width: usize, i: usize) -> bool {
    let others: Vec<_> = rows[..i].iter().chain(&rows[i + width..]).collect();
    !useful(&others, &vec![&Pat::Any; width])
}

/// Does some value match the query but none of the earlier rows?
/// The rows all have the same width as the query.
fn useful(rows: &[&Pat], query: &[&Pat]) -> bool {
    if rows.is_empty() {
        return true;
    }
    if rows
        .chunks_exact(query.len())
        .any(|r| r.iter().all(|p| matches!(p, Pat::Any)))
    {
        return false;
    }
    let heads = rows.iter().step_by(query.len()).copied().chain([query[0]]);
    if heads.clone().any(|head| {
        let mut end = false;
        head.each(&mut |p| end |= matches!(p, Pat::End(_)));
        end
    }) {
        let (mut first, mut last) = (0, 0);
        for p in heads.clone() {
            p.extent(0, &mut first, &mut last);
        }
        let mut aligned: Vec<_> = heads.cloned().collect();
        let mut all = [rows, query].concat();
        for (pat, slot) in aligned.iter_mut().zip(all.iter_mut().step_by(query.len())) {
            pat.align(first + last);
            *slot = pat;
        }
        return useful(&all[..rows.len()], &all[rows.len()..]);
    }
    let (head, rest) = query.split_first().unwrap();
    match head {
        Pat::Or(all) => all.iter().any(|p| useful(rows, &[&[p], rest].concat())),
        Pat::Text(s) => literal(rows, rest, |p| matches!(p, Pat::Text(t) if s == t)),
        Pat::Number(a, b) | Pat::Range(a, b) => interval(rows, rest, *a, *b, false),
        Pat::End(_) => unreachable!("list ends have been aligned"),
        Pat::Case(tag, _, fields) => missing(rows, Some(*tag), fields, rest),
        Pat::Any | Pat::Some | Pat::Equal => wildcard(rows, rest),
    }
}

/// When a wildcard heads the query, try each possible constructor.
fn wildcard(rows: &[&Pat], rest: &[&Pat]) -> bool {
    let width = rest.len() + 1;
    let mut cases = vec![];
    let mut total = 0;
    let mut succ = false;
    for row in rows.chunks_exact(width) {
        row[0].each(&mut |p| {
            succ |= matches!(p, Pat::Number(_, i64::MAX));
            if let Pat::Case(tag, n, _) = p {
                total = *n;
                if !cases.contains(tag) {
                    cases.push(*tag);
                }
            }
        });
    }
    if succ {
        interval(rows, rest, 0, i64::MAX, true)
    } else if total != 0 && cases.len() == total {
        cases
            .into_iter()
            .any(|tag| missing(rows, Some(tag), &[], rest))
    } else {
        // A case that no row names only meets the wildcards.
        missing(rows, None, &[], rest)
    }
}

/// Check the remaining columns of the rows that match one value.
fn literal(rows: &[&Pat], rest: &[&Pat], mut matches: impl FnMut(&Pat) -> bool) -> bool {
    let mut next = vec![];
    for row in rows.chunks_exact(rest.len() + 1) {
        let mut hit = false;
        row[0].each(&mut |p| hit |= matches!(p, Pat::Any) || matches(p));
        if hit {
            if rest.is_empty() {
                return false;
            }
            next.extend_from_slice(&row[1..]);
        }
    }
    useful(&next, rest)
}

/// The set of matching rows changes only where an interval starts or ends.
fn interval(rows: &[&Pat], rest: &[&Pat], mut lo: i64, hi: i64, covering: bool) -> bool {
    while lo <= hi {
        let mut end = hi;
        if literal(rows, rest, |p| {
            let (a, b) = match *p {
                Pat::Number(a, b) => (a, b),
                Pat::Range(a, b) if !covering => (a, b),
                _ => return false,
            };
            if a > lo {
                end = end.min(a - 1);
                false
            } else if b >= lo {
                end = end.min(b);
                true
            } else {
                false
            }
        }) {
            return true;
        }
        if end == hi {
            break;
        }
        lo = end + 1;
    }
    false
}

/// Replace the first pattern in each matching row with its fields.
fn missing<'a>(rows: &[&'a Pat], tag: Option<u64>, fields: &'a [Pat], rest: &[&'a Pat]) -> bool {
    let rows = rows.chunks_exact(rest.len() + 1);
    // Only columns constrained by some row or the query matter.
    let mut width = fields.len();
    for row in rows.clone() {
        row[0].each(&mut |p| {
            if let Pat::Case(c, _, fs) = p
                && Some(*c) == tag
            {
                width = width.max(fs.len());
            }
        });
    }
    let mut next = Vec::new();
    let mut add = |fs: &'a [Pat], tail: &[&'a Pat]| {
        next.extend(fs);
        next.extend(std::iter::repeat_n(&Pat::Any, width - fs.len()));
        next.extend(tail);
    };
    let mut found = false;
    for row in rows {
        row[0].each(&mut |p| {
            let fs = match p {
                Pat::Text(_) | Pat::Number(..) | Pat::Range(..) => return,
                Pat::Case(c, _, _) if Some(*c) != tag => return,
                Pat::Case(_, _, fs) => fs.as_slice(),
                _ => &[],
            };
            add(fs, &row[1..]);
            found = true;
        });
    }
    if !found || width + rest.len() == 0 {
        return !found;
    }
    add(fields, rest);
    let at = next.len() - width - rest.len();
    useful(&next[..at], &next[at..])
}

/// The ends of the clauses or arms that produce one value.
#[derive(Default)]
pub(super) struct Exits {
    /// The parameters that every clause matches, with their values.
    inputs: Vec<(Arg, Val)>,
    rows: Vec<Pat>,
    /// The function that returns the value.
    function: Option<usize>,
    blocks: Vec<BlockId>,
    pub(super) first: Option<Value>,
    /// The type of each word that the exits have in common, and the errors that it
    /// can be if they are known.
    words: Vec<(Ty, Option<Errors>)>,
    /// Room for the words of one exit.
    leaves: Vec<Value>,
}

/// The end of a list that a pattern names. Copy it once the pattern matches.
pub(super) struct Rest<'a> {
    name: &'a str,
    list: Value,
    size: Val,
    before: usize,
    after: usize,
}

impl<'a> Front<'a, '_> {
    /// Go on only if a test succeeds.
    pub(super) fn check(&mut self, test: Val, failed: &mut Failed) {
        let block = self.ssa.check(test);
        self.checked_block(block, failed);
    }

    fn checked_block(&self, block: BlockId, failed: &mut Failed) {
        failed.append(Failed {
            first: Some(block),
            rest: vec![],
            known: self.known.len(),
        });
    }

    /// Start what follows a failed check. Return its first block.
    pub(super) fn otherwise(&mut self, failed: &Failed) -> Option<BlockId> {
        if failed.is_empty() {
            return self.types.fail("a test that can't fail");
        }
        self.known.truncate(failed.known);
        Some(self.ssa.otherwise(failed.blocks()))
    }

    /// Clauses of a function. The first one starts at the current token.
    pub(super) fn cases(&mut self, end: usize) -> Option<Value> {
        let mut hidden = vec![];
        let mut exits = self.joins.pop().unwrap_or_default();
        exits.function = Some(self.frame.id);
        self.frame.at = self.present(self.frame.at, end, &mut exits.rows);
        let mut slot = Val::new(0);
        for (i, p) in self.instances[self.frame.id].args().enumerate() {
            let arg = self.args[p];
            exits.inputs.push((arg, self.incoming(i, arg, &mut slot)?));
        }
        loop {
            let mut failed = self.clause_patterns(&mut exits)?;
            let total = self.outcome(Arrow, EXPR_DEPTH, &mut failed, &mut exits)?;
            if self.frame.at != end {
                self.next_clause()?;
                let own = exits.rows.len() - exits.inputs.len();
                self.frame.at = self.present(self.frame.at, end, &mut exits.rows);
                exits.rows[own..].rotate_left(exits.inputs.len());
            }
            let more = self.frame.at != end;
            self.covered(
                &mut exits.rows,
                &mut hidden,
                (&exits.inputs, total),
                &failed,
                more,
            )?;
            if !more {
                return self.finish(exits);
            }
            self.locals.truncate(self.frame.base);
        }
    }

    fn clause_patterns(&mut self, exits: &mut Exits) -> Option<Failed> {
        let mut failed = Failed::default();
        for (i, &(arg, slot)) in exits.inputs.iter().enumerate() {
            let value = match arg {
                Arg::Data(t) if t != HOST => (slot, t),
                _ => {
                    self.local(i, arg, slot)?;
                    exits.rows.push(Pat::Any);
                    continue;
                }
            };
            self.separator(i)?;
            exits.rows.push(self.alternatives(value, &mut failed)?);
        }
        self.rests()?;
        self.end_args()?;
        self.frame.outer = self.frame.base;
        Some(failed)
    }

    /// Skip the clauses for `Ok(…)` from the one whose patterns start at `at`, if
    /// the argument only ever has an error. No type is known for the value.
    fn present(&self, mut at: usize, end: usize, rows: &mut Vec<Pat>) -> usize {
        let args = &self.args[self.instances[self.frame.id].args()];
        let failed = |a: &Arg| matches!(*a, Arg::Data(t) if t == FAILED || self.always_fails(t));
        let Some(absent) = args.iter().position(failed) else {
            return at;
        };
        let tokens = &self.frame.tokens[..end];
        let after = |i| i + closing(&tokens[i..]).unwrap_or(0) + 1;
        while at < end {
            let mut pattern = at;
            for _ in 0..absent {
                while tokens[pattern].kind != Comma {
                    pattern = after(pattern);
                }
                pattern += 1;
            }
            if tokens[pattern].text(self.frame.file.source) != ty::OK {
                break;
            }
            rows.extend((0..args.len()).map(|i| match i {
                i if i == absent => Pat::Case(1, 2, vec![]),
                _ => Pat::Any,
            }));
            // Only the patterns of a clause come before `->` or `if`.
            at -= 1;
            loop {
                at = after(at);
                let open = tokens.get(at + 1).is_some_and(|t| t.kind == CallParen);
                let head = open && matches!(tokens[at].kind, Ident | EffectIdent);
                let next = || tokens.get(after(at + 1)).map(|t| t.kind);
                if at >= end || head && matches!(next(), Some(Arrow | KwIf)) {
                    break;
                }
            }
            at = end.min(at + 2);
        }
        at
    }

    /// The arms after `is`, which each match the same value.
    pub(super) fn arms(&mut self, value: Value, next: u16) -> Option<Value> {
        self.eat(LParen)?;
        let value = self.resolve_argument(value)?;
        let value = self.materialize(value);
        let (base, known, outer) = (self.locals.len(), self.known.len(), self.frame.outer);
        let mut hidden = vec![];
        let mut exits = self.joins.pop().unwrap_or_default();
        loop {
            let mut failed = Failed::default();
            let pat = self.alternatives(value, &mut failed)?;
            if matches!(pat, Pat::Equal) {
                return self.types.fail("compare the whole value with ==");
            }
            exits.rows.push(pat);
            self.rests()?;
            self.frame.outer = base;
            // The first arm says what the others are.
            let held = self.held;
            if held == Some(FAILED) {
                self.held = exits.first.map(|v| v.1).or(held);
            }
            let total = self.outcome(KwThen, next, &mut failed, &mut exits)?;
            self.held = held;
            self.locals.truncate(base);
            let more = self.kind() != RParen;
            self.covered(
                &mut exits.rows,
                &mut hidden,
                (&[(Arg::Data(value.1), value.0)], total),
                &failed,
                more,
            )?;
            if !more {
                break;
            }
        }
        self.eat(RParen)?;
        self.frame.outer = outer;
        self.known.truncate(known);
        self.finish(exits)
    }

    /// Whether the parentheses after `is` have arms and not just a pattern.
    pub(super) fn has_arms(&self) -> bool {
        let mut depth = 0;
        self.kind() == LParen
            && self.frame.file.tokens[self.frame.at..]
                .iter()
                .find_map(|t| {
                    depth += i32::from(t.kind.is_opening()) - i32::from(t.kind.is_closing());
                    match t.kind {
                        KwThen | KwReturn if depth == 1 => Some(true),
                        _ => (depth == 0).then_some(false),
                    }
                })
                .unwrap_or(false)
    }

    /// Read pattern fields only needed by the body on the successful edge.
    /// Dead code elimination drops the original projections if no test used them.
    pub(super) fn guarded_body(&mut self, next: u16, failed: &Failed) -> Option<Value> {
        let known = self.known.len();
        self.eat(KwThen)?;
        let Some(first) = failed.first.filter(|_| known > failed.known) else {
            return self.branch(next);
        };
        let mut old = Vec::new();
        let used = self.ssa.inputs_since(first);
        let fields = &self.known[failed.known..known];
        for i in self.frame.base..self.locals.len() {
            let (_, Arg::Data(t), v) = self.locals[i] else {
                continue;
            };
            if let Some(&((parent, n), _)) = fields.iter().find(|k| k.1 == v)
                // Slot zero can cache an order code. Wide fields live in a tail record.
                && (1..TAIL).contains(&crate::wide(n))
                && !self.lists.contains_key(&v)
                && used & v.bit() == 0
                // A field in a packed value can come from arithmetic.
                && matches!(self.ssa.ssa().earlier(v), Some(Inst::Field(x, i)) if x == parent && i == n)
            {
                old.push((i, v));
                self.locals[i].2 = self.ssa.bind(Inst::Field(parent, n), t);
            }
        }
        let value = self.branch(next)?;
        for (i, v) in old {
            self.locals[i].2 = v;
        }
        Some(value)
    }

    /// The result of a clause or an arm. Return whether it has one whenever its
    /// pattern matches. If not, the failed guards join the failed checks.
    fn outcome(
        &mut self,
        then: Kind,
        next: u16,
        failed: &mut Failed,
        exits: &mut Exits,
    ) -> Option<bool> {
        if self.eat(then).is_some() {
            let value = self.expr(next)?;
            self.leave(value, exits)?;
            return Some(true);
        }
        if self.eat(KwReturn).is_some() {
            self.early_return(next)?;
            return Some(true);
        }
        loop {
            self.eat(KwIf)?;
            let base = self.locals.len();
            let mut guard = Failed::default();
            self.guard(next, &mut guard)?;
            let value = self.guarded_body(next, failed)?;
            self.leave(value, exits)?;
            self.locals.truncate(base);
            let last = self.eat(KwElse).is_some();
            if !last && self.kind() != KwIf {
                failed.append(guard);
                return Some(false);
            }
            self.otherwise(&guard)?;
            if last {
                let value = self.branch(next)?;
                self.leave(value, exits)?;
                return Some(true);
            }
        }
    }

    /// No call can supply a value of `[]` or a record containing one.
    fn empty_input(&mut self, inputs: &[(Arg, Val)]) -> bool {
        inputs.iter().any(|&(arg, _)| {
            let Arg::Data(t) = arg else { return false };
            let t = self.types.layout(t);
            t == crate::check::NOTHING
                || self.fields(t).is_some_and(|fields| {
                    fields
                        .iter()
                        .any(|&(name, ty)| !name.is_empty() && ty == crate::check::NOTHING)
                })
        })
    }

    /// Add a clause to those before it, then start the next one.
    fn covered(
        &mut self,
        rows: &mut Vec<Pat>,
        hidden: &mut Vec<usize>,
        (inputs, total): (&[(Arg, Val)], bool),
        failed: &Failed,
        more: bool,
    ) -> Option<()> {
        let width = inputs.len();
        let at = rows.len() - width;
        let counts = total && rows[at..].iter().all(Pat::counts);
        if at != 0 || !more {
            let (reachable, complete) = reach(rows, width, !more && counts);
            // The function that a library function takes doesn't have to fail in every way.
            if !reachable && !self.frame.file.in_library() {
                // A range can hide a later clause that the match still needs.
                // For example, after 0.._ the pair Zero and Succ(_) is exhaustive.
                if !counts || !rows[..at].iter().any(Pat::has_range) {
                    return self.types.fail("unreachable clause");
                }
                hidden.push(at);
            }
            if !(more || counts && complete || self.empty_input(inputs)) {
                return self.types.fail(if self.unsure {
                    "missing clause, or the errors need a signature"
                } else {
                    "missing clause"
                });
            }
        }
        if more {
            if failed.is_empty() {
                return self.types.fail("unreachable clause");
            }
            if !counts {
                let last = rows.split_off(at).into_iter().map(Pat::counted);
                if total && let Some(last) = last.collect::<Option<Vec<_>>>() {
                    rows.extend(last);
                }
            }
            self.otherwise(failed)?;
        } else {
            if hidden.iter().any(|&i| redundant(rows, width, i)) {
                return self.types.fail("unreachable clause");
            }
            for block in failed.blocks() {
                self.ssa.certain(block);
            }
        }
        Some(())
    }

    pub(super) fn leave(&mut self, value: Value, exits: &mut Exits) -> Option<()> {
        let value = self.materialize(value);
        let value = exits
            .function
            .map_or(Some(value), |id| self.returned(id, value))?;
        // A later arm can decide the payload of an initial Error.
        let value = if value.1 == FAILED && exits.first.is_none() {
            self.boxed(value)?
        } else {
            value
        };
        self.make_room(value, exits)?;
        let first = *exits.first.get_or_insert(value);
        let value = self.halved_like(value, first)?;
        let mut leaves = take(&mut exits.leaves);
        self.leaves(first, value, &mut leaves)?;
        exits.blocks.push(self.ssa.exit(leaves.iter().map(|l| l.0)));
        let start = exits.words.is_empty();
        for (i, &(v, ty)) in leaves.iter().enumerate() {
            let errors = if self.valued && self.width(ty).is_some() {
                self.result_errors((v, ty))
            } else {
                self.own_errors((v, ty))
            };
            if start {
                exits.words.push((self.types.root(ty), errors));
                continue;
            }
            let (t, known) = &mut exits.words[i];
            *t = self.types.common(*t, ty)?;
            *known = known.zip(errors).map(|(a, b)| a | b);
        }
        leaves.clear();
        exits.leaves = leaves;
        Some(())
    }

    /// Give each earlier `Ok` a place for an error, if `value` is the first with one.
    fn make_room(&mut self, value: Value, exits: &mut Exits) -> Option<()> {
        if !self.carries(value) {
            return Some(());
        }
        let Some(first) = exits.first else {
            return Some(());
        };
        let made = self.halved_like(first, value)?;
        if made == first {
            return Some(());
        }
        let &[_, error] = &self.members_of(made)?[..] else {
            return None;
        };
        if exits.words[0].1 != Some(0) {
            return self.types.fail("incompatible result");
        }
        for &block in &exits.blocks {
            self.ssa.exit_with(block, error.0);
        }
        exits.first = Some(made);
        exits.words.push((self.types.root(error.1), Some(0)));
        Some(())
    }

    fn finish(&mut self, mut exits: Exits) -> Option<Value> {
        // The block of a single arm goes on, unless one after it returned.
        let value = if exits.blocks[..] == [self.ssa.block()] {
            exits.first?
        } else {
            self.met(&exits)?
        };
        exits.first = None;
        exits.inputs.clear();
        exits.rows.clear();
        exits.blocks.clear();
        exits.words.clear();
        exits.function = None;
        self.joins.push(exits);
        Some(value)
    }

    /// Start the block where these exits meet.
    pub(super) fn met(&mut self, exits: &Exits) -> Option<Value> {
        let types = exits.words.iter().map(|w| w.0);
        let first = self.ssa.meet(&exits.blocks, types);
        let shape = exits.first?;
        let mut words = Vec::new();
        for (i, &(t, errors)) in exits.words.iter().enumerate() {
            let word = (first + i, t);
            if self.valued && self.width(t).is_some() && !self.carries(word) {
                self.set_inner(word.0, errors);
            } else {
                self.set_own_errors(word, errors);
            }
            if !untyped(shape.1) {
                return Some(word);
            }
            words.push(word);
        }
        self.regrouped(shape, &mut words.into_iter())
    }

    /// `A(n) | B(n)` checks one after the other and then binds one set of names.
    fn alternatives(&mut self, value: Value, failed: &mut Failed) -> Option<Pat> {
        let base = self.locals.len();
        let start = self.frame.at;
        let mut mine = Failed::default();
        let pending = self.rests.len();
        let first = self.single(value, &mut mine)?;
        if self.kind() != Bar {
            failed.append(mine);
            return Some(first);
        }
        let mut all = vec![first];
        let (mut blocks, mut names) = (vec![], vec![]);
        let mut known = usize::MAX;
        loop {
            self.rests_from(pending)?;
            let values = self.same_names(base, blocks.is_empty(), &mut names)?;
            blocks.push(self.ssa.exit(values));
            if !mine.is_empty() {
                known = known.min(mine.known);
            }
            if self.eat(Bar).is_none() {
                break;
            }
            self.otherwise(&mine)?;
            mine = Failed::default();
            all.push(self.single(value, &mut mine)?);
        }
        if self.frame.tokens[start..self.frame.at]
            .iter()
            .any(|t| t.kind == EqEq)
        {
            return self.types.fail("an alternative cannot compare a name");
        }
        mine.known = mine.known.min(known);
        failed.append(mine);
        self.known.truncate(known);
        let first = self.ssa.meet(&blocks, names.iter().map(|n| n.1));
        for (i, (name, t)) in names.into_iter().enumerate() {
            self.locals.push((name, Arg::Data(t), first + i));
        }
        Some(Pat::Or(all))
    }

    /// Take the names that one alternative binds. They have to match `names`,
    /// which the first one fills.
    pub(super) fn same_names(
        &mut self,
        base: usize,
        first: bool,
        names: &mut Vec<(&'a str, Ty)>,
    ) -> Option<Vec<Val>> {
        let mut bound: Vec<_> = self.locals.drain(base..).collect();
        bound.retain(|b| !b.0.is_empty());
        bound.sort_unstable_by_key(|b| b.0);
        let mut values = Vec::with_capacity(bound.len());
        for (i, &(name, arg, v)) in bound.iter().enumerate() {
            let Arg::Data(t) = arg else { return None };
            let (v, t) = self.boxed((v, t))?;
            if first {
                let t = self.types.root(t);
                names.push((name, t));
            } else {
                let (_, first) = *names.get(i).filter(|n| n.0 == name)?;
                names[i].1 = self.types.common(first, t)?;
            }
            values.push(v);
        }
        (values.len() == names.len()).then_some(values)
    }

    /// One pattern, up to any `|`.
    fn single(&mut self, (v, t): Value, failed: &mut Failed) -> Option<Pat> {
        if !self.frame.certain {
            self.frame.outer = self.locals.len();
        }
        match self.kind() {
            Wild if !self.ranges() => {
                self.frame.at += 1;
                Some(Pat::Any)
            }
            Ident => {
                self.pattern((v, t))?;
                if self.eat(KwIs).is_some() {
                    return self.single((v, t), failed);
                }
                Some(Pat::Any)
            }
            LBrace => self.record_pattern((v, t), failed),
            LParen if let Some(n) = self.group_size() => self.grouped((v, t), n, failed),
            LParen => {
                self.frame.at += 1;
                let inner = self.alternatives((v, t), failed)?;
                self.eat(RParen)?;
                Some(inner)
            }
            TypeIdent => self.constructed((v, t), failed),
            Wild | Number | Char | Minus => self.numbered((v, t), failed),
            StrStart | EqEq => self.same((v, t), failed),
            LBracket => self.elements((v, t), failed, Some(RBracket)),
            _ => None,
        }
    }

    /// Whether the current token starts a range, as in `0..9` and `_..-1`.
    fn ranges(&self) -> bool {
        self.frame.tokens[self.frame.at + 1].kind == Dot
    }

    /// A string, or a name after `==`.
    fn same(&mut self, value: Value, failed: &mut Failed) -> Option<Pat> {
        let (other, pat) = if self.eat(EqEq).is_some() {
            if self.frame.certain {
                return self.types.fail("a binding cannot compare a name");
            }
            let name = self.take(Ident)?;
            let (Arg::Data(t), v) = self.lookup(name)? else {
                return None;
            };
            ((v, t), Pat::Equal)
        } else {
            self.eat(StrStart)?;
            let mut s = String::new();
            while let Some(text) = self.take(StrText) {
                s.push_str(&faun_syntax::literal::decode_text(text).ok()?);
            }
            self.eat(StrEnd)?;
            let v = self.ssa.literal(s.bytes().map(i64::from), TEXT);
            ((v, TEXT), Pat::Text(s))
        };
        let equal = self.equal(value, other)?;
        self.check(equal, failed);
        Some(pat)
    }

    /// A number, or a range from one number to another.
    fn numbered(&mut self, (v, t): Value, failed: &mut Failed) -> Option<Pat> {
        let ty = self.types.root(t);
        if !integer(ty) && !self.types.undecided(ty) {
            self.types.unify(ty, NAT)?;
        }
        let low = self.limit()?;
        if self.kind() != Dot {
            let equal = self.arithmetic(Bin::Eq, (v, t), low?)?;
            self.check(equal.0, failed);
            return Some(
                self.ssa
                    .number(low?.0)
                    .map_or(Pat::Some, |n| Pat::Number(n, n)),
            );
        }
        self.expect([Dot, Dot])?;
        let high = self.limit()?;
        let lower = low.map_or(Some(i64::MIN), |(v, _)| self.ssa.number(v));
        let upper = high.map_or(Some(i64::MAX), |(v, _)| self.ssa.number(v));
        if let (Some(a @ 0..), Some(b)) = (lower, upper)
            && a <= b
            && b < i64::MAX
            && let Some(word) = self.ssa.word(v)
        {
            // Below the range, the difference wraps to a large word.
            let [low, width] = [a, b - a].map(|n| self.ssa.int(n));
            let from = self.ssa.binary(Bin::Sub, word, low, U64);
            let test = self.ssa.binary(Bin::Le, from, width, BOOL);
            self.check(test, failed);
            return Some(Pat::Range(a, b));
        }
        for (op, limit) in [(Bin::Ge, low), (Bin::Le, high)] {
            if let Some(limit) = limit {
                let test = self.arithmetic(op, (v, t), limit)?;
                self.check(test.0, failed);
            }
        }
        Some(match (lower, upper) {
            (Some(a), Some(b)) => Pat::Range(a, b),
            _ => Pat::Some,
        })
    }

    /// A number in a pattern, or `None` for the open end of a range.
    #[allow(clippy::option_option, reason = "the outer one is a failure")]
    fn limit(&mut self) -> Option<Option<Value>> {
        if self.eat(Wild).is_some() {
            return Some(None);
        }
        let negative = self.eat(Minus).is_some();
        let token = self.frame.file.tokens[self.frame.at];
        matches!(token.kind, Number | Char).then_some(())?;
        self.frame.at += 1;
        self.literal(token, self.frame.file.source, negative)
            .map(Some)
    }

    /// How many members a tuple pattern has.
    fn group_size(&self) -> Option<usize> {
        let mut depth = 0;
        let mut commas = 1;
        let tokens = &self.frame.file.tokens[self.frame.at..];
        for (i, t) in tokens.iter().enumerate() {
            depth += i32::from(t.kind.is_opening()) - i32::from(t.kind.is_closing());
            if depth == 0 {
                return (commas > 1).then_some(commas);
            }
            let last = tokens[i + 1].kind == RParen;
            commas += usize::from(depth == 1 && t.kind == Comma && !last);
        }
        None
    }

    fn grouped(&mut self, value: Value, n: usize, failed: &mut Failed) -> Option<Pat> {
        if !untyped(value.1) || value.1 == crate::check::PAIR {
            self.types.expect(value.1, crate::check::tuple(n)?)?;
        }
        let members = self.members_of(value)?;
        (members.len() == n).then_some(())?;
        self.eat(LParen)?;
        let mut all = vec![];
        for (i, &member) in members.iter().enumerate() {
            self.separator(i)?;
            all.push(self.alternatives(member, failed)?);
        }
        self.end_args()?;
        Some(Pat::Case(0, 1, all))
    }

    pub(super) fn has_tag(&mut self, v: Val, c: &Constructor<'a>) -> Val {
        if let Some(test) = self.has_link(v, c) {
            return test;
        }
        let tag = self.case_of(v, c.ty);
        let index = self.ssa.int(c.index.into());
        self.ssa.binary(Bin::Eq, tag, index, BOOL)
    }

    /// The constructor that a name means without its type. If more than one type
    /// has it, the methods of each type use their own.
    fn bare_constructor(&mut self, name: &str, wanted: Option<Ty>) -> Option<&'a Constructor<'a>> {
        let file = self.frame.file;
        let template = wanted.map(|t| self.types.template(t));
        if file.library
            && let Some(wanted) = template
        {
            // The library doesn't import every set whose constructors it matches.
            if let Some(c) = self.constructors(wanted).find(|c| c.name == name) {
                return Some(c);
            }
        }
        let mut own = file.constructors.iter().filter(|c| c.name == name);
        let first = own.next();
        let shared = file.prelude.constructors.iter().filter(|c| c.0 == name);
        // A declared constructor hides one from the library.
        let shared = shared.filter(|c| {
            first.is_none() || self.home(c.1).is_some_and(|home| home.origin.is_none())
        });
        let shared =
            shared.filter_map(|&(_, ty, name)| self.constructors(ty).find(|c| c.name == name));
        let mut all = first.into_iter().chain(own).chain(shared);
        let Some(found) = all.next() else {
            return self.set_constructor(name, wanted);
        };
        if (found.ty == ERRORS || file.sets.contains(&found.ty))
            && !file.in_library()
            && file.methods.iter().any(|m| m.name == name)
        {
            return self.types.fail(format!("{name} is a type"));
        }
        if let Some(wanted) = template
            && let Some(c) = self.constructor_in_set(name, found.ty, wanted)
        {
            return Some(c);
        }
        let Some(other) = all.find(|c| c.ty != found.ty) else {
            if found.ty == ERRORS {
                return self.shared_error(name, self.place_errors());
            }
            return Some(found);
        };
        let all = [found, other].into_iter().chain(all).collect();
        self.one_constructor(name, all, wanted)
    }

    /// The constructor that a name means, if `all` of these types have one.
    fn one_constructor(
        &mut self,
        name: &str,
        mut all: Vec<&'a Constructor<'a>>,
        wanted: Option<Ty>,
    ) -> Option<&'a Constructor<'a>> {
        let file = self.frame.file;
        let declared = |c: &&Constructor<'_>| {
            c.ty != ERRORS && self.home(c.ty).is_some_and(|h| !h.sets.contains(&c.ty))
        };
        let at = self.frame.at - 1;
        let owner = file.methods.iter().find(|m| m.body.contains(&at));
        if !file.in_library() {
            // A method uses its own constructor. Outside the type, a shared
            // constructor name needs a qualifier even with a known result.
            let mut named = all.iter().copied().filter(declared);
            if let Some(methods) = owner
                && let Some(c) = named.clone().find(|c| c.ty == methods.ty)
            {
                return Some(c);
            }
            if let Some(c) = named.next() {
                if named.any(|other| other.ty != c.ty) {
                    return self.types.fail(format!("{name} is in more than one type"));
                }
                return Some(c);
            }
        }
        for c in all.iter_mut().filter(|c| c.ty == ERRORS) {
            *c = self.shared_error(name, self.place_errors())?;
        }
        let wanted = self.decided_type(wanted);
        let written = self.written_place();
        let wanted_type = self.types.template(wanted);
        for t in [written, Some(wanted_type), owner.map(|m| m.ty)] {
            if let Some(c) = all.iter().find(|c| Some(c.ty) == t) {
                return Some(c);
            }
        }
        self.unique_value(name, &all, wanted)
    }

    fn unique_value(
        &mut self,
        name: &str,
        all: &[&'a Constructor<'a>],
        wanted: Ty,
    ) -> Option<&'a Constructor<'a>> {
        // `(rest, Ok(End))` has the type inside that of the result.
        let mut inside = all.iter().filter(|c| self.types.mentions(wanted, c.ty));
        if let Some(c) = inside.next()
            && inside.next().is_none()
        {
            return Some(c);
        }
        // An error is only a value of its own if nothing else has the name.
        let mut values = all.iter().filter(|c| c.ty != ERRORS);
        if let Some(c) = values.next()
            && values.all(|other| other.ty == c.ty)
        {
            return Some(c);
        }
        self.types.fail(format!("{name} is in more than one type"))
    }

    /// The type of the place where the name before the parser is written, if it is known.
    fn written_place(&mut self) -> Option<Ty> {
        self.is_written_at(self.place.0)
            .then(|| self.types.template(self.place.1))
    }

    /// The errors that the signature or the declaration has for this place.
    fn place_errors(&self) -> Option<Errors> {
        let file = self.frame.file;
        if let Some(name) = file.tokens.get(self.frame.at - 1)
            && let Some(&def) = file.empties.get(&name.start)
            && let Some(set) = self.declared_errors(file, def, 0)
        {
            return Some(set);
        }
        let (start, errors) = self.place_errors?;
        self.is_written_at(start).then_some(errors)
    }

    fn is_written_at(&self, start: u32) -> bool {
        let name = self.frame.file.tokens.get(self.frame.at - 1);
        name.is_some_and(|name| name.start == start)
    }

    /// The constructor of the set `wanted` in another file, if the name also means one
    /// of `found` here.
    fn constructor_in_set(&self, name: &str, found: Ty, wanted: Ty) -> Option<&'a Constructor<'a>> {
        if wanted == found {
            return None;
        }
        let home = self.home(wanted).filter(|h| h.sets.contains(&wanted))?;
        home.constructors
            .iter()
            .find(|c| c.ty == wanted && c.name == name)
    }

    /// The constructor of a set in another file, which needs no import.
    #[cold]
    fn find_in_sets(&mut self, name: &str, wanted: Ty) -> Option<&'a Constructor<'a>> {
        let library = self.frame.file.library;
        (library || self.frame.file.prelude.sets.is_some()).then_some(())?;
        let files = self.files[..self.sources]
            .iter()
            .filter(|f| f.library == library);
        let all = files.flat_map(|f| f.constructors.iter().filter(|c| f.sets.contains(&c.ty)));
        let mut all = all.filter(|c| c.name == name);
        let found = all
            .clone()
            .find(|c| c.ty == wanted)
            .or_else(|| all.next())?;
        if found.ty != wanted && all.next().is_some() {
            return self.types.fail(format!("{name} is in more than one type"));
        }
        Some(found)
    }

    fn set_constructor(&mut self, name: &str, wanted: Option<Ty>) -> Option<&'a Constructor<'a>> {
        let compared = self.compared.filter(|c| self.is_written_at(c.0));
        let compared = compared.map(|c| self.types.template(c.1));
        let place = self.written_place().or(compared);
        if place == Some(ERRORS) {
            return self.shared_error(name, self.place_errors());
        }
        // In `{stdout: ToPipe(w)}`, a record from another file can give
        // the set of tags even before the call decides the record's type.
        if place.is_none()
            && let [.., field, colon, _] = &self.frame.tokens[..self.frame.at]
            && (field.kind, colon.kind) == (Ident, Colon)
            && let Some(set) =
                self.set_in_field(None, (field.text(self.frame.file.source), NAMED_FIELD))
            && let Some(c) = self.shared_error(name, Some(set))
            && self.one_of(c.name).is_some_and(|bit| bit & set != 0)
        {
            return Some(c);
        }
        let wanted = if let Some(place) = place {
            place
        } else {
            let wanted = self.decided_type(wanted);
            self.types.template(wanted)
        };
        if let Some(home) = self.home(wanted)
            && (home.library || place.is_some())
            && home.sets.contains(&wanted)
        {
            return self.constructors(wanted).find(|c| c.name == name);
        }
        self.find_in_sets(name, wanted)
    }

    /// The constructor that an expression names, if any. If more than one type has
    /// it, the function's result can decide.
    pub(super) fn constructor(&mut self) -> Option<&'a Constructor<'a>> {
        self.constructor_of(None)
    }

    /// The type of the value that a constructor makes or matches, if it is known.
    fn decided_type(&mut self, wanted: Option<Ty>) -> Ty {
        match wanted {
            Some(t) => self.types.root(t),
            None => self.expected_result(),
        }
    }

    /// The type that the current function returns, or that its nearest caller with a
    /// known result does.
    pub(super) fn expected_result(&mut self) -> Ty {
        let result = self.types.root(self.instances[self.frame.id].result);
        if self.unknown(result) {
            self.attempts.expected
        } else {
            result
        }
    }

    /// The constructor that a pattern for a value of the type `wanted` names, if any.
    fn constructor_of(&mut self, wanted: Option<Ty>) -> Option<&'a Constructor<'a>> {
        let start = self.frame.at;
        let file = self.frame.file;
        let name = self.take(TypeIdent)?;
        let found = if self.kind() == Dot && file.tokens[self.frame.at + 1].kind == TypeIdent {
            self.frame.at += 1;
            let tag = self.take(TypeIdent)?;
            file.scalar(name)
                .filter(|ty| !file.prelude.sealed.contains(ty))
                .and_then(|ty| self.constructors(ty).find(|c| c.name == tag))
        } else {
            let found = self.bare_constructor(name, wanted);
            // `Set.empty` names the type.
            found.filter(|c| self.kind() != Dot || c.fields.is_empty())
        };
        if found.is_none() {
            self.frame.at = start;
        }
        found
    }

    fn imported_pattern(&self, name: &str) -> Option<&'a str> {
        let imported = &self.frame.file.prelude.constructors;
        imported
            .iter()
            .find(|c| c.0 == name && matches!(c.1, crate::check::LIST | NAT))
            .map(|c| c.2)
    }

    fn integer_pattern(&mut self, (v, t): Value, name: &str, failed: &mut Failed) -> Option<Pat> {
        self.types.unify(t, INT)?;
        let negative = name == ty::NEGSUCC;
        let zero = self.ssa.int(0);
        let op = if negative { Bin::Lt } else { Bin::Ge };
        let test = self.ssa.binary(op, v, zero, BOOL);
        self.check(test, failed);
        self.eat(CallParen)?;
        let field = if negative {
            self.negative_successor(v)
        } else {
            v
        };
        let pat = self.alternatives((field, NAT), failed)?;
        self.end_args()?;
        Some(Pat::Case(u64::from(negative), 2, vec![pat]))
    }

    fn constructed(&mut self, (v, t): Value, failed: &mut Failed) -> Option<Pat> {
        let name = self.take(TypeIdent)?;
        let t = self.types.root(t);
        match name {
            ty::TRUE | ty::FALSE => {
                self.types.unify(t, BOOL)?;
                return Some(self.flag(v, name == ty::TRUE, failed));
            }
            ty::OK | ty::ERROR => return self.outcomes((v, t), name == ty::OK, failed),
            ty::POS | ty::NEGSUCC if self.frame.file.in_library() => {
                return self.integer_pattern((v, t), name, failed);
            }
            ty::SUCC => return self.natural_pattern((v, t), true, failed),
            _ => {}
        }
        if let Some(tag) = self.imported_pattern(name) {
            if matches!(tag, ty::ZERO | ty::SUCC) {
                return self.natural_pattern((v, t), tag == ty::SUCC, failed);
            }
            return self.elements((v, t), failed, (tag == ty::CONS).then_some(RParen));
        }
        if self.frame.file.in_library()
            && [ty::STR, ty::U8, ty::U16, ty::U32, ty::U64, ty::F64].contains(&name)
        {
            let scalar = self.frame.file.scalar(name)?;
            self.types.unify(t, scalar)?;
            return self.representation((v, scalar), failed);
        }
        let start = self.frame.at - 1;
        self.named_pattern((v, t), start, name, failed)
    }

    fn named_pattern(
        &mut self,
        (v, t): Value,
        start: usize,
        name: &'a str,
        failed: &mut Failed,
    ) -> Option<Pat> {
        // A result can bring its errors from a file the caller never imported.
        if self.is_union(t) && self.kind() != Dot {
            self.inferred_errors(self.frame.tokens[start].start, v);
            let c = self.shared_error(name, self.union_errors((v, t)))?;
            return self.with_fields(c, (v, t), failed);
        }
        self.frame.at = start;
        if t == FAILED {
            return self.error_tag(v, failed);
        }
        if let Some(c) = self.constructor_of(Some(t)) {
            return self.with_fields(c, (v, t), failed);
        }
        self.frame.at = start + 1;
        let owner = self.wrapped_record(name)?;
        self.types.unify(owner, t)?;
        self.wrapped((v, owner), failed)
    }

    /// Take the errors that inference found for a value which the pattern at `start` tests.
    fn inferred_errors(&mut self, start: u32, v: Val) {
        let file = self.frame.file;
        if self.errors_of(v).is_none()
            && let Some(&def) = file.empties.get(&start)
        {
            self.set_errors(v, self.declared_errors(file, def, 0));
        }
    }

    /// The bytes of a string, the bits of a float or the value of a fixed-width
    /// integer, which only the library can match.
    fn representation(&mut self, (v, t): Value, failed: &mut Failed) -> Option<Pat> {
        self.eat(CallParen)?;
        let inner = match t {
            TEXT => (v, BYTES),
            F64 => self.same_bits(v, U64),
            _ => (self.ssa.binary(Bin::To, v, v, NAT), NAT),
        };
        let pat = self.alternatives(inner, failed)?;
        self.end_args()?;
        Some(pat)
    }

    /// `Zero` or `Succ(n)`, after its name.
    fn natural_pattern(&mut self, (v, t): Value, succ: bool, failed: &mut Failed) -> Option<Pat> {
        self.types.unify(t, NAT)?;
        if !succ {
            let zero = self.ssa.int(0);
            let test = self.ssa.binary(Bin::Eq, v, zero, BOOL);
            self.check(test, failed);
            return Some(Pat::Number(0, 0));
        }
        let [zero, one] = [0, 1].map(|n| self.ssa.int(n));
        let test = self.ssa.binary(Bin::Ne, v, zero, BOOL);
        self.check(test, failed);
        self.eat(CallParen)?;
        let n = self.ssa.binary(Bin::Sub, v, one, NAT);
        let pat = self.alternatives((n, NAT), failed)?;
        self.end_args()?;
        Some(pat.successor())
    }

    /// `True` or `False`.
    fn flag(&mut self, v: Val, wanted: bool, failed: &mut Failed) -> Pat {
        let test = if wanted {
            v
        } else {
            let zero = self.ssa.int(0);
            self.ssa.binary(Bin::Eq, v, zero, BOOL)
        };
        self.check(test, failed);
        Pat::Case(u64::from(wanted), 2, vec![])
    }

    /// `Ok(x)` or `Error(tag)`, after its name.
    fn outcomes(&mut self, (v, t): Value, ok: bool, failed: &mut Failed) -> Option<Pat> {
        let (value, error) = self.halves((v, t))?;
        let code = self.code(value)?;
        self.eat(CallParen)?;
        if let Some((result, block)) = self.ssa.found.take() {
            (ok && result == v).then_some(())?;
            self.checked_block(block, failed);
        } else {
            let test = self.succeeds(code, ok);
            self.check(test, failed);
        }
        let field = if self.eat(Wild).is_some() {
            Pat::Any
        } else if ok {
            let value = self.success(value)?;
            self.alternatives(value, failed)?
        } else if let Some(error) = error {
            self.decide_error(error.1)?;
            let error = self.held(error)?;
            self.alternatives(error, failed)?
        } else if self.kind() == Ident || self.frame.tokens[self.frame.at + 1].kind == Bar {
            let error = self.failure(code);
            self.alternatives(error, failed)?
        } else {
            self.error_tag(code, failed)?
        };
        self.end_args()?;
        Some(Pat::Case(u64::from(ok), 2, vec![field]))
    }

    /// The fields after a constructor's name.
    fn with_fields(
        &mut self,
        c: &'a Constructor<'a>,
        (v, t): Value,
        failed: &mut Failed,
    ) -> Option<Pat> {
        let mut args = self.parameters_of(c.ty, t)?;
        let count = match c.variants {
            0 if self.is_union(c.ty) => self.errors_with((v, c.ty), c.name)?,
            0 => self.constructors(c.ty).count(),
            n => crate::wide(n),
        };
        if count != 1 {
            let test = self.has_tag(v, c);
            self.check(test, failed);
        }
        if !c.names.is_empty() {
            let fields = self.record_in((c, args), (v, t), failed)?;
            return Some(Pat::Case(c.index.into(), count, fields));
        }
        let mut fields = Vec::new();
        if !c.fields.is_empty() {
            // A tuple pattern has no name.
            self.eat(if c.name.is_empty() { LParen } else { CallParen })?;
            self.unpack(v, c)?;
            for (i, &field) in c.fields.iter().enumerate() {
                self.separator(i)?;
                if self.eat(Wild).is_some() {
                    continue;
                }
                let t = self.schema(c.ty, field, None, &mut args)?;
                let field = self.field_of(v, c.slot(i), t);
                self.member_errors(v, (field, t));
                self.field_errors(c.ty, (c.name, narrow(i)), (field, t));
                let pat = self.alternatives((field, t), failed)?;
                if !matches!(pat, Pat::Any) {
                    fields.resize(i, Pat::Any);
                    fields.push(pat);
                }
            }
            self.end_args()?;
        }
        Some(Pat::Case(c.index.into(), count, fields))
    }

    /// The pattern for the record in a constructor.
    fn record_in(
        &mut self,
        (c, args): Shape<'a>,
        value: Value,
        failed: &mut Failed,
    ) -> Option<Vec<Pat>> {
        self.eat(CallParen)?;
        let fields = if self.kind() == LBrace {
            self.named_fields(Some((c, args)), value, failed)?
        } else {
            // `R(record)` holds the same fields without the name.
            let mut values = Vec::with_capacity(c.names.len());
            let mut shape = Some((c, args));
            for name in &c.names {
                values.push((*name, self.field(shape.as_mut(), value, name)?.1));
            }
            let record = self.whole_record(&mut values, None, None)?;
            vec![self.alternatives(record, failed)?]
        };
        self.end_args()?;
        Some(fields)
    }

    /// The pattern `(log)` or `({events, *})` after the type `Log`.
    fn wrapped(&mut self, value: Value, failed: &mut Failed) -> Option<Pat> {
        self.eat(CallParen)?;
        let pat = if self.kind() == LBrace {
            self.record_pattern(value, failed)?
        } else {
            let record = self.converted(value, None)?;
            self.alternatives(record, failed)?
        };
        self.end_args()?;
        Some(pat)
    }

    fn record_pattern(&mut self, value: Value, failed: &mut Failed) -> Option<Pat> {
        let shape = self.named_shape(value.1);
        let fields = self.named_fields(shape, value, failed)?;
        let any = fields.iter().all(|f| matches!(f, Pat::Any));
        Some(if any {
            Pat::Any
        } else {
            Pat::Case(0, 1, fields)
        })
    }

    /// The fields in `{waiting: True, input: [first, *], *}`.
    fn named_fields(
        &mut self,
        mut shape: Option<Shape<'a>>,
        value: Value,
        failed: &mut Failed,
    ) -> Option<Vec<Pat>> {
        self.eat(LBrace)?;
        let count = if let Some((c, _)) = &shape {
            c.names.len()
        } else {
            let layout = self.types.layout(value.1);
            if layout == TUPLES {
                0
            } else {
                self.fields(layout)?.len()
            }
        };
        let mut fields = vec![None; count];
        while self.kind() != RBrace {
            if self.eat(Star).is_some() {
                for field in &mut fields {
                    field.get_or_insert(Pat::Any);
                }
                break;
            }
            let name = self.take(Ident)?;
            if self.eat(Colon).is_none() {
                matches!(self.kind(), Comma | RBrace).then_some(())?;
                self.frame.at -= 1;
            }
            let (i, field) = self.field(shape.as_mut(), value, name)?;
            let pat = self.alternatives(field, failed)?;
            fields[i].replace(pat).is_none().then_some(())?;
            if self.eat(Comma).is_none() {
                break;
            }
        }
        self.eat(RBrace)?;
        fields.into_iter().collect()
    }

    /// The index of the constructor that made a value.
    pub(super) fn case_of(&mut self, v: Val, t: Ty) -> Val {
        let known = self.known[self.frame.known..]
            .iter()
            .find(|k| k.0 == (v, 0));
        if let Some(&(_, tag)) = known {
            return tag;
        }
        if let Some(index) = self.link_index(v, t) {
            return index;
        }
        if !self.types.plain(t) {
            return self.field_of(v, 0, U32);
        }
        let first = self.constructors(t).next();
        let Some(start @ 1..) = first.and_then(|c| self.tag_start(c)) else {
            return v;
        };
        let start = self.ssa.int(start.into());
        let tag = self.ssa.binary(Bin::Shr, v, start, t);
        self.known.push(((v, 0), tag));
        tag
    }

    /// Read a field once for all the clauses that can use it.
    pub(super) fn field_of(&mut self, base: Val, i: usize, t: Ty) -> Val {
        let key = (base, narrow(i));
        if let Some(&(_, v)) = self.known[self.frame.known..].iter().find(|k| k.0 == key) {
            return v;
        }
        if let Some(v) = self.link_field(base, i, t) {
            self.known.push((key, v));
            return v;
        }
        let owner = self.ssa.ssa().repr[base.index()].ty();
        if self.types.nested(owner)
            && let Some(v) = self.member((base, owner), i)
        {
            self.known.push((key, v));
            return v;
        }
        if self.ssa.item_of(base).is_some() {
            let v = self.ssa.field(base, i, t);
            self.known.push((key, v));
            return v;
        }
        // A pattern for another tag can have a different layout.
        let (base, i) = if i < TAIL {
            (base, i)
        } else {
            let tail = self.ssa.bind(Inst::Field(base, narrow(TAIL)), TUPLES);
            (tail, i - TAIL)
        };
        let v = self.ssa.bind(Inst::Field(base, narrow(i)), t);
        self.known.push((key, v));
        v
    }

    /// How many patterns a list has before and after its `*`, if any.
    fn count(&self) -> Option<(usize, Option<usize>)> {
        let mut depth = 0;
        let (mut before, mut after) = (0, None);
        let mut starts = true;
        for t in &self.frame.file.tokens[self.frame.at..] {
            if t.kind.is_closing() {
                if depth == 0 {
                    return Some((before, after));
                }
                depth -= 1;
            } else if starts && t.kind == Star {
                after.replace(0).is_none().then_some(())?;
            } else if starts {
                *after.as_mut().unwrap_or(&mut before) += 1;
            }
            depth += usize::from(t.kind.is_opening());
            starts = depth == 0 && t.kind == Comma;
        }
        None
    }

    fn elements(&mut self, (v, t): Value, failed: &mut Failed, close: Option<Kind>) -> Option<Pat> {
        let mut t = self.types.root(t);
        if variable(t) || self.types.empty(t) {
            t = self.types.common(t, NATS)?;
        }
        if self.types.item(t).is_none() {
            return self.types.fail("expected a list");
        }
        let list = self.materialize((v, t));
        // `Nil` is `[]`, and `Cons(x, xs)` has one item before its rest.
        let counts = if close == Some(RBracket) {
            self.eat(LBracket)?;
            self.count()?
        } else if close.is_some() {
            self.eat(CallParen)?;
            (1, Some(0))
        } else {
            (0, None)
        };
        let pat = self.items_of(list, counts, close == Some(RBracket), failed)?;
        if let Some(close) = close {
            self.eat(Comma);
            self.eat(close)?;
        }
        Some(pat)
    }

    fn items_of(
        &mut self,
        list: Value,
        (before, after): (usize, Option<usize>),
        bracket: bool,
        failed: &mut Failed,
    ) -> Option<Pat> {
        let size = self.bound(list.0);
        let n = before + after.unwrap_or(0);
        if after.is_none() || n > 0 {
            let (op, bound) = match (after, n) {
                (Some(_), 1) => (Bin::Ne, 0),
                (Some(_), _) => (Bin::Ge, n),
                (None, _) => (Bin::Eq, n),
            };
            let bound = self.ssa.int(bound.try_into().ok()?);
            let test = self.ssa.binary(op, size, bound, BOOL);
            self.check(test, failed);
        }
        let mut items = Vec::with_capacity(n);
        for i in 0..before {
            self.separator(i)?;
            let at = self.ssa.int(i.try_into().ok()?);
            items.push(self.element_at(list, at, failed)?);
        }
        let pat = if let Some(after) = after {
            self.separator(before)?;
            if bracket {
                self.eat(Star)?;
            } else if matches!(self.kind(), Comma | RParen) {
                return None;
            }
            self.ending(list, size, (before, after), failed)?
        } else {
            Pat::Case(0, 2, vec![])
        };
        Some(
            items
                .into_iter()
                .rev()
                .fold(pat, |tail, item| Pat::Case(1, 2, vec![item, tail])),
        )
    }

    /// The `*rest, a, b` that ends a list.
    fn ending(
        &mut self,
        list: Value,
        size: Val,
        (before, after): (usize, usize),
        failed: &mut Failed,
    ) -> Option<Pat> {
        if let Some(name) = self.take(Ident) {
            self.rests.push(Rest {
                name,
                list,
                size,
                before,
                after,
            });
        } else if !matches!(self.kind(), Comma | RBracket | Wild) && after == 0 {
            let (mut xs, t) = list;
            if before > 0 {
                let start = self.ssa.int(before.try_into().ok()?);
                xs = self.ssa.suffix(xs, start, t);
            }
            return self.alternatives((xs, t), failed);
        } else {
            self.eat(Wild);
        }
        let mut items = Vec::with_capacity(after);
        for i in 0..after {
            self.eat(Comma)?;
            let back = self.ssa.int((after - i).try_into().ok()?);
            let at = self.ssa.binary(Bin::Sub, size, back, U64);
            items.push(self.element_at(list, at, failed)?);
        }
        Some(if items.is_empty() {
            Pat::Any
        } else {
            Pat::End(items)
        })
    }

    fn element_at(&mut self, list: Value, at: Val, failed: &mut Failed) -> Option<Pat> {
        if self.eat(Wild).is_some() {
            return Some(Pat::Any);
        }
        let item = self.read(list, at)?;
        self.alternatives(item, failed)
    }

    /// Bind the ends of lists, now that every check has passed.
    #[inline]
    fn rests(&mut self) -> Option<()> {
        self.rests_from(0)
    }

    /// The same without the first ones, which belong to the pattern around this one.
    fn rests_from(&mut self, first: usize) -> Option<()> {
        for rest in self.rests.split_off(first) {
            let (v, t) = rest.list;
            let start = self.ssa.int(rest.before.try_into().ok()?);
            let xs = if rest.before > 0 && rest.after == 0 {
                self.ssa.suffix(v, start, t)
            } else {
                let others = self.ssa.int((rest.before + rest.after).try_into().ok()?);
                let size = self.ssa.binary(Bin::Sub, rest.size, others, U64);
                self.ssa.host(Host::Sublist, &[v, start, size], t)
            };
            self.available(rest.name, self.locals.len())?;
            self.locals.push((rest.name, Arg::Data(t), xs));
        }
        Some(())
    }

    /// A pattern that has to match every value.
    pub(super) fn certainly(&mut self, value: Value, alternatives: bool) -> Option<()> {
        let (base, known) = (self.locals.len(), self.known.len());
        let mut failed = Failed::default();
        // A binding can have the name of an earlier one.
        let certain = std::mem::replace(&mut self.frame.certain, true);
        let pat = if alternatives {
            self.alternatives(value, &mut failed)?
        } else {
            self.single(value, &mut failed)?
        };
        self.frame.certain = certain;
        self.rests()?;
        self.distinct(base)?;
        if !matches!(pat, Pat::Any) {
            self.covered(
                &mut vec![pat],
                &mut vec![],
                (&[(Arg::Data(value.1), value.0)], true),
                &failed,
                false,
            )?;
        }
        self.known.truncate(known);
        Some(())
    }

    /// `value is pattern`. A constructor that binds nothing gives a plain
    /// comparison. Other patterns add their checks to `failed`.
    pub(super) fn matches(&mut self, (v, t): Value, failed: &mut Failed) -> Option<Value> {
        self.resolve_argument((v, t))?;
        let tokens = &self.frame.file.tokens[self.frame.at..];
        let fields = tokens[1..]
            .iter()
            .position(|t| !matches!(t.kind, CallParen | Wild | Comma));
        let binds = tokens[1].kind == CallParen && tokens[1 + fields?].kind != RParen;
        let ty = self.types.root(t);
        if tokens[0].kind == TypeIdent && !binds {
            let call = tokens[1].kind == CallParen;
            match tokens[0].text(self.frame.file.source) {
                name @ (ty::OK | ty::ERROR) if call => {
                    return Some((self.succeeded((v, ty), name == ty::OK)?, BOOL));
                }
                ty::OK | ty::ERROR | ty::TRUE | ty::FALSE => {}
                _ => {
                    if let Some(c) = self.constructor_of(Some(ty)) {
                        return Some((self.constructed_by(c, (v, ty))?, BOOL));
                    }
                }
            }
        }
        let outer = self.frame.outer;
        let value = self.materialize((v, t));
        if matches!(self.single(value, failed)?, Pat::Equal) {
            return self.types.fail("compare the whole value with ==");
        }
        self.rests()?;
        self.frame.outer = outer;
        // An irrefutable pattern binds names but supplies no branch to fail.
        let test = if failed.is_empty() {
            self.ssa.bind(Inst::Num(1), BOOL)
        } else {
            Val::NONE
        };
        Some((test, BOOL))
    }

    /// The comparison for `Ok(_)` or `Error(_)`.
    fn succeeded(&mut self, (v, t): Value, ok: bool) -> Option<Val> {
        let value = self.halves((v, t))?.0;
        let code = self.code(value)?;
        self.expect([TypeIdent, CallParen])?;
        self.frame.at += 1;
        self.end_args()?;
        Some(self.succeeds(code, ok))
    }

    /// The comparison for a constructor whose fields are all `_`.
    fn constructed_by(&mut self, c: &Constructor<'a>, (v, t): Value) -> Option<Val> {
        self.parameters_of(c.ty, t)?;
        let test = self.has_tag(v, c);
        if !c.fields.is_empty() {
            self.eat(CallParen)?;
            for i in 0..c.fields.len() {
                self.separator(i)?;
                self.eat(Wild)?;
            }
            self.end_args()?;
        }
        Some(test)
    }

    /// A line such as `send!(x)?` may discard the success value of the
    /// effect. A nested effect in `decode(read!())?` does not qualify.
    fn tried_effect(&self, start: usize) -> bool {
        let mut line = &self.frame.tokens[start..self.frame.at];
        while let Some(last) = line.last() {
            if last.kind == Kind::Question {
                line = &line[..line.len() - 1];
                continue;
            }
            if !last.kind.is_closing() {
                return false;
            }
            let mut depth = 0;
            let Some(open) = line.iter().rposition(|t| {
                depth += i32::from(t.kind.is_closing()) - i32::from(t.kind.is_opening());
                depth == 0
            }) else {
                return false;
            };
            if open == 0 && line[0].kind == LParen {
                line = &line[1..line.len() - 1];
                continue;
            }
            let head = if line[open].kind == LBrace {
                open.checked_sub(2)
            } else {
                open.checked_sub(1)
            };
            return head.is_some_and(|i| line[i].kind == EffectIdent);
        }
        false
    }

    /// Lines of a block after its bindings. `test else return value` leaves
    /// unless the test succeeds, and the names it binds stay in scope.
    pub(super) fn lines(&mut self, next: u16) -> Option<Value> {
        loop {
            self.bindings(next)?;
            let base = self.locals.len();
            let mut failed = Failed::default();
            let start = self.frame.at;
            let value = self.line(next, &mut failed)?;
            if self.eat(KwElse).is_some() {
                self.eat(KwReturn)?;
                if value.0 != Val::NONE {
                    self.types.unify(value.1, BOOL)?;
                    self.check(value.0, &mut failed);
                }
                let passed = self.ssa.exit([]);
                let bound = self.locals.split_off(base);
                let read = self.known.split_off(failed.known.min(self.known.len()));
                self.otherwise(&failed)?;
                self.early_return(next)?;
                // Only the successful path reads these fields and binds these names.
                self.known.truncate(failed.known);
                self.locals.extend(bound);
                self.known.extend(read);
                self.ssa.meet(&[passed], []);
                continue;
            }
            let value = self.decided(value, &failed, base)?;
            // A try on its own line can return early even in a pure function.
            if matches!(self.kind(), RParen | Comma) {
                return Some(value);
            }
            if self.frame.tokens[self.frame.at - 1].kind == Kind::Question
                && !self.tried_effect(start)
            {
                self.types.unify(value.1, TUPLES)?;
            } else if !self.effects() && !self.calls_dbg(start) {
                let line = &self.frame.tokens[start..self.frame.at];
                let branch = line[0].kind == KwIf || line.iter().any(|t| t.kind == KwIs);
                if !branch || self.types.root(value.1) != TUPLES {
                    return Some(value);
                }
            }
        }
    }

    fn calls_dbg(&self, line: usize) -> bool {
        let tokens = &self.frame.tokens[line..];
        tokens[1].kind == CallParen && tokens[0].text(self.frame.file.source) == "dbg"
    }

    /// `decided`, without a call for the many expressions that can't fail.
    #[inline]
    pub(super) fn checked(&mut self, value: Value, failed: Checks, base: usize) -> Option<Value> {
        if failed.is_none() && value.0 != Val::NONE {
            return Some(value);
        }
        self.decided(value, &failed.unwrap_or_default(), base)
    }

    /// The value of a condition whose checks can have failed.
    pub(super) fn decided(&mut self, value: Value, failed: &Failed, base: usize) -> Option<Value> {
        let passed = value.0 == Val::NONE;
        if failed.is_empty() && !passed {
            return Some(value);
        }
        self.types.unify(value.1, BOOL)?;
        self.locals.truncate(base);
        let a = if passed {
            self.ssa.bind(Inst::Num(1), BOOL)
        } else {
            value.0
        };
        if failed.is_empty() {
            return Some((a, BOOL));
        }
        let yes = self.ssa.block();
        let no = self.otherwise(failed)?;
        let b = self.ssa.bind(Inst::Num(0), BOOL);
        let v = self.ssa.join(Val::NONE, (yes, [a]), (no, [b]), [BOOL]);
        Some((v, BOOL))
    }

    /// Build a value from fields that are already checked.
    pub(super) fn build(&mut self, c: &Constructor<'a>, fields: &[Value], ty: Ty) -> Value {
        let value = self.build_fields(c, fields, ty);
        if self.is_union(ty) {
            self.set_errors(value.0, self.one_of(c.name));
        }
        value
    }

    fn build_fields(&mut self, c: &Constructor<'a>, fields: &[Value], ty: Ty) -> Value {
        if let Some(v) = self.pack(c, fields).or_else(|| self.link(c, fields)) {
            return (v, ty);
        }
        if fields.is_empty() {
            let tag = i64::from(c.index);
            return match self.types.width(c.ty) {
                Some(n) => (self.ssa.empty(tag, n.into(), ty), ty),
                None => (self.ssa.literal([tag], ty), ty),
            };
        }
        let (fields, rest) = fields.split_at(fields.len().min(TAIL - c.slot(0)));
        let tail = (!rest.is_empty()).then(|| self.ssa.record(rest.iter().map(|f| f.0), TUPLES));
        let tag = (c.slot(0) != 0).then(|| self.ssa.int(c.index.into()));
        // A list reads every word of an item from its record.
        let words = self.types.width(c.ty).map_or(0, usize::from);
        let missing = words.saturating_sub(c.slot(fields.len()));
        let zero = (missing != 0).then(|| self.ssa.missing());
        let slots = tag.into_iter().chain(fields.iter().map(|f| f.0));
        let slots = slots.chain(tail);
        let zeros = zero
            .into_iter()
            .flat_map(|z| std::iter::repeat_n(z, missing));
        (self.ssa.record(slots.chain(zeros), ty), ty)
    }

    pub(super) fn construct(&mut self, c: &'a Constructor<'a>, next: u16) -> Option<Value> {
        if !c.names.is_empty() {
            let fields = self.written_fields(c, next)?;
            return self.construct_from(c, &fields);
        }
        let generic = self.types.is_generic(c.ty);
        let mut fields = Vec::with_capacity(c.fields.len());
        if !c.fields.is_empty() {
            self.eat(CallParen)?;
            for (i, &t) in c.fields.iter().enumerate() {
                self.separator(i)?;
                // A field without the type's parameters has a known type.
                fields.push(match self.schema(c.ty, t, None, &mut vec![]) {
                    Some(t) => (self.part_of(t, next)?, t),
                    None if generic => self.expr(next)?,
                    None => return None,
                });
            }
            self.end_args()?;
        }
        if generic {
            return self.construct_from(c, &fields);
        }
        Some(self.build(c, &fields, c.ty))
    }

    /// The fields in `Map({slots, size})`, in the order of their declaration.
    fn written_fields(&mut self, c: &'a Constructor<'a>, next: u16) -> Option<Vec<Value>> {
        self.expect([CallParen, LBrace])?;
        let mut fields = vec![None; c.names.len()];
        let mut spread = None;
        while self.kind() != RBrace {
            if self.eat(Star).is_some() {
                spread = Some(self.expr(next)?);
                self.take(Comma);
                break;
            }
            let name = self.take(Ident)?;
            if self.eat(Colon).is_none() {
                self.frame.at -= 1;
            }
            let i = c.names.iter().position(|&n| n == name)?;
            let value = self.part(None, next)?;
            fields[i].replace(value).is_none().then_some(())?;
            if self.eat(Comma).is_none() {
                break;
            }
        }
        self.eat(RBrace)?;
        self.end_args()?;
        if let Some((v, t)) = spread {
            let mut shape = Some((c, self.parameters_of(c.ty, t)?));
            for (field, name) in fields.iter_mut().zip(&c.names) {
                if field.is_none() {
                    *field = Some(self.field(shape.as_mut(), (v, t), name)?.1);
                }
            }
        }
        fields.into_iter().collect()
    }

    /// Call a constructor as a function.
    pub(super) fn construct_from(&mut self, c: &Constructor<'a>, args: &[Value]) -> Option<Value> {
        (args.len() == c.fields.len()).then_some(())?;
        let mut args: Vec<_> = args.iter().map(|&v| self.materialize(v)).collect();
        if self.valued && !self.types.is_generic(c.ty) {
            for (arg, &t) in args.iter_mut().zip(&*c.fields) {
                let t = self.schema(c.ty, t, None, &mut vec![])?;
                *arg = self.kept_as(*arg, t)?;
            }
        }
        let ty = if self.types.is_generic(c.ty) {
            self.types.fresh()
        } else {
            c.ty
        };
        let ty = self.fit(c, &args, ty)?;
        Some(self.build(c, &args, ty))
    }

    /// The type `ty` that a constructor makes, after these fields decide its
    /// parameters.
    pub(super) fn fit(&mut self, c: &Constructor<'a>, args: &[Value], ty: Ty) -> Option<Ty> {
        let mut params = self.parameters_of(c.ty, ty)?;
        for (&field, &v) in c.fields.iter().zip(args) {
            // An earlier field can decide the type of a later one.
            let expected = self.schema(c.ty, field, None, &mut params);
            let v = self.typed_as(v, expected.unwrap_or(NUM))?;
            let actual = self.types.root(v.1);
            match expected {
                None => {
                    // The items decide the parameters of the type.
                    self.schema(c.ty, field, Some(actual), &mut params)?;
                }
                Some(t) => {
                    self.types.unify(actual, t)?;
                }
            }
        }
        self.types.layout(ty);
        Some(self.types.root(ty))
    }

    pub(super) fn parameters_of(&mut self, template: Ty, t: Ty) -> Option<Bindings> {
        if self.types.is_generic(template) {
            let root = self.types.expect(t, template)?;
            (0..self.types.parameters(template))
                .map(|i| self.types.given(root, i).map(Some))
                .collect()
        } else {
            self.types.unify(t, template)?;
            Some(vec![])
        }
    }

    pub(super) fn schema(
        &mut self,
        ty: Ty,
        t: Ty,
        actual: Option<Ty>,
        args: &mut Bindings,
    ) -> Option<Ty> {
        if t < SCHEMA {
            return Some(t);
        }
        let file = self.home(ty)?;
        self.resolve(&file.all_types(), file.schema_type(t), actual, args)
    }
}

#[test]
fn cover_nested_cases() {
    let case = |i, fields| Pat::Case(i, 2, fields);
    let any = || Pat::Any;
    let pair = |i| case(i, vec![]);
    let rows = [
        pair(0),
        any(),
        any(),
        pair(0),
        case(1, vec![pair(0)]),
        any(),
    ];
    assert_eq!(reach(&rows[..4], 2, true), (true, false));
    assert_eq!(
        reach(&[any(), pair(0), any(), pair(1)], 2, true),
        (true, true)
    );
    // The first row constrains only the first field, the second only the last.
    let partial = [case(1, vec![pair(0)]), case(1, vec![any(), pair(1)])];
    let earlier = [&partial[0], &partial[1]];
    assert!(useful(&earlier, &[&pair(1)]));
    assert!(!useful(&earlier, &[&case(1, vec![pair(0), pair(0)])]));
    assert!(!useful(&[&pair(1)], &[&partial[1]]));
    let rows: Vec<_> = rows.iter().collect();
    let rest = [case(1, vec![case(1, vec![any()])]), case(1, vec![any()])];
    let query = |p: &[Pat]| useful(&rows, &p.iter().collect::<Vec<_>>());
    assert!(query(&rest));
    assert!(useful(&[&Pat::Case(u64::MAX, 0, vec![])], &[&any()]));
    assert!(query(&[any(), any()]));
    assert!(!query(&[case(0, vec![]), any()]));
    assert!(!query(&[Pat::Or(vec![case(0, vec![])]), any()]));
    assert!(!query(&[
        case(1, vec![case(0, vec![])]),
        case(1, vec![any()])
    ]));
}

#[test]
fn intervals_keep_the_other_columns_of_each_row() {
    use Pat::{Any, Case, Number, Range};
    let yes = || Case(1, 2, vec![]);
    let no = || Case(0, 2, vec![]);
    let rows = [Range(0, 3), Any, Range(4, 9), yes(), Number(6, 6), no()];
    let earlier: Vec<_> = rows.iter().collect();
    assert!(!useful(&earlier, &[&Range(2, 7), &yes()]));
    assert!(useful(&earlier, &[&Range(2, 7), &no()]));
    assert!(!useful(&earlier, &[&Number(6, 6), &Any]));
    assert!(useful(&earlier, &[&Number(7, 7), &Any]));
    let hidden = [Range(0, i64::MAX), Number(0, 0), Any.successor()];
    assert!(!redundant(&hidden, 1, 1));
    assert!(!redundant(&hidden, 1, 2));
    // Even adjacent ranges need a catch-all.
    assert!(useful(
        &[&Range(i64::MIN, -1), &Range(0, i64::MAX)],
        &[&Any]
    ));
}
