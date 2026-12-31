//! Types while they are inferred, and unification.
use crate::{ssa::narrow, wide};
use rustc_hash::FxHashMap;
use std::ops::{Index, Range};

pub(super) type T = u32;

/// The level of a variable that each use of a definition replaces.
pub(super) const GENERIC: u32 = u32::MAX;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Head {
    /// The parameters, then the result.
    Function,
    Tuple,
    /// The end of a row without more fields or tags.
    Closed,
    /// A type variable in the signature of the body being read.
    Rigid(u32),
    /// An index into the types of the package and the library.
    Named(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Kind {
    /// An argument can still turn out to be a function.
    Any,
    /// Results, fields, type parameters and bound values cannot be functions.
    Value,
    Numeral,
    Negative,
}

impl Kind {
    pub(super) const fn numeric(self) -> bool {
        matches!(self, Self::Numeral | Self::Negative)
    }
}

/// The types from one place in [`Terms::parts`] to another.
#[derive(Clone, Copy, Debug)]
pub(super) struct List(u32, u32);

impl List {
    pub(super) fn range(self) -> Range<usize> {
        wide(self.0)..wide(self.1)
    }

    pub(super) const fn len(self) -> u32 {
        self.1 - self.0
    }
}

/// The name of a field or tag and its types. A field of a record has one.
pub(super) type Field<'a> = (&'a str, List);

/// The fields from one place in [`Terms::fields`] to another.
#[derive(Clone, Copy, Debug)]
pub(super) struct Row(u32, u32);

impl Row {
    fn range(self) -> Range<usize> {
        wide(self.0)..wide(self.1)
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Term {
    Link(T),
    /// The caller decides which fields can follow a `*` in this signature.
    Tail(u32),
    Variable(u32, Kind),
    Apply(Head, List),
    Record(Row, T),
    /// Whether the labels come from a signature. A join may extend the result of
    /// a call, but a test of it must use the tags that the signature names.
    Tags(Row, T, bool),
}

#[derive(Clone, Copy, Debug)]
pub(super) enum TagConflict<'a> {
    Fields(&'a str),
    Missing,
}

#[derive(Debug)]
pub(super) struct Terms<'a> {
    all: Vec<Term>,
    /// The types inside others.
    parts: Vec<T>,
    fields: Vec<Field<'a>>,
    /// Whether each type had no variables when it was made.
    fixed: Vec<bool>,
    /// The types that a number can't have.
    pub(super) others: Vec<u32>,
    /// The parts of two types that the last unification couldn't make the same.
    pub(super) mismatch: Option<(T, T)>,
    /// A comparison or pattern cannot add labels to a declared result.
    pub(super) testing: bool,
    pub(super) conflict: Option<TagConflict<'a>>,
}

impl Index<List> for Terms<'_> {
    type Output = [T];

    fn index(&self, list: List) -> &[T] {
        &self.parts[list.range()]
    }
}

impl<'a> Terms<'a> {
    pub(super) const CLOSED: T = 0;

    pub(super) fn new() -> Self {
        Self {
            all: vec![Term::Apply(Head::Closed, List(0, 0))],
            parts: Vec::new(),
            fields: Vec::new(),
            fixed: vec![true],
            others: Vec::new(),
            mismatch: None,
            testing: false,
            conflict: None,
        }
    }

    pub(super) fn add(&mut self, term: Term) -> T {
        let all = |types: List| self[types].iter().all(|&t| self.fixed(t));
        let fixed = match term {
            Term::Link(_) | Term::Variable(..) | Term::Tail(_) => false,
            Term::Apply(_, args) => all(args),
            Term::Record(row, rest) | Term::Tags(row, rest, _) => {
                self.fixed(rest) && self.fields[row.range()].iter().all(|f| all(f.1))
            }
        };
        self.fixed.push(fixed);
        self.all.push(term);
        narrow(self.all.len() - 1)
    }

    pub(super) fn list(&mut self, types: &[T]) -> List {
        let start = narrow(self.parts.len());
        self.parts.extend_from_slice(types);
        List(start, narrow(self.parts.len()))
    }

    /// One of the types in a list, by its place in the list's range.
    pub(super) fn part(&self, at: usize) -> T {
        self.parts[at]
    }

    /// The type of a field of a record.
    pub(super) fn one(&self, list: List) -> T {
        self.parts[list.range().start]
    }

    fn row_of(&mut self, fields: &[Field<'a>]) -> Row {
        let start = narrow(self.fields.len());
        self.fields.extend_from_slice(fields);
        Row(start, narrow(self.fields.len()))
    }

    pub(super) fn record(&mut self, fields: &[(&'a str, T)], rest: T) -> T {
        let start = narrow(self.fields.len());
        for &(name, t) in fields {
            let types = self.list(&[t]);
            self.fields.push((name, types));
        }
        self.add(Term::Record(Row(start, narrow(self.fields.len())), rest))
    }

    pub(super) fn tags(&mut self, tags: &[Field<'a>], rest: T, given: bool) -> T {
        let row = self.row_of(tags);
        self.add(Term::Tags(row, rest, given))
    }

    /// The type of what never has a value.
    pub(super) fn nothing(&mut self) -> T {
        self.tags(&[], Self::CLOSED, false)
    }

    /// Whether a type has no variables, as far as is known.
    pub(super) fn fixed(&self, t: T) -> bool {
        self.fixed[wide(t)]
    }

    pub(super) fn find(&self, mut t: T) -> T {
        while let Term::Link(next) = self.all[wide(t)] {
            t = next;
        }
        t
    }

    pub(super) fn get(&self, t: T) -> Term {
        self.all[wide(self.find(t))]
    }

    pub(super) fn set(&mut self, t: T, term: Term) {
        let t = self.find(t);
        self.all[wide(t)] = term;
    }

    pub(super) fn apply(&mut self, head: Head, args: &[T]) -> T {
        let args = self.list(args);
        self.add(Term::Apply(head, args))
    }

    pub(super) fn variable(&self, t: T) -> Option<(u32, Kind)> {
        match self.get(t) {
            Term::Variable(level, kind) => Some((level, kind)),
            _ => None,
        }
    }

    pub(super) fn tail(&self, t: T) -> bool {
        matches!(self.get(t), Term::Tail(_))
    }

    /// Whether this is `[]`, the type of a call that never returns.
    pub(super) fn never(&self, t: T) -> bool {
        matches!(self.get(t), Term::Tags(..))
            && matches!(self.row(t), (fields, Self::CLOSED) if fields.is_empty())
    }

    /// The fields or tags of a row, and what follows them.
    pub(super) fn row(&self, mut t: T) -> (Vec<Field<'a>>, T) {
        let mut all = Vec::new();
        while let Term::Record(row, rest) | Term::Tags(row, rest, _) = self.get(t) {
            for &field in &self.fields[row.range()] {
                // A library function and the one it takes can return the same error.
                if all.iter().all(|f: &Field<'_>| f.0 != field.0) {
                    all.push(field);
                }
            }
            t = rest;
        }
        (all, self.find(t))
    }

    /// The parameters and result of a function, or the arguments of a type.
    pub(super) fn args(&self, t: T) -> &[T] {
        match self.get(t) {
            Term::Apply(_, args) => &self[args],
            _ => &[],
        }
    }

    /// A method on a value takes its owner as the first parameter.
    pub(super) fn method(&self, owner: T, ty: T) -> Option<(usize, T)> {
        let Term::Apply(Head::Function, parts) = self.get(ty) else {
            return None;
        };
        let (&result, args) = self[parts].split_last()?;
        self.same(*args.first()?, owner)
            .then_some((args.len(), result))
    }

    /// Visit each variable once for each place it has in the type.
    pub(super) fn variables(&self, t: T, visit: &mut impl FnMut(T, u32, Kind)) {
        self.visit(t, |v, term| match term {
            Term::Variable(level, kind) => visit(v, level, kind),
            // A tail becomes an ordinary variable once we generalize the signature.
            Term::Tail(level) => visit(v, level, Kind::Any),
            _ => {}
        });
    }

    fn visit(&self, t: T, mut visit: impl FnMut(T, Term)) {
        if self.fixed(t) {
            return;
        }
        let mut pending = Vec::new();
        let mut next = Some(t);
        while let Some(t) = next {
            let t = self.find(t);
            let term = self.all[wide(t)];
            visit(t, term);
            match term {
                Term::Apply(_, args) => pending.extend_from_slice(&self[args]),
                Term::Record(row, rest) | Term::Tags(row, rest, _) => {
                    let fields = &self.fields[row.range()];
                    pending.extend(fields.iter().flat_map(|f| &self[f.1]));
                    pending.push(rest);
                }
                _ => {}
            }
            next = pending.pop();
        }
    }

    /// Lower the level of the variables in a type. `None` if `inside` is one.
    fn lower(&mut self, t: T, to: u32, inside: Option<T>) -> Option<()> {
        let mut found = Vec::new();
        self.variables(t, &mut |v, level, kind| found.push((v, level, kind)));
        for (v, level, kind) in found {
            (Some(v) != inside).then_some(())?;
            if level > to && level != GENERIC && !self.tail(v) {
                self.set(v, Term::Variable(to, kind));
            }
        }
        Some(())
    }

    /// Keep a type from having a type for each use.
    pub(super) fn share(&mut self, t: T) {
        let _ = self.lower(t, 0, None);
    }

    fn accepts(&self, kind: Kind, term: Term) -> bool {
        match (kind, term) {
            (Kind::Any, _) | (_, Term::Variable(..)) => true,
            (Kind::Value, _) => !matches!(term, Term::Apply(Head::Function, _)),
            (_, Term::Apply(Head::Named(id), _)) => !self.others.contains(&id),
            _ => false,
        }
    }

    fn bind(&mut self, v: T, t: T) -> Option<()> {
        let (level, kind) = self.variable(v)?;
        if let Some((other, theirs)) = self.variable(t) {
            // Once a body is finished, its callers can still differ on a type.
            let generic = level == GENERIC || other == GENERIC;
            let level = if generic { GENERIC } else { level.min(other) };
            self.set(t, Term::Variable(level, kind.max(theirs)));
        } else {
            self.accepts(kind, self.get(t)).then_some(())?;
            self.lower(t, level, Some(v))?;
        }
        self.set(v, Term::Link(t));
        Some(())
    }

    pub(super) fn unify(&mut self, a: T, b: T) -> Option<()> {
        let (a, b) = (self.find(a), self.find(b));
        if a == b {
            return Some(());
        }
        let found = self.join(a, b);
        if found.is_none() {
            self.mismatch.get_or_insert((a, b));
        }
        found
    }

    fn join(&mut self, a: T, b: T) -> Option<()> {
        match (self.get(a), self.get(b)) {
            (Term::Variable(..), _) => self.bind(a, b),
            (_, Term::Variable(..)) => self.bind(b, a),
            (Term::Apply(f, xs), Term::Apply(g, ys)) => {
                (f == g).then_some(())?;
                self.unify_all(xs, ys)
            }
            (Term::Record(..), Term::Record(..)) => self.rows(a, b, Term::Record),
            (Term::Tags(xs, x, left), Term::Tags(ys, y, right)) => {
                self.rows(a, b, |r, t| Term::Tags(r, t, false))?;
                // The same labels can be tested regardless of which arm came first.
                if left != right {
                    let (row, fields, rest) = if left { (b, ys, y) } else { (a, xs, x) };
                    self.set(row, Term::Tags(fields, rest, true));
                }
                Some(())
            }
            _ => None,
        }
    }

    fn unify_all(&mut self, xs: List, ys: List) -> Option<()> {
        (xs.len() == ys.len()).then_some(())?;
        let mut pairs = xs.range().zip(ys.range());
        pairs.try_for_each(|(x, y)| self.unify(self.parts[x], self.parts[y]))
    }

    fn missing(from: &[Field<'a>], to: &[Field<'a>]) -> Vec<Field<'a>> {
        from.iter()
            .copied()
            .filter(|f| to.iter().all(|t| t.0 != f.0))
            .collect()
    }

    fn rows(&mut self, a: T, b: T, make: fn(Row, T) -> Term) -> Option<()> {
        let ((ours, end), (theirs, last)) = (self.row(a), self.row(b));
        for (name, types) in &ours {
            if let Some((_, others)) = theirs.iter().find(|f| f.0 == *name)
                && self.unify_all(*types, *others).is_none()
            {
                if matches!(self.get(a), Term::Tags(..)) {
                    self.conflict = Some(TagConflict::Fields(name));
                }
                return None;
            }
        }
        let (left, right) = (Self::missing(&ours, &theirs), Self::missing(&theirs, &ours));
        let known = |t| self.testing && matches!(self.get(t), Term::Tags(_, _, true));
        if known(a) && !right.is_empty() || known(b) && !left.is_empty() {
            self.conflict = Some(TagConflict::Missing);
            return None;
        }
        if left.is_empty() && right.is_empty() {
            return self.unify(end, last);
        }
        (end != last).then_some(())?;
        let level = [end, last].into_iter().filter_map(|t| self.variable(t));
        let level = level.map(|v| v.0).min()?;
        let rest = match (left.is_empty(), right.is_empty()) {
            (true, _) => last,
            (_, true) => end,
            _ => self.add(Term::Variable(level, Kind::Any)),
        };
        for (at, fields) in [(end, right), (last, left)] {
            if !fields.is_empty() {
                self.variable(at)?;
                let row = self.row_of(&fields);
                let term = self.add(make(row, rest));
                self.bind(at, term)?;
            }
        }
        Some(())
    }

    /// Generalize the requirements and parameters before the result. A caller
    /// can supply more tags through them. Otherwise only a join can add tags.
    pub(super) fn generalize(&mut self, t: T, level: u32, result: bool) {
        let mut found = Vec::new();
        self.visit(t, |v, term| match term {
            Term::Variable(at, kind) if at >= level => {
                found.push((v, Term::Variable(GENERIC, kind)));
            }
            Term::Tail(at) if at >= level => found.push((v, Term::Variable(GENERIC, Kind::Any))),
            Term::Tags(row, rest, false) if result => {
                let mut end = rest;
                while let Term::Tags(_, more, _) = self.get(end) {
                    end = more;
                }
                if let Some((at, _)) = self.variable(end)
                    && (level..GENERIC).contains(&at)
                {
                    found.push((v, Term::Tags(row, rest, true)));
                }
            }
            _ => {}
        });
        for (v, term) in found {
            self.set(v, term);
        }
    }

    /// A type for one use, with new variables for those that each use replaces.
    pub(super) fn copy(&mut self, t: T, level: u32, new: &mut FxHashMap<T, T>) -> T {
        let t = self.find(t);
        if self.fixed(t) {
            return t;
        }
        if let Some(&copy) = new.get(&t) {
            return copy;
        }
        let term = match self.get(t) {
            Term::Variable(GENERIC, kind) => {
                let copy = self.add(Term::Variable(level, kind));
                new.insert(t, copy);
                return copy;
            }
            Term::Apply(head, args) if args.len() > 0 => {
                Term::Apply(head, self.copy_list(args, level, new))
            }
            Term::Record(row, rest) => {
                let row = self.copy_row(row, level, new);
                Term::Record(row, self.copy(rest, level, new))
            }
            Term::Tags(row, rest, given) => {
                let row = self.copy_row(row, level, new);
                Term::Tags(row, self.copy(rest, level, new), given)
            }
            _ => return t,
        };
        self.add(term)
    }

    fn copy_list(&mut self, list: List, level: u32, new: &mut FxHashMap<T, T>) -> List {
        let start = self.parts.len();
        self.parts.extend_from_within(list.range());
        let end = self.parts.len();
        for i in start..end {
            self.parts[i] = self.copy(self.parts[i], level, new);
        }
        List(narrow(start), narrow(end))
    }

    fn copy_row(&mut self, row: Row, level: u32, new: &mut FxHashMap<T, T>) -> Row {
        let start = self.fields.len();
        self.fields.extend_from_within(row.range());
        let end = self.fields.len();
        for i in start..end {
            self.fields[i].1 = self.copy_list(self.fields[i].1, level, new);
        }
        Row(narrow(start), narrow(end))
    }

    fn all_pairs(&self, xs: List, ys: List, test: fn(&Self, T, T) -> bool) -> bool {
        let mut pairs = self[xs].iter().zip(&self[ys]);
        xs.len() == ys.len() && pairs.all(|(&x, &y)| test(self, x, y))
    }

    /// Whether two types are the same, apart from variables that nothing decides.
    pub(super) fn same(&self, a: T, b: T) -> bool {
        let (a, b) = (self.find(a), self.find(b));
        if a == b {
            return true;
        }
        match (self.get(a), self.get(b)) {
            (Term::Apply(one, xs), Term::Apply(two, ys)) => {
                one == two && self.all_pairs(xs, ys, Self::same)
            }
            (Term::Record(..), Term::Record(..)) | (Term::Tags(..), Term::Tags(..)) => {
                self.same(self.row(a).1, self.row(b).1) && self.same_fields(a, b)
            }
            _ => false,
        }
    }

    /// Whether two rows have the same fields so far.
    pub(super) fn same_fields(&self, a: T, b: T) -> bool {
        self.has_row(a, b, Self::same)
    }

    /// Whether two rows have fields with the same names so far, whose types pass a test.
    pub(super) fn has_row(&self, a: T, b: T, test: fn(&Self, T, T) -> bool) -> bool {
        self.row(a).0.len() == self.row(b).0.len() && self.includes(a, b, test)
    }

    /// Whether a row has all the fields of another so far.
    pub(super) fn contains(&self, all: T, some: T) -> bool {
        self.includes(all, some, Self::same)
    }

    fn includes(&self, all: T, some: T, test: fn(&Self, T, T) -> bool) -> bool {
        let ((all, _), (some, _)) = (self.row(all), self.row(some));
        let has = |f: &Field<'_>| {
            let mut named = all.iter().filter(|a| a.0 == f.0);
            named.any(|a| self.all_pairs(a.1, f.1, test))
        };
        some.iter().all(has)
    }

    /// Whether two types can still become the same.
    pub(super) fn fits(&self, a: T, b: T) -> bool {
        match (self.get(a), self.get(b)) {
            (Term::Variable(_, k), t) | (t, Term::Variable(_, k)) => self.accepts(k, t),
            (Term::Apply(one, xs), Term::Apply(two, ys)) => {
                one == two && self.all_pairs(xs, ys, Self::fits)
            }
            (x, y) => matches!(
                (x, y),
                (Term::Record(..), Term::Record(..)) | (Term::Tags(..), Term::Tags(..))
            ),
        }
    }
}
