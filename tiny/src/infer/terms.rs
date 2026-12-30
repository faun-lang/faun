//! Types while they are inferred, and unification.
use rustc_hash::FxHashMap;
use std::rc::Rc;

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
    Any,
    Numeral,
    Negative,
}

/// The fields of a record have one type each. Those of a tag can have several.
pub(super) type Row<'a> = Rc<[(&'a str, Rc<[T]>)]>;

#[derive(Clone, Debug)]
pub(super) enum Term<'a> {
    Link(T),
    Variable(u32, Kind),
    Apply(Head, Rc<[T]>),
    Record(Row<'a>, T),
    Tags(Row<'a>, T),
}

#[derive(Debug)]
pub(super) struct Terms<'a> {
    all: Vec<Term<'a>>,
    /// Whether each type had no variables when it was made.
    fixed: Vec<bool>,
    /// The types that a number can't have.
    pub(super) others: Vec<u32>,
    /// The parts of two types that the last unification couldn't make the same.
    pub(super) mismatch: Option<(T, T)>,
}

type Fields<'a> = Vec<(&'a str, Rc<[T]>)>;

impl<'a> Terms<'a> {
    pub(super) const CLOSED: T = 0;

    pub(super) fn new() -> Self {
        Self {
            all: vec![Term::Apply(Head::Closed, Rc::new([]))],
            fixed: vec![true],
            others: Vec::new(),
            mismatch: None,
        }
    }

    pub(super) fn add(&mut self, term: Term<'a>) -> T {
        let all = |types: &[T]| types.iter().all(|&t| self.fixed(t));
        let fixed = match &term {
            Term::Link(_) | Term::Variable(..) => false,
            Term::Apply(_, args) => all(args),
            Term::Record(fields, rest) | Term::Tags(fields, rest) => {
                self.fixed(*rest) && fields.iter().all(|f| all(&f.1))
            }
        };
        self.fixed.push(fixed);
        self.all.push(term);
        crate::ssa::narrow(self.all.len() - 1)
    }

    /// Whether a type has no variables, as far as is known.
    pub(super) fn fixed(&self, t: T) -> bool {
        self.fixed[crate::wide(t)]
    }

    pub(super) fn find(&self, mut t: T) -> T {
        while let Term::Link(next) = self.all[crate::wide(t)] {
            t = next;
        }
        t
    }

    pub(super) fn get(&self, t: T) -> Term<'a> {
        self.all[crate::wide(self.find(t))].clone()
    }

    pub(super) fn set(&mut self, t: T, term: Term<'a>) {
        let t = self.find(t);
        self.all[crate::wide(t)] = term;
    }

    pub(super) fn apply(&mut self, head: Head, args: impl Into<Rc<[T]>>) -> T {
        self.add(Term::Apply(head, args.into()))
    }

    pub(super) fn variable(&self, t: T) -> Option<(u32, Kind)> {
        match self.get(t) {
            Term::Variable(level, kind) => Some((level, kind)),
            _ => None,
        }
    }

    /// Whether this is `[]`, the type of a call that never returns.
    pub(super) fn never(&self, t: T) -> bool {
        matches!(self.get(t), Term::Tags(..))
            && matches!(self.row(t), (fields, Self::CLOSED) if fields.is_empty())
    }

    /// The fields or tags of a row, and what follows them.
    pub(super) fn row(&self, mut t: T) -> (Fields<'a>, T) {
        let mut all = Vec::new();
        while let Term::Record(fields, rest) | Term::Tags(fields, rest) = self.get(t) {
            all.extend(fields.iter().cloned());
            t = rest;
        }
        (all, self.find(t))
    }

    pub(super) fn parts(&self, t: T) -> Vec<T> {
        match self.get(t) {
            Term::Apply(_, args) => args.to_vec(),
            Term::Record(fields, rest) | Term::Tags(fields, rest) => {
                let parts = fields.iter().flat_map(|f| f.1.iter().copied());
                parts.chain([rest]).collect()
            }
            Term::Link(_) | Term::Variable(..) => Vec::new(),
        }
    }

    /// Visit each variable once for each place it has in the type.
    pub(super) fn variables(&self, t: T, visit: &mut impl FnMut(T, u32, Kind)) {
        if self.fixed(t) {
            return;
        }
        let mut pending = Vec::new();
        let mut next = Some(t);
        while let Some(t) = next {
            let t = self.find(t);
            match &self.all[crate::wide(t)] {
                &Term::Variable(level, kind) => visit(t, level, kind),
                Term::Apply(_, args) => pending.extend_from_slice(args),
                Term::Record(fields, rest) | Term::Tags(fields, rest) => {
                    pending.extend(fields.iter().flat_map(|f| f.1.iter().copied()));
                    pending.push(*rest);
                }
                Term::Link(_) => {}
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
            if level > to && level != GENERIC {
                self.set(v, Term::Variable(to, kind));
            }
        }
        Some(())
    }

    /// Keep a type from having a type for each use.
    pub(super) fn share(&mut self, t: T) {
        let _ = self.lower(t, 0, None);
    }

    fn bind(&mut self, v: T, t: T) -> Option<()> {
        let (level, kind) = self.variable(v)?;
        if let Some((other, theirs)) = self.variable(t) {
            // Once a body is finished, its callers can still differ on a type.
            let generic = level == GENERIC || other == GENERIC;
            let level = if generic { GENERIC } else { level.min(other) };
            self.set(t, Term::Variable(level, kind.max(theirs)));
        } else {
            let number = matches!(self.get(t), Term::Apply(Head::Named(id), _) if !self.others.contains(&id));
            (number || kind == Kind::Any).then_some(())?;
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
                (f == g && xs.len() == ys.len()).then_some(())?;
                xs.iter()
                    .zip(&*ys)
                    .try_for_each(|(&x, &y)| self.unify(x, y))
            }
            (Term::Record(..), Term::Record(..)) => self.rows(a, b, Term::Record),
            (Term::Tags(..), Term::Tags(..)) => self.rows(a, b, Term::Tags),
            _ => None,
        }
    }

    fn rows(&mut self, a: T, b: T, make: fn(Row<'a>, T) -> Term<'a>) -> Option<()> {
        let ((ours, end), (theirs, last)) = (self.row(a), self.row(b));
        let missing = |from: &Fields<'a>, to: &Fields<'a>| -> Fields<'a> {
            let new = from.iter().filter(|f| to.iter().all(|t| t.0 != f.0));
            new.cloned().collect()
        };
        for (name, types) in &ours {
            if let Some((_, others)) = theirs.iter().find(|f| f.0 == *name) {
                (types.len() == others.len()).then_some(())?;
                for (&x, &y) in types.iter().zip(&**others) {
                    self.unify(x, y)?;
                }
            }
        }
        let (left, right) = (missing(&ours, &theirs), missing(&theirs, &ours));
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
                let row = self.add(make(fields.into(), rest));
                self.variable(at)?;
                self.bind(at, row)?;
            }
        }
        Some(())
    }

    /// Let each use of a definition replace the variables from this level on.
    pub(super) fn generalize(&mut self, t: T, level: u32) {
        let mut found = Vec::new();
        self.variables(t, &mut |v, at, kind| found.push((v, at, kind)));
        for (v, at, kind) in found {
            if at >= level {
                self.set(v, Term::Variable(GENERIC, kind));
            }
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
        let list = |terms: &mut Self, all: &Rc<[T]>, new: &mut FxHashMap<T, T>| -> Rc<[T]> {
            all.iter().map(|&t| terms.copy(t, level, new)).collect()
        };
        let row = |terms: &mut Self, fields: &Row<'a>, new: &mut FxHashMap<T, T>| -> Row<'a> {
            let fields = fields.iter();
            fields.map(|f| (f.0, list(terms, &f.1, new))).collect()
        };
        let term = match self.get(t) {
            Term::Variable(GENERIC, kind) => {
                let copy = self.add(Term::Variable(level, kind));
                new.insert(t, copy);
                return copy;
            }
            Term::Apply(head, args) if !args.is_empty() => {
                Term::Apply(head, list(self, &args, new))
            }
            Term::Record(fields, rest) => {
                Term::Record(row(self, &fields, new), self.copy(rest, level, new))
            }
            Term::Tags(fields, rest) => {
                Term::Tags(row(self, &fields, new), self.copy(rest, level, new))
            }
            _ => return t,
        };
        self.add(term)
    }

    /// Whether two types are the same, apart from variables that nothing decides.
    pub(super) fn same(&self, a: T, b: T) -> bool {
        let (a, b) = (self.find(a), self.find(b));
        if a == b {
            return true;
        }
        match (self.get(a), self.get(b)) {
            (Term::Apply(one, xs), Term::Apply(two, ys)) => {
                one == two
                    && xs.len() == ys.len()
                    && xs.iter().zip(&*ys).all(|(&x, &y)| self.same(x, y))
            }
            (Term::Record(..), Term::Record(..)) | (Term::Tags(..), Term::Tags(..)) => {
                self.same(self.row(a).1, self.row(b).1) && self.same_fields(a, b)
            }
            _ => false,
        }
    }

    /// Whether two rows have the same fields so far.
    pub(super) fn same_fields(&self, a: T, b: T) -> bool {
        self.row(a).0.len() == self.row(b).0.len() && self.contains(a, b)
    }

    /// Whether a row has all the fields of another so far.
    pub(super) fn contains(&self, all: T, some: T) -> bool {
        let ((all, _), (some, _)) = (self.row(all), self.row(some));
        let equal = |xs: &[T], ys: &[T]| {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(&x, &y)| self.same(x, y))
        };
        let has = |f: &(&str, Rc<[T]>)| all.iter().any(|a| a.0 == f.0 && equal(&a.1, &f.1));
        some.iter().all(has)
    }

    /// Whether two types can still become the same.
    pub(super) fn fits(&self, a: T, b: T) -> bool {
        match (self.get(a), self.get(b)) {
            (Term::Variable(_, Kind::Any), _) | (_, Term::Variable(_, Kind::Any)) => true,
            (Term::Variable(..), other) | (other, Term::Variable(..)) => {
                matches!(other, Term::Variable(..) | Term::Apply(Head::Named(_), _))
            }
            (Term::Apply(one, xs), Term::Apply(two, ys)) => {
                one == two
                    && xs.len() == ys.len()
                    && xs.iter().zip(&*ys).all(|(&x, &y)| self.fits(x, y))
            }
            (x, y) => matches!(
                (x, y),
                (Term::Record(..), Term::Record(..)) | (Term::Tags(..), Term::Tags(..))
            ),
        }
    }
}
