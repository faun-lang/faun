//! The patterns of arms and clauses: some name each constructor of a type
//! once, and some nest literals, ranges, alternatives and lists open at any
//! place in each other. `coverage` leaves out a row that nothing reaches,
//! and says when a last one must catch the rest.

use std::collections::HashMap;

use super::coverage::{is_useful, variants_of};
use super::{Generator, Scope};
use crate::program::{Declared, ListPattern, Pattern, Ty, Word};

/// How deep patterns nest in each other.
const DEEPEST: usize = 2;

/// What a match or a helper's clauses take apart.
pub(super) struct Taken {
    pub(super) tys: Vec<Ty>,
    /// Whether a signature writes the types, so that a `Result`'s row has
    /// every tag and a pattern may name one.
    pub(super) typed: bool,
}

/// A clause's or an arm's patterns.
pub(super) struct Row {
    pub(super) patterns: Vec<Pattern>,
    pub(super) is_guarded: bool,
}

impl Generator {
    /// Rows of patterns that together cover every value of what is taken,
    /// each matching one that the rows above it leave.
    pub(super) fn rows(&mut self, taken: &Taken, scope: &Scope) -> Vec<Row> {
        let candidates = if taken.tys.len() == 1 && self.rng.chance(45) {
            self.one_for_each_constructor(taken)
        } else {
            (0..2 + self.rng.below(4))
                .map(|_| {
                    let tys = taken.tys.iter();
                    tys.map(|ty| self.pattern(ty, taken.typed, scope, DEEPEST))
                        .collect()
                })
                .collect()
        };
        let mut rows: Vec<Row> = Vec::new();
        let mut unguarded = Vec::new();
        let last = taken.tys.iter().map(|_| self.name_or_wildcard()).collect();
        let candidates = candidates.into_iter().map(|row| (row, false));
        for (patterns, is_last) in candidates.chain([(last, true)]) {
            if !is_useful(&unguarded, &patterns, &taken.tys, &self.types) {
                continue;
            }
            let is_guarded = !is_last && self.rng.chance(18);
            if !is_guarded && !patterns.iter().any(compares) {
                unguarded.push(patterns.clone());
            }
            rows.push(Row {
                patterns,
                is_guarded,
            });
        }
        rows
    }

    /// A pattern that tests the one value taken.
    pub(super) fn tested_pattern(&mut self, taken: &Taken, scope: &Scope) -> Pattern {
        self.structured(&taken.tys[0], taken.typed, scope, DEEPEST)
    }

    /// Each constructor of the one type taken, now and then all but one,
    /// its fields bound to names.
    fn one_for_each_constructor(&mut self, taken: &Taken) -> Vec<Vec<Pattern>> {
        let ty = &taken.tys[0];
        let mut patterns = match ty {
            Ty::Nat | Ty::Word(_) => (0..=self.rng.below(3))
                .map(|_| Pattern::Number(self.number(ty)))
                .collect(),
            Ty::Int | Ty::Str => (0..=self.rng.below(3)).map(|_| self.literal(ty)).collect(),
            Ty::Bool => vec![Pattern::Truth(true), Pattern::Truth(false)],
            Ty::List(_) => {
                let (first, rest) = (self.name("e"), self.name("t"));
                let front = Pattern::front(Pattern::Bind(first), Pattern::Bind(rest));
                vec![Pattern::EMPTY, front]
            }
            Ty::Tuple(parts) => vec![Pattern::Tuple(self.names(parts, "c"))],
            Ty::Record(fields) => vec![Pattern::Record(self.names(fields, "c"))],
            Ty::Result(_) if taken.typed && self.rng.chance(50) => {
                let faults = self.each_variant(&Ty::Fault);
                let error = |fault| Pattern::Construct("Error".to_owned(), vec![fault]);
                let ok = Pattern::Construct("Ok".to_owned(), vec![Pattern::Bind(self.name("k"))]);
                std::iter::once(ok)
                    .chain(faults.into_iter().map(error))
                    .collect()
            }
            Ty::Float(_) | Ty::Open | Ty::Map(..) | Ty::Set(..) => Vec::new(),
            Ty::Fault if !taken.typed => Vec::new(),
            Ty::Result(_) | Ty::Fault | Ty::Named(_) => self.each_variant(ty),
        };
        if patterns.len() > 1 && self.rng.chance(25) {
            patterns.remove(self.rng.below(patterns.len()));
        }
        patterns.into_iter().map(|pattern| vec![pattern]).collect()
    }

    /// A pattern that matches every `ty`: a name, or a value with one
    /// constructor taken apart, or one whose variants all have such a field.
    pub(super) fn total_pattern(&mut self, ty: &Ty, prefix: &str) -> Pattern {
        if self.rng.chance(70) {
            return Pattern::Bind(self.name(prefix));
        }
        match ty {
            Ty::Tuple(parts) => Pattern::Tuple(self.total_patterns(parts, prefix)),
            Ty::Record(fields) => Pattern::Record(self.total_patterns(fields, prefix)),
            Ty::Named(_) => {
                let variants = variants_of(ty, &self.types);
                if let [(name, fields)] = &*variants {
                    let fields = self.total_patterns(fields, prefix);
                    return Pattern::Construct(name.clone(), fields);
                }
                let shared = variants[0].1.iter().find(|shared| {
                    let mut variants = variants.iter();
                    variants.all(|(_, fields)| fields.contains(shared))
                });
                let Some(shared) = shared else {
                    return Pattern::Bind(self.name(prefix));
                };
                let bound = Pattern::Bind(self.name(prefix));
                let alternative = |(name, fields): &(String, Vec<Ty>)| {
                    let at = fields.iter().position(|field| field == shared);
                    let mut parts = vec![Pattern::Wildcard; fields.len()];
                    parts[at.expect("every variant has the field")] = bound.clone();
                    Pattern::Construct(name.clone(), parts)
                };
                Pattern::Either(variants.iter().map(alternative).collect())
            }
            _ => Pattern::Bind(self.name(prefix)),
        }
    }

    fn total_patterns(&mut self, tys: &[Ty], prefix: &str) -> Vec<Pattern> {
        tys.iter()
            .map(|ty| self.total_pattern(ty, prefix))
            .collect()
    }

    fn each_variant(&mut self, ty: &Ty) -> Vec<Pattern> {
        variants_of(ty, &self.types)
            .into_iter()
            .map(|(name, fields)| Pattern::Construct(name, self.names(&fields, "f")))
            .collect()
    }

    fn names(&mut self, tys: &[Ty], prefix: &str) -> Vec<Pattern> {
        tys.iter()
            .map(|_| Pattern::Bind(self.name(prefix)))
            .collect()
    }

    fn name_or_wildcard(&mut self) -> Pattern {
        if self.rng.chance(80) {
            Pattern::Bind(self.name("m"))
        } else {
            Pattern::Wildcard
        }
    }

    /// A pattern for a `ty`, nested at most `depth` deep.
    fn pattern(&mut self, ty: &Ty, typed: bool, scope: &Scope, depth: usize) -> Pattern {
        if depth == 0 || self.rng.chance(30) {
            return self.name_or_wildcard();
        }
        match self.rng.below(20) {
            // A comparison is for a part of a value.
            0 | 5 if depth < DEEPEST => {
                let same = scope.variables.iter().filter(|(_, found)| found == ty);
                let same: Vec<_> = same.map(|(name, _)| name.clone()).collect();
                if same.is_empty() {
                    self.name_or_wildcard()
                } else {
                    Pattern::Equal(self.rng.pick(&same).clone())
                }
            }
            1 => {
                let pattern = self.structured(ty, typed, scope, depth);
                match pattern {
                    Pattern::Wildcard | Pattern::Bind(_) => pattern,
                    _ => Pattern::Whole(self.name("w"), Box::new(pattern)),
                }
            }
            2..=4 => self.either(ty, typed, depth),
            _ => self.structured(ty, typed, scope, depth),
        }
    }

    /// A pattern that names how a `ty` is built, where one can.
    fn structured(&mut self, ty: &Ty, typed: bool, scope: &Scope, depth: usize) -> Pattern {
        let all = |generator: &mut Self, tys: &[Ty]| -> Vec<Pattern> {
            tys.iter()
                .map(|ty| generator.pattern(ty, typed, scope, depth - 1))
                .collect()
        };
        match ty {
            Ty::Bool => Pattern::Truth(self.rng.chance(50)),
            Ty::Nat | Ty::Int | Ty::Word(_) if self.rng.chance(30) => self.range(ty),
            Ty::Nat | Ty::Int | Ty::Word(_) | Ty::Str => self.literal(ty),
            Ty::Tuple(parts) => Pattern::Tuple(all(self, parts)),
            Ty::Record(fields) => Pattern::Record(all(self, fields)),
            Ty::Float(_) | Ty::Open | Ty::Map(..) | Ty::Set(..) => self.name_or_wildcard(),
            Ty::Fault if !typed => self.name_or_wildcard(),
            Ty::Result(_) | Ty::Fault | Ty::Named(_) => {
                let variants = variants_of(ty, &self.types);
                let (name, fields) = self.rng.pick(&variants).clone();
                Pattern::Construct(name, all(self, &fields))
            }
            Ty::List(element) => {
                let front = vec![(**element).clone(); self.rng.below(4)];
                let front = all(self, &front);
                if self.rng.chance(25) {
                    return Pattern::List(ListPattern {
                        front,
                        rest: None,
                        back: Vec::new(),
                    });
                }
                let back = vec![(**element).clone(); self.rng.below(3)];
                Pattern::List(ListPattern {
                    front,
                    rest: Some(Box::new(self.name_or_wildcard())),
                    back: all(self, &back),
                })
            }
        }
    }

    /// Two alternatives binding the same names, or one where the second
    /// matches nothing the first does not.
    fn either(&mut self, ty: &Ty, typed: bool, depth: usize) -> Pattern {
        // An alternative cannot compare with a variable.
        let scope = Scope::default();
        let first = self.structured(ty, typed, &scope, depth);
        let second = self.structured(ty, typed, &scope, depth);
        let tys = std::slice::from_ref(ty);
        let above = [vec![first.clone()]];
        if !is_useful(&above, std::slice::from_ref(&second), tys, &self.types) {
            return first;
        }
        let mut left = bindings(&second, ty, &self.types);
        let mut kept = HashMap::new();
        let mut renamed = HashMap::new();
        for (name, bound) in bindings(&first, ty, &self.types) {
            if let Some(at) = left.iter().position(|(_, found)| *found == bound) {
                renamed.insert(left.remove(at).0, name.clone());
                kept.insert(name.clone(), name);
            }
        }
        Pattern::Either(vec![rebound(first, &kept), rebound(second, &renamed)])
    }

    /// A number or a string, as a pattern of its type.
    fn literal(&mut self, ty: &Ty) -> Pattern {
        match ty {
            Ty::Str => Pattern::Text(self.text()),
            Ty::Int => {
                let value = self.number(&Ty::Nat);
                if value > 0 && self.rng.chance(50) {
                    Pattern::Negative(value)
                } else {
                    Pattern::Number(value)
                }
            }
            Ty::Word(Word::U8) if self.rng.chance(40) => {
                Pattern::Character(*self.rng.pick(&['a', 'b', 'k', 'z', ' ', '!', '0', '9']))
            }
            _ => Pattern::Number(self.number(ty)),
        }
    }

    fn range(&mut self, ty: &Ty) -> Pattern {
        let (low, high) = (self.number(ty), self.number(ty));
        if low == high {
            return Pattern::Number(low);
        }
        let (low, high) = (low.min(high), low.max(high));
        let (low, high) = match self.rng.below(5) {
            0 if low > 0 => (Pattern::Number(low), Pattern::Wildcard),
            1 => (Pattern::Wildcard, Pattern::Number(high)),
            2 | 3 if *ty == Ty::Int => (
                Pattern::Negative(high),
                if self.rng.chance(50) || low == 0 {
                    Pattern::Number(low)
                } else {
                    Pattern::Negative(low)
                },
            ),
            _ => (Pattern::Number(low), Pattern::Number(high)),
        };
        Pattern::Range(Box::new(low), Box::new(high))
    }
}

/// Whether part of `pattern` compares with a variable, so that nobody can
/// say what it matches.
fn compares(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Equal(_) => true,
        Pattern::Tuple(parts)
        | Pattern::Record(parts)
        | Pattern::Construct(_, parts)
        | Pattern::Either(parts) => parts.iter().any(compares),
        Pattern::List(ListPattern { front, back, .. }) => front.iter().chain(back).any(compares),
        Pattern::Whole(_, pattern) => compares(pattern),
        _ => false,
    }
}

/// `pattern` with each name it binds replaced by the one `names` gives it,
/// and without those it does not have.
fn rebound(pattern: Pattern, names: &HashMap<String, String>) -> Pattern {
    let all = |patterns: Vec<Pattern>| -> Vec<Pattern> {
        patterns
            .into_iter()
            .map(|pattern| rebound(pattern, names))
            .collect()
    };
    match pattern {
        Pattern::Bind(name) => names
            .get(&name)
            .map_or(Pattern::Wildcard, |name| Pattern::Bind(name.clone())),
        Pattern::Whole(name, pattern) => {
            let pattern = rebound(*pattern, names);
            match names.get(&name) {
                Some(name) => Pattern::Whole(name.clone(), Box::new(pattern)),
                None => pattern,
            }
        }
        Pattern::Tuple(parts) => Pattern::Tuple(all(parts)),
        Pattern::Record(parts) => Pattern::Record(all(parts)),
        Pattern::Construct(name, parts) => Pattern::Construct(name, all(parts)),
        Pattern::Either(parts) => Pattern::Either(all(parts)),
        Pattern::List(ListPattern { front, rest, back }) => Pattern::List(ListPattern {
            front: all(front),
            rest: rest.map(|rest| Box::new(rebound(*rest, names))),
            back: all(back),
        }),
        other => other,
    }
}

/// The names `pattern` binds in a value of type `taken`, with their types.
pub(super) fn bindings(pattern: &Pattern, taken: &Ty, types: &[Declared]) -> Vec<(String, Ty)> {
    let all = |patterns: &[Pattern], tys: &[Ty]| -> Vec<(String, Ty)> {
        patterns
            .iter()
            .zip(tys)
            .flat_map(|(pattern, ty)| bindings(pattern, ty, types))
            .collect()
    };
    match (pattern, taken) {
        (Pattern::Bind(name), _) => vec![(name.clone(), taken.clone())],
        (Pattern::Whole(name, pattern), _) => {
            let mut bound = bindings(pattern, taken, types);
            bound.push((name.clone(), taken.clone()));
            bound
        }
        (Pattern::Either(patterns), _) => bindings(&patterns[0], taken, types),
        (Pattern::Tuple(parts), Ty::Tuple(tys)) | (Pattern::Record(parts), Ty::Record(tys)) => {
            all(parts, tys)
        }
        (Pattern::List(ListPattern { front, rest, back }), Ty::List(element)) => {
            let elements = front.iter().chain(back);
            let bound = elements.flat_map(|pattern| bindings(pattern, element, types));
            let rest = rest.iter().flat_map(|rest| bindings(rest, taken, types));
            bound.chain(rest).collect()
        }
        (Pattern::Construct(name, parts), _) => variants_of(taken, types)
            .iter()
            .find(|(variant, _)| variant == name)
            .map_or_else(Vec::new, |(_, fields)| all(parts, fields)),
        _ => Vec::new(),
    }
}
