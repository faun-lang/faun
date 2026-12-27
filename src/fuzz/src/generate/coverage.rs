//! Whether a row of patterns matches a value that none of the rows above it
//! does, as the frontend decides which clauses and arms can run and whether
//! together they cover every value.
//!
//! The first column is split by the constructors its type and its patterns
//! have, each row that takes one keeping patterns for its fields. Numbers and
//! strings are never covered by naming them, as in the language.

use crate::program::{Declared, FAULT_TAGS, ListPattern, Pattern, Ty, constructor_name};

/// How a value of a type can be built, as far as patterns tell apart.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Head {
    /// A variant of a tag or a declared type.
    Variant(String),
    Truth(bool),
    Integer(Integer),
    Text(&'static str),
    /// A list of this many elements.
    Length(usize),
    /// The only constructor of a tuple or a record.
    Parts,
    /// A value that no literal in the column names.
    Other,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Integer {
    is_negative: bool,
    size: u128,
}

impl Integer {
    /// Below zero, further from it comes first.
    const fn is_at_most(self, other: Self) -> bool {
        match (self.is_negative, other.is_negative) {
            (true, true) => self.size >= other.size,
            (false, false) => self.size <= other.size,
            (is_negative, _) => is_negative,
        }
    }
}

/// Whether some value matches `row` and none of the rows `above`: all
/// patterns for values of `tys`.
pub(super) fn is_useful(
    above: &[Vec<Pattern>],
    row: &[Pattern],
    tys: &[Ty],
    types: &[Declared],
) -> bool {
    let (Some((first, row_rest)), Some((ty, tys_rest))) = (row.split_first(), tys.split_first())
    else {
        return above.is_empty();
    };
    if above.iter().map(|row| &row[0]).chain([first]).all(is_name) {
        let above: Vec<_> = above.iter().map(|row| row[1..].to_vec()).collect();
        return is_useful(&above, row_rest, tys_rest, types);
    }
    let column = || above.iter().map(|row| &row[0]).chain([first]);
    heads(ty, column(), types).iter().any(|(head, fields)| {
        let above: Vec<_> = above
            .iter()
            .flat_map(|row| taken(&row[0], &row[1..], head, fields.len()))
            .collect();
        let tys: Vec<Ty> = fields.iter().chain(tys_rest).cloned().collect();
        taken(first, row_rest, head, fields.len())
            .iter()
            .any(|row| is_useful(&above, row, &tys, types))
    })
}

const fn is_name(pattern: &Pattern) -> bool {
    matches!(pattern, Pattern::Wildcard | Pattern::Bind(_))
}

/// The ways to build a `ty` that `column`'s patterns tell apart, each with
/// its fields' types.
fn heads<'a>(
    ty: &Ty,
    column: impl Iterator<Item = &'a Pattern>,
    types: &[Declared],
) -> Vec<(Head, Vec<Ty>)> {
    match ty {
        Ty::Bool => [false, true]
            .map(|truth| (Head::Truth(truth), Vec::new()))
            .to_vec(),
        Ty::Tuple(parts) | Ty::Record(parts) => vec![(Head::Parts, parts.clone())],
        Ty::Result(_) | Ty::Fault | Ty::Named(_) => variants_of(ty, types)
            .into_iter()
            .map(|(name, fields)| (Head::Variant(name), fields))
            .collect(),
        Ty::List(element) => {
            let longest = column.map(fixed).max().unwrap_or(0);
            (0..=longest + 1)
                .map(|length| (Head::Length(length), vec![(**element).clone(); length]))
                .collect()
        }
        Ty::Nat
        | Ty::Int
        | Ty::Word(_)
        | Ty::Float(_)
        | Ty::Open
        | Ty::Str
        | Ty::Map(..)
        | Ty::Set(..) => {
            let mut heads = vec![Head::Other];
            column.for_each(|pattern| literals(pattern, &mut heads));
            heads.into_iter().map(|head| (head, Vec::new())).collect()
        }
    }
}

/// The variants of a type that has some, by name, with their fields.
pub(super) fn variants_of(ty: &Ty, types: &[Declared]) -> Vec<(String, Vec<Ty>)> {
    match ty {
        Ty::Result(value) => vec![
            ("Ok".to_owned(), vec![(**value).clone()]),
            ("Error".to_owned(), vec![Ty::Fault]),
        ],
        Ty::Fault => FAULT_TAGS
            .iter()
            .map(|(name, fields)| ((*name).to_owned(), fields.to_vec()))
            .collect(),
        Ty::Named(declared) => {
            let variants = types[*declared].variants.iter().enumerate();
            variants
                .map(|(at, fields)| (constructor_name(*declared, at), fields.clone()))
                .collect()
        }
        _ => Vec::new(),
    }
}

/// How many elements of a list `pattern` names one by one.
fn fixed(pattern: &Pattern) -> usize {
    match pattern {
        Pattern::List(ListPattern { front, back, .. }) => front.len() + back.len(),
        Pattern::Either(patterns) => patterns.iter().map(fixed).max().unwrap_or(0),
        Pattern::Whole(_, pattern) => fixed(pattern),
        _ => 0,
    }
}

/// Adds the numbers and strings `pattern` names to `heads`.
fn literals(pattern: &Pattern, heads: &mut Vec<Head>) {
    let head = match pattern {
        Pattern::Text(text) => Head::Text(text),
        Pattern::Range(low, high) => {
            return [low, high].iter().for_each(|end| literals(end, heads));
        }
        Pattern::Either(patterns) => {
            return patterns.iter().for_each(|pattern| literals(pattern, heads));
        }
        Pattern::Whole(_, pattern) => return literals(pattern, heads),
        _ => match integer(pattern) {
            Some(integer) => Head::Integer(integer),
            None => return,
        },
    };
    if !heads.contains(&head) {
        heads.push(head);
    }
}

fn integer(pattern: &Pattern) -> Option<Integer> {
    let (is_negative, size) = match pattern {
        Pattern::Number(value) => (false, *value),
        Pattern::Negative(value) => (true, *value),
        Pattern::Character(character) => (false, u128::from(u32::from(*character))),
        _ => return None,
    };
    Some(Integer { is_negative, size })
}

/// The rows that `first` and then `rest` become where a value was built by
/// `head`, which has this many `fields`: none where `first` does not match it.
fn taken(first: &Pattern, rest: &[Pattern], head: &Head, fields: usize) -> Vec<Vec<Pattern>> {
    let of = |fields: Vec<Pattern>| vec![fields.into_iter().chain(rest.iter().cloned()).collect()];
    let when = |matches: bool| if matches { of(Vec::new()) } else { Vec::new() };
    match (first, head) {
        (Pattern::Wildcard | Pattern::Bind(_) | Pattern::Equal(_), _) => {
            of(vec![Pattern::Wildcard; fields])
        }
        (Pattern::Whole(_, pattern), _) => taken(pattern, rest, head, fields),
        (Pattern::Either(patterns), _) => patterns
            .iter()
            .flat_map(|pattern| taken(pattern, rest, head, fields))
            .collect(),
        (Pattern::Tuple(parts) | Pattern::Record(parts), _) => of(parts.clone()),
        (Pattern::Construct(name, parts), Head::Variant(variant)) if name == variant => {
            of(parts.clone())
        }
        (Pattern::List(ListPattern { front, rest, back }), Head::Length(length)) => {
            let named = front.len() + back.len();
            if named > *length || (rest.is_none() && named < *length) {
                return Vec::new();
            }
            let between = vec![Pattern::Wildcard; length - named];
            of([front.clone(), between, back.clone()].concat())
        }
        (Pattern::Truth(truth), Head::Truth(built)) => when(truth == built),
        (Pattern::Text(text), Head::Text(built)) => when(text == built),
        (Pattern::Range(low, high), Head::Integer(built)) => {
            let above_low = integer(low).is_none_or(|low| low.is_at_most(*built));
            when(above_low && integer(high).is_none_or(|high| built.is_at_most(high)))
        }
        (_, Head::Integer(built)) => when(integer(first) == Some(*built)),
        _ => Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::is_useful;
    use crate::program::{Declared, ListPattern, Pattern, Ty};

    fn list(front: usize, rest: bool, back: usize) -> Pattern {
        Pattern::List(ListPattern {
            front: vec![Pattern::Wildcard; front],
            rest: rest.then(|| Box::new(Pattern::Wildcard)),
            back: vec![Pattern::Wildcard; back],
        })
    }

    fn covers(rows: &[Pattern], ty: &Ty) -> bool {
        let types = [Declared {
            variants: vec![vec![], vec![Ty::Bool]],
        }];
        let rows: Vec<_> = rows.iter().map(|row| vec![row.clone()]).collect();
        !is_useful(
            &rows,
            &[Pattern::Wildcard],
            std::slice::from_ref(ty),
            &types,
        )
    }

    #[test]
    fn lists_are_covered_by_every_length() {
        let bits = Ty::list(Ty::Bool);
        assert!(covers(&[list(0, false, 0), list(1, true, 0)], &bits));
        assert!(covers(
            &[list(0, false, 0), list(1, false, 0), list(1, true, 1)],
            &bits
        ));
        assert!(!covers(&[list(0, false, 0), list(1, true, 1)], &bits));
        assert!(!covers(&[list(0, false, 0), list(1, false, 0)], &bits));
    }

    #[test]
    fn variants_are_covered_with_their_fields() {
        let (none, some) = ("A0".to_owned(), "B0".to_owned());
        let some = |truth| Pattern::Construct(some.clone(), vec![Pattern::Truth(truth)]);
        let none = Pattern::Construct(none, Vec::new());
        let ty = Ty::Named(0);
        assert!(!covers(&[none.clone(), some(true)], &ty));
        assert!(covers(&[none.clone(), some(true), some(false)], &ty));
        let either = Pattern::Either(vec![some(true), some(false)]);
        assert!(covers(&[none, either], &ty));
    }

    #[test]
    fn numbers_are_never_covered() {
        let digits = Pattern::Range(Box::new(Pattern::Number(0)), Box::new(Pattern::Number(255)));
        assert!(!covers(std::slice::from_ref(&digits), &Ty::Nat));
        let above = [vec![digits]];
        let is_useful = |value| is_useful(&above, &[Pattern::Number(value)], &[Ty::Nat], &[]);
        assert!(!is_useful(7));
        assert!(is_useful(256));
    }
}
