//! Finds where two values differ, from the text that `inspect` returns for
//! them.
//!
//! A type's own `inspect` may return text that doesn't look like a Faun value.
//! Such values are compared whole.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

/// A part that differs, and the path to it, such as `.users[3].age`.
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Difference<'a> {
    pub(super) path: String,
    pub(super) change: Change<'a>,
}

#[derive(Debug, PartialEq, Eq)]
pub(super) enum Change<'a> {
    Changed { left: &'a str, right: &'a str },
    OnlyLeft(&'a str),
    OnlyRight(&'a str),
}

/// Returns the differences, or `None` if either text can't be read as a value.
pub(super) fn differences<'a>(left: &'a str, right: &'a str) -> Option<Vec<Difference<'a>>> {
    let (left, right) = (Reader::read(left)?, Reader::read(right)?);
    let mut found = Vec::new();
    compare(&left, &right, "", &mut found);
    Some(found)
}

struct Value<'a> {
    text: &'a str,
    shape: Shape<'a>,
}

enum Shape<'a> {
    /// A number, a string or anything else without parts.
    Whole,
    List(Vec<Value<'a>>),
    /// A tuple, or a constructor and its fields.
    Positions(&'a str, Vec<Value<'a>>),
    Record(Vec<(&'a str, Value<'a>)>),
    /// Each key's text, and its value.
    Map(&'a str, Vec<(&'a str, Value<'a>)>),
    Set(&'a str, Vec<Value<'a>>),
}

/// If a value is nested deeper than this, the two values are compared whole.
const DEEPEST: usize = 64;

struct Reader<'a> {
    text: &'a str,
    at: usize,
}

impl<'a> Reader<'a> {
    fn read(text: &'a str) -> Option<Value<'a>> {
        let mut reader = Self { text, at: 0 };
        let value = reader.value(DEEPEST)?;
        (reader.at == text.len()).then_some(value)
    }

    fn peek(&self) -> Option<u8> {
        self.text.as_bytes().get(self.at).copied()
    }

    fn eat(&mut self, byte: u8) -> bool {
        let eaten = self.peek() == Some(byte);
        self.at += usize::from(eaten);
        eaten
    }

    fn value(&mut self, depth: usize) -> Option<Value<'a>> {
        let depth = depth.checked_sub(1)?;
        let start = self.at;
        let shape = loop {
            match self.peek() {
                Some(b'"') => self.string()?,
                Some(b'(') => {
                    let name = &self.text[start..self.at];
                    let parts = self.parts(b')', |reader| reader.value(depth))?;
                    break positions(name, parts)?;
                }
                Some(b'[') if self.at == start => {
                    break Shape::List(self.parts(b']', |reader| reader.value(depth))?);
                }
                Some(b'{') if self.at == start => {
                    break Shape::Record(self.parts(b'}', |reader| {
                        let name = reader.name()?;
                        Some((name, reader.value(depth)?))
                    })?);
                }
                Some(b'[' | b'{') => return None,
                None | Some(b',' | b')' | b']' | b'}') if self.at == start => return None,
                None | Some(b',' | b')' | b']' | b'}') => break Shape::Whole,
                Some(_) => self.at += 1,
            }
        };
        let text = &self.text[start..self.at];
        Some(Value { text, shape })
    }

    fn string(&mut self) -> Option<()> {
        self.at += 1;
        while !self.eat(b'"') {
            self.at += if self.peek()? == b'\\' { 2 } else { 1 };
        }
        Some(())
    }

    /// A field's name, and the `: ` after it.
    fn name(&mut self) -> Option<&'a str> {
        let rest = &self.text[self.at..];
        let (name, _) = rest.split_once(": ")?;
        let named = |character: char| character.is_ascii_alphanumeric() || character == '_';
        self.at += name.len() + 2;
        name.chars().all(named).then_some(name)
    }

    fn parts<T>(
        &mut self,
        close: u8,
        mut part: impl FnMut(&mut Self) -> Option<T>,
    ) -> Option<Vec<T>> {
        self.at += 1;
        let mut parts = Vec::new();
        if self.eat(close) {
            return Some(parts);
        }
        loop {
            parts.push(part(self)?);
            if self.eat(close) {
                return Some(parts);
            }
            if !(self.eat(b',') && self.eat(b' ')) {
                return None;
            }
        }
    }
}

/// The standard library shows a map or a set as the call that builds it, such
/// as `Set.of_list([1, 2])`.
fn positions<'a>(name: &'a str, mut parts: Vec<Value<'a>>) -> Option<Shape<'a>> {
    let is_map = matches!(name, "Map.of_list" | "SortedMap.of_list");
    let is_set = matches!(name, "Set.of_list" | "SortedSet.of_list");
    if !is_map && !is_set {
        return Some(Shape::Positions(name, parts));
    }
    let Shape::List(members) = parts.pop()?.shape else {
        return None;
    };
    if is_set {
        return Some(Shape::Set(name, members));
    }
    let entries = members.into_iter().map(entry).collect::<Option<_>>()?;
    Some(Shape::Map(name, entries))
}

fn entry(pair: Value<'_>) -> Option<(&str, Value<'_>)> {
    let Shape::Positions("", parts) = pair.shape else {
        return None;
    };
    let [key, value] = <[_; 2]>::try_from(parts).ok()?;
    Some((key.text, value))
}

fn compare<'a>(left: &Value<'a>, right: &Value<'a>, path: &str, found: &mut Vec<Difference<'a>>) {
    if left.text == right.text {
        return;
    }
    match (&left.shape, &right.shape) {
        (Shape::List(left), Shape::List(right)) => compare_lists(left, right, path, found),
        (Shape::Positions(name, left), Shape::Positions(other, right))
            if name == other && left.len() == right.len() =>
        {
            for (at, (left_part, right_part)) in left.iter().zip(right).enumerate() {
                let path = if left.len() == 1 {
                    path.to_owned()
                } else {
                    format!("{path}.{at}")
                };
                compare(left_part, right_part, &path, found);
            }
        }
        (Shape::Record(left), Shape::Record(right)) if is_same_record(left, right) => {
            for ((name, left), (_, right)) in left.iter().zip(right) {
                compare(left, right, &format!("{path}.{name}"), found);
            }
        }
        (Shape::Map(name, left), Shape::Map(other, right)) if name == other => {
            compare_maps(left, right, path, found);
        }
        (Shape::Set(name, left), Shape::Set(other, right)) if name == other => {
            compare_sets(left, right, path, found);
        }
        _ => found.push(Difference {
            path: path.to_owned(),
            change: Change::Changed {
                left: left.text,
                right: right.text,
            },
        }),
    }
}

fn compare_lists<'a>(
    left: &[Value<'a>],
    right: &[Value<'a>],
    path: &str,
    found: &mut Vec<Difference<'a>>,
) {
    for pair in align(left, right) {
        let (at, change) = match pair {
            Pair::Both(at, other) => {
                compare(&left[at], &right[other], &format!("{path}[{at}]"), found);
                continue;
            }
            Pair::Left(at) => (at, Change::OnlyLeft(left[at].text)),
            Pair::Right(at) => (at, Change::OnlyRight(right[at].text)),
        };
        found.push(Difference {
            path: format!("{path}[{at}]"),
            change,
        });
    }
}

fn compare_sets<'a>(
    left: &[Value<'a>],
    right: &[Value<'a>],
    path: &str,
    found: &mut Vec<Difference<'a>>,
) {
    let texts = |members: &[Value<'a>]| -> HashSet<&'a str> {
        members.iter().map(|member| member.text).collect()
    };
    let (lefts, rights) = (texts(left), texts(right));
    let only_left = (left.iter())
        .filter(|member| !rights.contains(member.text))
        .map(|member| Change::OnlyLeft(member.text));
    let only_right = (right.iter())
        .filter(|member| !lefts.contains(member.text))
        .map(|member| Change::OnlyRight(member.text));
    found.extend(only_left.chain(only_right).map(|change| Difference {
        path: path.to_owned(),
        change,
    }));
}

fn compare_maps<'a>(
    left: &[(&'a str, Value<'a>)],
    right: &[(&'a str, Value<'a>)],
    path: &str,
    found: &mut Vec<Difference<'a>>,
) {
    let mut rights: HashMap<_, _> = right.iter().map(|(key, value)| (*key, value)).collect();
    for (key, value) in left {
        let path = format!("{path}[{key}]");
        match rights.remove(key) {
            Some(other) => compare(value, other, &path, found),
            None => found.push(Difference {
                path,
                change: Change::OnlyLeft(value.text),
            }),
        }
    }
    for (key, value) in right {
        if rights.contains_key(key) {
            found.push(Difference {
                path: format!("{path}[{key}]"),
                change: Change::OnlyRight(value.text),
            });
        }
    }
}

fn is_same_record(left: &[(&str, Value<'_>)], right: &[(&str, Value<'_>)]) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|(left, right)| left.0 == right.0)
}

#[derive(Clone, Copy)]
enum Pair {
    Both(usize, usize),
    Left(usize),
    Right(usize),
}

/// The cost of an element that is on one side only.
///
/// This is less than [`CHANGED`], the cost of an element that changed
/// completely. Two one-sided elements cost more than any change, so a changed
/// element is paired with its earlier version.
const ONE_SIDED: u32 = 2;
const CHANGED: u32 = 3;

/// The largest product of two lengths for which lists are aligned, since
/// aligning takes that many steps. Longer lists are paired by position.
const ALIGNED: usize = 250_000;

/// Pairs the elements of two lists. An inserted or removed element doesn't make
/// the elements after it differ.
fn align(left: &[Value<'_>], right: &[Value<'_>]) -> Vec<Pair> {
    let is_same = |(left, right): &(&Value<'_>, &Value<'_>)| left.text == right.text;
    let start = left.iter().zip(right).take_while(is_same).count();
    let (rest, others) = (&left[start..], &right[start..]);
    let end = (rest.iter().rev().zip(others.iter().rev()))
        .take_while(is_same)
        .count();
    let (rest, others) = (&rest[..rest.len() - end], &others[..others.len() - end]);
    let pairs = if rest.len().saturating_mul(others.len()) <= ALIGNED {
        cheapest(rest, others)
    } else {
        let shared = rest.len().min(others.len());
        (0..shared)
            .map(|at| Pair::Both(at, at))
            .chain((shared..rest.len()).map(Pair::Left))
            .chain((shared..others.len()).map(Pair::Right))
            .collect()
    };
    pairs
        .into_iter()
        .map(|pair| match pair {
            Pair::Both(left, right) => Pair::Both(start + left, start + right),
            Pair::Left(at) => Pair::Left(start + at),
            Pair::Right(at) => Pair::Right(start + at),
        })
        .collect()
}

fn cheapest(left: &[Value<'_>], right: &[Value<'_>]) -> Vec<Pair> {
    let width = right.len() + 1;
    // For each pair of positions, `costs` has the lowest cost of pairing the
    // rest of both lists, and `first` has the pair that starts it.
    let mut costs = vec![0_u32; (left.len() + 1) * width];
    let mut first = vec![Pair::Both(0, 0); costs.len()];
    for at in (0..=left.len()).rev() {
        for other in (0..=right.len()).rev() {
            let place = at * width + other;
            let both = (at < left.len() && other < right.len()).then(|| {
                let cost = cost(&left[at], &right[other]);
                (costs[place + width + 1] + cost, Pair::Both(at, other))
            });
            let removed =
                (at < left.len()).then(|| (costs[place + width] + ONE_SIDED, Pair::Left(at)));
            let inserted =
                (other < right.len()).then(|| (costs[place + 1] + ONE_SIDED, Pair::Right(other)));
            let choices = [both, removed, inserted].into_iter().flatten();
            if let Some((cost, pair)) = choices.min_by_key(|(cost, _)| *cost) {
                costs[place] = cost;
                first[place] = pair;
            }
        }
    }
    let (mut at, mut other) = (0, 0);
    let mut pairs = Vec::new();
    while at < left.len() || other < right.len() {
        let pair = first[at * width + other];
        at += usize::from(!matches!(pair, Pair::Right(_)));
        other += usize::from(!matches!(pair, Pair::Left(_)));
        pairs.push(pair);
    }
    pairs
}

/// Returns the cost of pairing two elements: 0 if they are equal, 1 or 2 if
/// only some of their parts differ, and otherwise [`CHANGED`].
fn cost(left: &Value<'_>, right: &Value<'_>) -> u32 {
    if left.text == right.text {
        return 0;
    }
    let (differing, parts) = match (&left.shape, &right.shape) {
        (Shape::Positions(name, left), Shape::Positions(other, right))
            if name == other && left.len() == right.len() =>
        {
            if let ([left], [right]) = (left.as_slice(), right.as_slice()) {
                return cost(left, right);
            }
            let pairs = left.iter().zip(right);
            let differing = pairs.filter(|(left, right)| left.text != right.text);
            (differing.count(), left.len())
        }
        (Shape::Record(left), Shape::Record(right)) if is_same_record(left, right) => {
            let pairs = left.iter().zip(right);
            let differing = pairs.filter(|(left, right)| left.1.text != right.1.text);
            (differing.count(), left.len())
        }
        _ => return CHANGED,
    };
    if differing * 3 <= parts {
        1
    } else if differing * 3 <= parts * 2 {
        2
    } else {
        CHANGED
    }
}

#[cfg(test)]
mod tests {
    use super::{Change, differences};

    /// Each difference as `path left > right`, with `-` where a side has none.
    fn found(left: &str, right: &str) -> Vec<String> {
        differences(left, right)
            .expect("both are values")
            .into_iter()
            .map(|difference| {
                let (left, right) = match difference.change {
                    Change::Changed { left, right } => (left, right),
                    Change::OnlyLeft(left) => (left, "-"),
                    Change::OnlyRight(right) => ("-", right),
                };
                format!("{} {left} > {right}", difference.path)
            })
            .collect()
    }

    #[test]
    fn names_the_path_to_a_part() {
        assert_eq!(
            found(
                "{age: 3, users: [Ok({id: 1, at: (1, True)}), Error(\"a, (\\\"b\")]}",
                "{age: 4, users: [Ok({id: 1, at: (1, False)}), Error(\"c\")]}",
            ),
            [
                ".age 3 > 4",
                ".users[0].at.1 True > False",
                ".users[1] \"a, (\\\"b\" > \"c\"",
            ]
        );
        assert_eq!(
            found("Pair(1, 2)", "Circle(1)"),
            [" Pair(1, 2) > Circle(1)"]
        );
    }

    #[test]
    fn aligns_a_list_past_what_one_side_lacks() {
        assert_eq!(
            found("[1, 2, 3, 4]", "[2, 3, 4, 5]"),
            ["[0] 1 > -", "[3] - > 5"]
        );
        assert_eq!(found("[1, 2, 3]", "[1, 7, 3]"), ["[1] 2 > 7"]);
        // The second element changed and the first was removed.
        assert_eq!(
            found(
                "[{a: 1, b: 1}, {a: 2, b: 2}, {a: 3, b: 3}]",
                "[{a: 2, b: 9}, {a: 3, b: 3}]",
            ),
            ["[0] {a: 1, b: 1} > -", "[1].b 2 > 9"]
        );
    }

    #[test]
    fn matches_maps_by_key_and_sets_by_member() {
        assert_eq!(
            found(
                "Map.of_list([(\"a\", 1), (\"b\", 2), (\"c\", 3)])",
                "Map.of_list([(\"c\", 3), (\"b\", 5), (\"d\", 4)])",
            ),
            ["[\"a\"] 1 > -", "[\"b\"] 2 > 5", "[\"d\"] - > 4"]
        );
        assert_eq!(
            found("Set.of_list([1, 2, 3])", "Set.of_list([3, 4, 1])"),
            [" 2 > -", " - > 4"]
        );
    }

    #[test]
    fn declines_what_is_not_a_value() {
        assert_eq!(differences("[1, 2", "[1, 2]"), None);
        assert_eq!(differences("[1]", "a, b"), None);
        assert_eq!(differences("rows[1]", "rows[2]"), None);
        assert_eq!(differences("\"a", "\"b\""), None);
        let nested = format!("{}{}", "[".repeat(5_000), "]".repeat(5_000));
        assert_eq!(differences(&nested, "[]"), None);
    }

    #[test]
    fn pairs_long_lists_by_position() {
        let list = |first: usize| {
            let numbers: Vec<_> = (first..first + 600).map(|n| n.to_string()).collect();
            format!("[{}]", numbers.join(", "))
        };
        assert_eq!(found(&list(0), &list(1)).len(), 600);
    }
}
