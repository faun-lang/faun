//! Compares the search with trying values one by one.

use std::path::PathBuf;

use num_bigint::BigInt;

use super::head::{Head, HeadRow, Outcome};
use super::numbers::Numbers;
use super::pattern::Pattern;
use super::search::{covers, uncovered, unreachable};
use super::types::Types;
use crate::analysis::check_program;
use crate::check::{Ty, View};
use crate::library;
use crate::{ResolvedProgram, Symbol, modules, resolve, standard_path, test_host};

/// Lists longer than any two patterns here can tell apart.
const LONGEST: usize = 5;

/// Strings that a pattern here can name, and one that none does.
const TEXTS: [&str; 3] = ["a", "b", "c"];

/// Numbers past any that a pattern here names.
const LARGEST: i32 = 7;

#[derive(Clone, Debug, PartialEq, Eq)]
enum Value {
    Bool(bool),
    Number(i32),
    List(Vec<Self>),
    /// A tuple, or a record's fields in the order of its type.
    Tuple(Vec<Self>),
    Tag(Symbol, Vec<Self>),
    Text(&'static str),
}

struct Model<'a> {
    types: &'a Types<'a>,
}

impl Model<'_> {
    fn bool(&self) -> Ty {
        Ty::named(self.types.prelude.bool_, Vec::new())
    }

    fn nat(&self) -> Ty {
        Ty::named(self.types.prelude.nat, Vec::new())
    }

    fn int(&self) -> Ty {
        Ty::named(self.types.prelude.int, Vec::new())
    }

    fn str(&self) -> Ty {
        Ty::named(self.types.prelude.str_, Vec::new())
    }

    fn list(&self, element: Ty) -> Ty {
        Ty::named(self.types.prelude.list, vec![element])
    }

    /// The numbers and lists small enough to try, and every other value.
    fn values(&self, ty: Ty) -> Vec<Value> {
        if ty == self.bool() {
            return vec![Value::Bool(false), Value::Bool(true)];
        }
        if ty == self.nat() {
            return (0..=LARGEST).map(Value::Number).collect();
        }
        if ty == self.int() {
            return (-LARGEST..=LARGEST).map(Value::Number).collect();
        }
        if ty == self.str() {
            return TEXTS.map(Value::Text).to_vec();
        }
        if let View::Variants(tags, None) = ty.view() {
            let values = |(name, fields): &(Symbol, Box<[Ty]>)| {
                let fields = self.rows(fields).into_iter();
                fields
                    .map(|fields| Value::Tag(*name, fields))
                    .collect::<Vec<_>>()
            };
            return tags.iter().flat_map(values).collect();
        }
        let parts = ty.parts();
        if matches!(ty.view(), View::Tuple(_) | View::Record(..)) {
            return self.rows(&parts).into_iter().map(Value::Tuple).collect();
        }
        assert_eq!(ty, self.list(parts[0]));
        (0..=LONGEST)
            .flat_map(|length| self.rows(&vec![parts[0]; length]))
            .map(Value::List)
            .collect()
    }

    fn rows(&self, columns: &[Ty]) -> Vec<Vec<Value>> {
        columns.iter().fold(vec![Vec::new()], |rows, column| {
            let values = self.values(*column);
            let longer = |row: &Vec<Value>| {
                let row = row.clone();
                let values = values.clone().into_iter();
                values.map(move |value| [row.clone(), vec![value]].concat())
            };
            rows.iter().flat_map(longer).collect()
        })
    }

    fn matches(&self, pattern: &Pattern, value: &Value) -> bool {
        match (pattern, value) {
            (Pattern::Wild, _) => true,
            (Pattern::Variant(name, _), Value::Bool(value)) => {
                *name == self.constructor(if *value { "True" } else { "False" })
            }
            (Pattern::Variant(name, fields), Value::Number(number)) => {
                let field = match self.types.symbols.spelling(*name) {
                    "Zero" => return *number == 0,
                    "Succ" | "Pos" if *number < 0 => return false,
                    "Succ" => number - 1,
                    "Pos" => *number,
                    _ => -number - 1,
                };
                field >= 0 && self.matches(&fields[0], &Value::Number(field))
            }
            (Pattern::Numbers(Numbers { first, last }), Value::Number(number)) => {
                let number = BigInt::from(*number);
                first.as_ref().is_none_or(|first| *first <= number)
                    && last.as_ref().is_none_or(|last| number <= *last)
            }
            (Pattern::Text(text), Value::Text(value)) => text == value.as_bytes(),
            (Pattern::Variant(name, fields), Value::Tag(tag, values)) => {
                name == tag && self.all_match(fields, values)
            }
            (Pattern::Record(fields), Value::Tuple(values)) => {
                let mut fields = fields.iter();
                fields.all(|(name, field)| self.matches(field, &values[self.field(*name)]))
            }
            (Pattern::Tuple(patterns), Value::Tuple(values)) => self.all_match(patterns, values),
            (Pattern::List(patterns), Value::List(values)) => {
                patterns.len() == values.len() && self.all_match(patterns, values)
            }
            (Pattern::Open(first, last), Value::List(values)) => {
                values.len() >= first.len() + last.len()
                    && self.all_match(first, values)
                    && self.all_match(last, &values[values.len() - last.len()..])
            }
            _ => panic!("{pattern:?} is not of the type of {value:?}"),
        }
    }

    fn all_match(&self, patterns: &[Pattern], values: &[Value]) -> bool {
        let mut pairs = patterns.iter().zip(values);
        pairs.all(|(pattern, value)| self.matches(pattern, value))
    }

    /// Names for tags and fields. Any symbols will do.
    const fn labels(&self) -> [Symbol; 3] {
        let prelude = self.types.prelude;
        [prelude.bool_, prelude.nat, prelude.int]
    }

    fn field(&self, name: Symbol) -> usize {
        let mut labels = self.labels().into_iter();
        labels.position(|label| label == name).unwrap()
    }

    fn constructor(&self, spelling: &str) -> Symbol {
        let owner = match spelling {
            "True" | "False" => self.types.prelude.bool_,
            "Zero" | "Succ" => self.types.prelude.nat,
            _ => self.types.prelude.int,
        };
        let mut names = self.types.data[&owner]
            .representation
            .sum()
            .iter()
            .map(|it| it.name);
        let found = names.find(|name| self.types.symbols.spelling(*name) == spelling);
        found.expect("the standard library declares it")
    }
}

/// Draws numbers in a fixed order, so that a failure repeats.
struct Random(u32);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 = self.0.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        usize::try_from(self.0 >> 16).unwrap() % limit
    }

    fn number(&mut self, first: i32, last: i32) -> i32 {
        let count = usize::try_from(last - first + 1).unwrap();
        first + i32::try_from(self.below(count)).unwrap()
    }

    fn head(&mut self, columns: &[Ty], model: &Model<'_>) -> Head {
        let count = 1 + self.below(5) / 4;
        let is_guarded = self.below(6) == 0;
        let rows = (0..count).map(|_| {
            let is_range = self.below(5) == 0;
            HeadRow {
                patterns: self.patterns(columns, is_range, model),
                outcome: if is_guarded {
                    Outcome::MayContinue
                } else if is_range {
                    Outcome::Stops
                } else {
                    Outcome::Covers
                },
            }
        });
        Head {
            rows: rows.collect(),
        }
    }

    fn patterns(&mut self, types: &[Ty], ranges: bool, model: &Model<'_>) -> Vec<Pattern> {
        let types = types.iter();
        types.map(|ty| self.pattern(*ty, ranges, model)).collect()
    }

    fn pattern(&mut self, ty: Ty, ranges: bool, model: &Model<'_>) -> Pattern {
        let is_empty = matches!(ty.view(), View::Variants([], None));
        if self.below(3) == 0 || is_empty {
            return Pattern::Wild;
        }
        if ty == model.bool() {
            let name = model.constructor(["True", "False"][self.below(2)]);
            return Pattern::Variant(name, Vec::new());
        }
        if ty == model.nat() || ty == model.int() {
            return self.number_pattern(ty, ranges, model);
        }
        if ty == model.str() {
            return Pattern::Text(TEXTS[self.below(2)].into());
        }
        if let View::Variants(tags, _) = ty.view() {
            let (name, fields) = &tags[self.below(tags.len())];
            return Pattern::Variant(*name, self.patterns(fields, ranges, model));
        }
        let parts = ty.parts();
        match ty.view() {
            View::Tuple(_) => return Pattern::tuple(self.patterns(&parts, ranges, model)),
            View::Record(fields, _) => {
                let names = fields.iter().map(|(name, _)| *name);
                let fields = names.zip(self.patterns(&parts, ranges, model));
                return Pattern::record(fields.rev().collect());
            }
            _ => {}
        }
        let mut elements = |limit| {
            let count = self.below(limit);
            self.patterns(&vec![parts[0]; count], ranges, model)
        };
        let (first, last) = (elements(3), elements(2));
        if last.is_empty() && self.below(2) == 0 {
            return Pattern::List(first);
        }
        Pattern::Open(first, last)
    }

    fn number_pattern(&mut self, ty: Ty, ranges: bool, model: &Model<'_>) -> Pattern {
        let nat = model.nat();
        let variant = |name, fields| Pattern::Variant(model.constructor(name), fields);
        let lowest = if ty == nat { 0 } else { -3 };
        let first = self.number(lowest, 3);
        let last = if ranges { self.number(first, 4) } else { first };
        match (self.below(5), ty == nat) {
            (0, true) => variant("Zero", Vec::new()),
            (1, true) => variant("Succ", vec![self.pattern(nat, ranges, model)]),
            (0, false) => variant("Pos", vec![self.pattern(nat, ranges, model)]),
            (1, false) => variant("NegSucc", vec![self.pattern(nat, ranges, model)]),
            (2, _) if ranges => Pattern::Numbers(Numbers {
                first: Some(first.into()),
                last: None,
            }),
            _ => Pattern::Numbers(Numbers {
                first: Some(first.into()),
                last: Some(last.into()),
            }),
        }
    }
}

/// What trying every value finds.
struct Tried {
    uncovered: Vec<Vec<Value>>,
    runs: Vec<bool>,
}

fn try_all(heads: &[Head], values: &[Vec<Value>], model: &Model<'_>) -> Tried {
    let mut tried = Tried {
        uncovered: Vec::new(),
        runs: vec![false; heads.len()],
    };
    for value in values {
        let mut is_covered = false;
        let mut is_settled = false;
        for (head, runs) in heads.iter().zip(&mut tried.runs) {
            let rows = head.rows.iter();
            for row in rows.filter(|row| model.all_match(&row.patterns, value)) {
                *runs |= !is_settled;
                is_covered |= row.outcome == Outcome::Covers;
                is_settled |= row.outcome != Outcome::MayContinue;
            }
        }
        if !is_covered {
            tried.uncovered.push(value.clone());
        }
    }
    tried
}

fn has_open_range(head: &Head) -> bool {
    fn is_open(pattern: &Pattern) -> bool {
        match pattern {
            Pattern::Numbers(numbers) => numbers.last.is_none(),
            Pattern::Wild | Pattern::Text(_) => false,
            Pattern::Variant(_, parts) | Pattern::Tuple(parts) | Pattern::List(parts) => {
                parts.iter().any(is_open)
            }
            Pattern::Record(fields) => fields.iter().any(|(_, field)| is_open(field)),
            Pattern::Open(first, last) => first.iter().chain(last).any(is_open),
        }
    }
    head.rows.iter().any(|row| row.patterns.iter().any(is_open))
}

fn has_empty_part(ty: Ty) -> bool {
    ty == Ty::variants(Vec::new(), None) || ty.parts().into_iter().any(has_empty_part)
}

/// Compares what the search finds with what trying `all` the values does.
#[track_caller]
fn compare(heads: &[Head], columns: &[Ty], all: &[Vec<Value>], model: &Model<'_>) -> Tried {
    // The search accepts two kinds of clause that never run: one for a tag whose
    // field has no values, and one below a range without an end.
    let is_exact =
        !columns.iter().any(|ty| has_empty_part(*ty)) && !heads.iter().any(has_open_range);
    let tried = try_all(heads, all, model);
    let shows = |case: &Vec<Pattern>, value: &Vec<Value>| model.all_match(case, value);
    let (cases, is_all) = uncovered(heads, columns, model.types)
        .map_or((Vec::new(), true), |found| (found.cases, found.is_all));
    for value in tried.uncovered.iter().filter(|_| is_all) {
        let is_shown = cases.iter().any(|case| shows(case, value));
        assert!(is_shown, "{heads:#?} leaves {value:?}, unlike {cases:#?}");
    }
    for case in &cases {
        let is_missing = tried.uncovered.iter().any(|value| shows(case, value));
        assert!(is_missing, "{heads:#?} covers {case:?}");
    }
    for (at, runs) in tried.runs.iter().enumerate() {
        let is_dead = unreachable(heads, columns, model.types).contains(&at);
        assert!(!(is_dead && *runs), "{at} runs in {heads:#?}");
        assert!(is_dead || *runs || !is_exact, "{at} is dead in {heads:#?}");
    }
    if let [earlier, later, ..] = heads
        && is_exact
    {
        let pair = [earlier.clone(), later.clone()];
        let is_covered = !try_all(&pair, all, model).runs[1];
        let found = covers(earlier, later, columns, model.types);
        assert_eq!(found, is_covered, "{pair:#?}");
    }
    tried
}

/// Runs `test` with the types of the standard library.
fn with_library(test: impl FnOnce(&Model<'_>)) {
    let entry = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/programs/lowering.fn");
    let loaded = modules::load_program(&entry, standard_path(), &test_host()).unwrap();
    let ResolvedProgram {
        program,
        context: mut cx,
    } = resolve(loaded).unwrap();
    let library::Types { environment, typed } =
        check_program(program, &mut cx, library::Types::default()).unwrap();
    let types = Types::new(&typed.data, &environment, &cx);
    test(&Model { types: &types });
}

fn columns_to_try(model: &Model<'_>) -> Vec<Vec<Ty>> {
    let [bool, nat, int] = [model.bool(), model.nat(), model.int()];
    let [first, second, third] = model.labels();
    let never = Ty::variants(Vec::new(), None);
    let record = |last| Ty::record(vec![(first, bool), (second, nat), (third, last)], None);
    let tags = |last| {
        let tags = vec![
            (first, vec![]),
            (second, vec![bool, nat]),
            (third, vec![last]),
        ];
        Ty::variants(tags, None)
    };
    vec![
        vec![bool, bool, bool],
        vec![nat],
        vec![int],
        vec![nat, bool],
        vec![Ty::tuple(vec![bool, int]), bool],
        vec![model.list(bool)],
        vec![model.list(bool), bool],
        vec![model.str(), bool],
        vec![record(bool)],
        vec![tags(int), bool],
        vec![tags(never), bool],
        vec![tags(record(never)), nat],
    ]
}

#[test]
fn finds_what_trying_every_value_does() {
    with_library(|model| {
        let mut random = Random(1);
        let (mut complete, mut dead) = (0, 0);
        for columns in columns_to_try(model) {
            let all = model.rows(&columns);
            for _ in 0..400 {
                let count = 1 + random.below(6);
                let heads: Vec<_> = (0..count).map(|_| random.head(&columns, model)).collect();
                let tried = compare(&heads, &columns, &all, model);
                complete += usize::from(tried.uncovered.is_empty());
                dead += usize::from(tried.runs.contains(&false));
            }
        }
        assert!(complete > 200, "only {complete} were complete");
        assert!(dead > 100, "only {dead} had a head that cannot run");
    });
}

/// A head with one row of `Bool` patterns, given as `T`, `F` or `_`.
fn flags(written: &str, outcome: Outcome, model: &Model<'_>) -> Head {
    let pattern = |flag| match flag {
        'T' => Pattern::Variant(model.constructor("True"), Vec::new()),
        'F' => Pattern::Variant(model.constructor("False"), Vec::new()),
        _ => Pattern::Wild,
    };
    Head {
        rows: vec![HeadRow {
            patterns: written.chars().map(pattern).collect(),
            outcome,
        }],
    }
}

#[test]
fn finds_the_gap_and_the_dead_clause_of_the_example() {
    with_library(|model| {
        let columns = [model.bool(); 2];
        let heads = ["T_", "_F", "TF"].map(|head| flags(head, Outcome::Covers, model));
        let found = uncovered(&heads, &columns, model.types).unwrap();
        let [expected] = &flags("FT", Outcome::Covers, model).rows[..] else {
            unreachable!("flags make one row");
        };
        assert_eq!(found.cases, std::slice::from_ref(&expected.patterns));
        assert!(found.is_all);
        assert_eq!(unreachable(&heads, &columns, model.types), [2]);
    });
}

/// `count` rows of `count * width` columns, with `flags` on the diagonal.
fn diagonal(count: usize, flags: &str) -> Vec<String> {
    let blank = |rows: usize| "_".repeat(rows * flags.len());
    (0..count)
        .map(|row| format!("{}{flags}{}", blank(row), blank(count - row - 1)))
        .collect()
}

/// Each of these doubles its work with every row unless the search stops early.
#[test]
fn stops_when_it_can_tell_nothing_new() {
    with_library(|model| {
        let columns = [model.bool(); 60];
        let pairs = diagonal(30, "TT");
        let pairs = pairs.iter().map(|row| flags(row, Outcome::Covers, model));
        let found = uncovered(&pairs.collect::<Vec<_>>(), &columns, model.types).unwrap();
        assert!(!found.is_all, "2^30 cases are missing");

        let guards = diagonal(60, "T");
        let guards = guards
            .iter()
            .map(|row| flags(row, Outcome::MayContinue, model));
        let guards: Vec<_> = guards.collect();
        assert!(uncovered(&guards, &columns, model.types).unwrap().is_all);
        assert_eq!(unreachable(&guards, &columns, model.types), []);

        // `{f0: 0, *}`, `{f1: 0, *}` and so on, with the last one repeated.
        let columns = [model.nat(); 60];
        let zero = |at: usize| {
            let mut patterns = vec![Pattern::Wild; 60];
            patterns[at] = Pattern::Numbers(Numbers::only(BigInt::ZERO));
            Head {
                rows: vec![HeadRow {
                    patterns,
                    outcome: Outcome::Covers,
                }],
            }
        };
        let zeros: Vec<_> = (0..60).chain([59]).map(zero).collect();
        assert_eq!(unreachable(&zeros, &columns, model.types), [60]);
    });
}

fn list(elements: &str, model: &Model<'_>) -> Pattern {
    let [row] = flags(elements, Outcome::Covers, model)
        .rows
        .try_into()
        .unwrap();
    Pattern::List(row.patterns)
}

/// The list pattern `[first, *_, last]`.
fn open(first: &str, last: &str, model: &Model<'_>) -> Pattern {
    let [Pattern::List(first), Pattern::List(last)] = [first, last].map(|ends| list(ends, model))
    else {
        unreachable!("these are lists")
    };
    Pattern::Open(first, last)
}

/// The lists of `Bool` that none of the patterns matches.
fn missing_lists<const N: usize>(patterns: [Pattern; N], model: &Model<'_>) -> Vec<Pattern> {
    let rows = patterns.map(|pattern| HeadRow {
        patterns: vec![pattern],
        outcome: Outcome::Covers,
    });
    let head = Head { rows: rows.into() };
    let columns = [model.list(model.bool())];
    uncovered(&[head], &columns, model.types)
        .unwrap()
        .cases
        .concat()
}

#[test]
fn joins_the_lengths_that_miss_the_same() {
    with_library(|model| {
        assert_eq!(
            missing_lists([list("", model), list("T", model)], model),
            [list("F", model), open("__", "", model)],
            "`[False]` is not like the longer lists"
        );
        let matched = [list("", model), open("T", "", model), list("F_", model)];
        assert_eq!(
            missing_lists(matched, model),
            [list("F", model), open("F__", "", model)],
            "the lists of two between them are matched"
        );
        assert_eq!(
            missing_lists([list("", model), open("T", "T", model)], model),
            [
                list("_", model),
                open("F_", "", model),
                open("T", "F", model)
            ],
            "the lists that begin with `False` are one case"
        );
    });
}

/// Only the standard library matches the constructor of `U8`.
#[test]
fn relates_no_numeral_to_the_constructor_of_a_word() {
    with_library(|model| {
        let prelude = model.types.prelude;
        let five = Pattern::Numbers(Numbers::only(BigInt::from(5)));
        let every = Pattern::Variant(prelude.u8_constructor, vec![Pattern::Wild]);
        let heads = [five, every].map(|pattern| Head {
            rows: vec![HeadRow {
                patterns: vec![pattern],
                outcome: Outcome::Covers,
            }],
        });
        let columns = [Ty::named(prelude.u8_, Vec::new())];
        assert_eq!(unreachable(&heads, &columns, model.types), []);
    });
}
