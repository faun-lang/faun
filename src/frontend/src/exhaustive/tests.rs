use super::{Coverage, ENUMERATED, Pattern, t};
use crate::Symbol;
use crate::check::Ty;
use rustc_hash::FxHashMap as HashMap;

/// Lists longer than any two patterns here can tell apart.
const LONGEST: usize = 7;

struct Bools {
    yes: Symbol,
    no: Symbol,
}

impl Bools {
    fn elements(&self, count: usize, random: &mut impl FnMut(usize) -> usize) -> Vec<t::Pattern> {
        (0..count)
            .map(|_| match random(3) {
                0 => t::Pattern::Wild,
                1 => t::Pattern::Constructor(self.yes, Vec::new()),
                _ => t::Pattern::Constructor(self.no, Vec::new()),
            })
            .collect()
    }

    /// `[]`, `[a, b]`, `[a, *]`, `[*, a]` or `[a, *, b]`.
    fn list(&self, random: &mut impl FnMut(usize) -> usize) -> t::Pattern {
        let first = random(4);
        let first = self.elements(first, random);
        if random(3) == 0 {
            return t::Pattern::List(first, None);
        }
        let last = random(3);
        let last = self.elements(last, random);
        let rest = Box::new(t::Pattern::Wild);
        let rest = Box::new(t::Pattern::Ending(rest, last));
        t::Pattern::List(first, Some(rest))
    }

    fn matches(&self, pattern: &Pattern, list: &[bool]) -> bool {
        let all = |patterns: &[Pattern], list: &[bool]| {
            patterns
                .iter()
                .zip(list)
                .all(|(pattern, &value)| match pattern {
                    Pattern::Wild => true,
                    Pattern::Constructor(name, _) => {
                        *name == if value { self.yes } else { self.no }
                    }
                    _ => panic!("an element is a `Bool`"),
                })
        };
        match pattern {
            Pattern::Wild => true,
            Pattern::List(elements) => elements.len() == list.len() && all(elements, list),
            Pattern::Open(start, end) => {
                let long_enough = list.len() >= start.len() + end.len();
                long_enough && all(start, list) && all(end, &list[list.len() - end.len()..])
            }
            _ => panic!("a pattern here is a list"),
        }
    }
}

/// Compares coverage with trying every list.
#[test]
fn covers_the_lists_that_match() {
    let entry =
        std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/programs/lowering.fn");
    let checked = crate::checked_for_test(&entry);
    let prelude = &checked.cx.prelude;
    let visible = HashMap::default();
    let coverage = Coverage::new(&checked.program, &visible, &checked.cx);
    let bools = Bools {
        yes: prelude.bool_true,
        no: prelude.bool_false,
    };
    let columns = [Some(Ty::named(
        prelude.list,
        vec![Ty::named(prelude.bool_, Vec::new())],
    ))];
    let lists: Vec<Vec<bool>> = (0..=LONGEST)
        .flat_map(|length| {
            (0..1usize << length)
                .map(move |bits| (0..length).map(|at| bits >> at & 1 == 1).collect())
        })
        .collect();
    let mut state = 1u32;
    let mut random = |below: usize| {
        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        usize::try_from(state >> 16).unwrap() % below
    };
    let mut covered = 0;
    for _ in 0..4000 {
        let count = 1 + random(7);
        let rows: Vec<Vec<Pattern>> = (0..count)
            .map(|_| vec![coverage.pattern(&bools.list(&mut random))])
            .collect();
        let is_matched = |rows: &[Vec<Pattern>], list: &[bool]| {
            rows.iter().any(|row| bools.matches(&row[0], list))
        };
        let missing = coverage.missing(&rows, &columns, ENUMERATED);
        covered += usize::from(missing.is_empty());
        for list in &lists {
            assert_ne!(
                is_matched(&rows, list),
                is_matched(&missing, list),
                "{rows:?} leaves {missing:?}, but {list:?} disagrees"
            );
        }
        let (last, earlier) = rows.split_last().unwrap();
        assert_eq!(
            coverage.is_useful(earlier, last, &columns),
            lists
                .iter()
                .any(|list| bools.matches(&last[0], list) && !is_matched(earlier, list)),
            "{last:?} after {earlier:?}"
        );
    }
    assert!(covered > 100, "only {covered} matches were complete");
}
