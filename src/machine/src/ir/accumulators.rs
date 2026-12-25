//! The lists that loops build by adding to their ends.
//!
//! Such a list is copied only as it outgrows its buffer, so each piece can
//! be added to it alone. Another list may be copied for every piece added.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::definitions::Definitions;
use super::{Class, Exit, Op, Program, RegionId, ValueId};

/// The buffer of each list that a round of a loop adds to and hands to the
/// next in the same place.
pub(super) fn accumulators(source: &Program) -> HashSet<ValueId> {
    let mut params = HashMap::default();
    for op in &source.ops {
        if let Op::Loop { initial, body } = *op {
            let values = source.values(source.region(body).params);
            for (at, (&param, &initial)) in values.iter().zip(source.values(initial)).enumerate() {
                if matches!(source.class(param), Class::Buffer(_)) {
                    params.insert(param, Carried { initial, body, at });
                }
            }
        }
    }
    if params.is_empty() {
        return HashSet::default();
    }
    let reader = Reader {
        source,
        definitions: &source.definitions(),
        params: &params,
    };
    params
        .iter()
        .filter(|&(&param, carried)| reader.is_added_to(param, carried))
        .map(|(&param, _)| param)
        .collect()
}

/// A list a loop carries, `at` its place among what the loop carries.
struct Carried {
    initial: ValueId,
    body: RegionId,
    at: usize,
}

/// A list that another is, or is with something after it.
struct Origin {
    list: ValueId,
    is_added_to: bool,
}

struct Reader<'a> {
    source: &'a Program,
    definitions: &'a Definitions<'a>,
    params: &'a HashMap<ValueId, Carried>,
}

impl Reader<'_> {
    /// Whether a round can hand on `list` with something after it.
    fn is_added_to(&self, list: ValueId, carried: &Carried) -> bool {
        let mut seen = HashSet::default();
        let mut left: Vec<_> = self
            .handed_on(carried)
            .map(|value| (value, false))
            .collect();
        while let Some((value, is_longer)) = left.pop() {
            if value == list {
                if is_longer {
                    return true;
                }
                continue;
            }
            if !seen.insert((value, is_longer)) {
                continue;
            }
            left.extend(self.read_from(value).into_iter().map(|from| {
                let is_longer = is_longer || from.is_added_to;
                (from.list, is_longer)
            }));
        }
        false
    }

    /// The lists `value` can be, or can be with something after.
    fn read_from(&self, value: ValueId) -> Vec<Origin> {
        let same = |list| Origin {
            list,
            is_added_to: false,
        };
        if let Some(inner) = self.params.get(&value) {
            let handed_on = self.handed_on(inner);
            return handed_on.chain([inner.initial]).map(same).collect();
        }
        match self.definitions.result(value) {
            Some((Op::BufferExtend { operands, .. } | Op::BufferAppend { operands, .. }, 0)) => {
                vec![Origin {
                    list: self.source.values(operands)[0],
                    is_added_to: true,
                }]
            }
            Some((
                Op::If {
                    then_region,
                    else_region,
                    ..
                },
                at,
            )) => [then_region, else_region]
                .into_iter()
                .filter_map(|arm| Some(same(*self.source.yielded(arm)?.get(at)?)))
                .collect(),
            Some((Op::Loop { body, .. }, at)) => {
                let ends = self.source.exits(body, Exit::Break);
                ends.iter().map(|end| same(end[at])).collect()
            }
            _ => Vec::new(),
        }
    }

    fn handed_on(&self, carried: &Carried) -> impl Iterator<Item = ValueId> + use<> {
        let ends = self.source.exits(carried.body, Exit::Continue);
        let at = carried.at;
        ends.into_iter().map(move |values| values[at])
    }
}
