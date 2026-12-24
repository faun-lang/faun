//! Where the lists that a function changes were begun.

use std::collections::BTreeSet;

use barb::places::{PlaceId, Places};
use rustc_hash::FxHashMap as HashMap;

use crate::ir::{Class, Exit, Op, Program, RegionId, ValueId};

/// Where a function made the list that a value is, by itself or by calling
/// something. The empty list is begun by what first adds to it.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Begun {
    /// None of these where it is empty.
    at: BTreeSet<Option<PlaceId>>,
    /// Whether it may be a list the function was given instead.
    is_given: bool,
}

/// Each list of one function's body.
#[derive(Debug, Default)]
pub(super) struct Lists {
    values: HashMap<ValueId, Begun>,
}

impl Lists {
    /// Where all of `lists`, which something at `at` takes, were begun.
    /// Nowhere if one may have been given to the function.
    pub(super) fn begun(
        &self,
        lists: &[ValueId],
        at: Option<PlaceId>,
    ) -> BTreeSet<Option<PlaceId>> {
        let mut all = BTreeSet::new();
        for list in lists {
            match self.values.get(list) {
                Some(begun) if begun.is_given => return BTreeSet::new(),
                Some(begun) if begun.at.is_empty() => all.extend([at]),
                Some(begun) => all.extend(&begun.at),
                None => return BTreeSet::new(),
            }
        }
        all
    }

    pub(super) fn of(program: &Program, body: RegionId) -> Self {
        let mut walk = Walk {
            program,
            lists: Self::default(),
            carried: HashMap::default(),
        };
        for &param in program.values(program.region(body).params) {
            walk.lists.values.entry(param).or_default().is_given = true;
        }
        walk.region(body, Around::default());
        walk.settle();
        walk.lists
    }
}

/// What the exits of a region give values to.
#[derive(Clone, Copy, Default)]
struct Around<'a> {
    yields: &'a [ValueId],
    breaks: &'a [ValueId],
    continues: &'a [ValueId],
}

struct Walk<'a> {
    program: &'a Program,
    lists: Lists,
    /// The values that each value becomes.
    carried: HashMap<ValueId, Vec<ValueId>>,
}

impl<'a> Walk<'a> {
    fn region(&mut self, region: RegionId, around: Around<'a>) {
        let program = self.program;
        for (op, results) in program.walk(region) {
            self.operation(*op, results, around);
        }
        let Some(terminator) = program.region(region).terminator else {
            return;
        };
        let into = match terminator.exit {
            Exit::Yield => around.yields,
            Exit::Break => around.breaks,
            Exit::Continue => around.continues,
            Exit::Return | Exit::TailCall(_) => return,
        };
        self.carry(program.values(terminator.values), into);
    }

    fn operation(&mut self, op: Op, results: &'a [ValueId], around: Around<'a>) {
        let program = self.program;
        let at = program.written_at(op, results);
        match op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                let inside = Around {
                    yields: results,
                    ..around
                };
                self.region(then_region, inside);
                self.region(else_region, inside);
            }
            Op::Loop { initial, body } => {
                let params = program.values(program.region(body).params);
                let at = giver(program.places(), at);
                self.enter(program.values(initial), params, at);
                self.region(
                    body,
                    Around {
                        yields: &[],
                        breaks: results,
                        continues: params,
                    },
                );
            }
            _ => match changed(program, op) {
                Some(list) => self.enter(&[list], &results[..1], at),
                None => self.make(op, results, at),
            },
        }
    }

    /// Carry each of `from` into its place in `into`, by what is at `at`.
    fn enter(&mut self, from: &[ValueId], into: &[ValueId], at: Option<PlaceId>) {
        for (value, &into) in from.iter().zip(into) {
            if self.is_empty_list(*value) {
                self.lists.values.entry(into).or_default().at.insert(at);
            }
        }
        self.carry(from, into);
    }

    fn carry(&mut self, from: &[ValueId], into: &[ValueId]) {
        for (&value, &into) in from.iter().zip(into) {
            if matches!(self.program.class(value), Class::Buffer(_)) {
                self.carried.entry(value).or_default().push(into);
            }
        }
    }

    fn is_empty_list(&self, value: ValueId) -> bool {
        let known = self.lists.values.get(&value);
        known.is_some_and(|begun| begun.at.is_empty() && !begun.is_given)
    }

    fn make(&mut self, op: Op, results: &[ValueId], at: Option<PlaceId>) {
        let begun = match op {
            Op::BufferEmpty { .. } => Begun::default(),
            Op::Known(id) if self.program.known(id).count == 0 => Begun::default(),
            Op::BufferConcat { .. }
            | Op::BufferRepeat { .. }
            | Op::BufferRoom { .. }
            | Op::Known(_)
            | Op::Call { .. } => Begun {
                at: BTreeSet::from([at]),
                is_given: false,
            },
            // Read from another list, or from a cell.
            _ => Begun {
                is_given: true,
                ..Begun::default()
            },
        };
        for &result in results {
            if matches!(self.program.class(result), Class::Buffer(_)) {
                self.lists.values.insert(result, begun.clone());
            }
        }
    }

    /// Follow every list to all it becomes.
    fn settle(&mut self) {
        let mut pending: Vec<_> = self.lists.values.keys().copied().collect();
        while let Some(value) = pending.pop() {
            let begun = self.lists.values[&value].clone();
            for into in self.carried.get(&value).into_iter().flatten() {
                let known = self.lists.values.entry(*into).or_default();
                let before = (known.at.len(), known.is_given);
                known.at.extend(&begun.at);
                known.is_given |= begun.is_given;
                if before != (known.at.len(), known.is_given) {
                    pending.push(*into);
                }
            }
        }
    }
}

/// Where what enters the loop at `at` is from. The loop of a definition is
/// placed in it with no text, and what enters is from where it is called.
pub(super) fn giver(places: &Places, at: Option<PlaceId>) -> Option<PlaceId> {
    let loop_ = places.outward(at?)[0];
    if loop_.frame.text.is_some() {
        at
    } else {
        loop_.within.or(at)
    }
}

/// The list that `op` returns with a change, in its own buffer or in a copy.
pub(super) fn changed(program: &Program, op: Op) -> Option<ValueId> {
    match op {
        Op::BufferPush { operands, .. }
        | Op::BufferAppend { operands, .. }
        | Op::BufferReplace { operands, .. }
        | Op::BufferMove { operands, .. }
        | Op::BufferPrepend { operands, .. }
        | Op::BufferExtend { operands, .. }
        | Op::BufferReserve { operands, .. } => program.values(operands).first().copied(),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::Lists;
    use crate::ir::test_support::BUFFERS;
    use crate::ir::{BufferSlice, Class};

    #[test]
    fn a_list_grown_in_a_loop_was_begun_where_the_loop_is() {
        let (mut program, main) = crate::ir::test_support::program("main");
        let (mut lists, mut entered, mut grown) = (Vec::new(), None, None);
        program.define(main, |b, _| {
            let class = Class::fixed(8);
            let shape = b.shape(&[class]);
            let zero = b.constant(Class::Word, 0);
            let element = b.constant(class, 0);
            let empty = b.buffer_empty(BUFFERS, shape);
            let (loop_, push) = (b.on_line("main", 1), b.on_line("main", 2));
            entered = Some(loop_);
            grown = Some(push);
            b.in_place_of(Some(loop_), |b| {
                b.loop_(&[empty, zero], &[], |b, state| {
                    lists.push(state[0]);
                    let sequence = BufferSlice::new(state[0], state[1], zero);
                    let [list, start] = b.buffer_push(sequence, shape, &[element]);
                    b.continue_(&[list, start]);
                });
            });
            lists.push(empty);
            b.ret(&[zero]);
        });
        let found = Lists::of(&program, program.function(main).body().unwrap());
        let [carried, empty] = lists[..] else {
            unreachable!()
        };
        assert_eq!(found.begun(&[carried], grown), BTreeSet::from([entered]));
        assert_eq!(found.begun(&[empty], grown), BTreeSet::from([grown]));
    }

    #[test]
    fn a_list_that_may_have_been_given_was_begun_nowhere() {
        let (mut program, _) = crate::ir::test_support::program("main");
        let list = Class::Buffer(BUFFERS);
        let kept = program.declare("kept", &[Class::Word, list], &[list]);
        let mut either = None;
        program.define(kept, |b, params| {
            let shape = b.shape(&[Class::fixed(8)]);
            let chosen = b.if_(
                params[0],
                &[list],
                |b| b.yield_(&[params[1]]),
                |b| {
                    let empty = b.buffer_empty(BUFFERS, shape);
                    b.yield_(&[empty]);
                },
            );
            either = Some(chosen[0]);
            b.ret(&chosen);
        });
        let found = Lists::of(&program, program.function(kept).body().unwrap());
        assert!(found.begun(&[either.unwrap()], None).is_empty());
    }
}
