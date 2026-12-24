//! Whether a loop is expected to run many rounds, read from its machine IR.
//!
//! A loop that steps a parameter by an amount it does not change, on every
//! `Continue`, and compares that parameter counts towards a bound, as a
//! walk over a list or a range does, and is expected to run many rounds.
//! Any other loop stops on what it reads, as a search does, and is expected
//! to run few: a hash table's probe usually stops at its first place.

use faun_machine::ir::{Binary, Exit, Op, Program, RegionId, Terminator, ValueId};
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use crate::registers::Rounds;

/// How far a value is followed back through steps and conversions.
const STEPS: usize = 8;

pub(super) fn rounds(source: &Program, body: RegionId) -> Rounds {
    let read = Read::of(source, body);
    let steps = read.steps();
    let params = source.values(source.region(body).params);
    let is_counter = |at: usize, param: ValueId| {
        let stepped = |&values: &&[ValueId]| {
            origin(&steps, values[at])
                == Some(Origin {
                    value: param,
                    stepped: true,
                })
        };
        let compared =
            |&value: &ValueId| origin(&steps, value).is_some_and(|origin| origin.value == param);
        read.continues.iter().all(stepped) && read.compared.iter().any(compared)
    };
    let counted = !read.continues.is_empty()
        && params
            .iter()
            .enumerate()
            .any(|(at, &param)| is_counter(at, param));
    if counted { Rounds::Many } else { Rounds::Few }
}

/// The value another was stepped or converted from, and whether a step is
/// among them.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Origin {
    value: ValueId,
    stepped: bool,
}

fn origin(steps: &HashMap<ValueId, Origin>, value: ValueId) -> Option<Origin> {
    let mut found = Origin {
        value,
        stepped: false,
    };
    for _ in 0..STEPS {
        let Some(step) = steps.get(&found.value) else {
            return Some(found);
        };
        found = Origin {
            value: step.value,
            stepped: found.stepped || step.stepped,
        };
    }
    None
}

struct Conversion {
    result: ValueId,
    value: ValueId,
}

struct Sum {
    result: ValueId,
    op: Binary,
    left: ValueId,
    right: ValueId,
}

/// What a loop's own body does, without the bodies of loops inside it.
struct Read<'a> {
    /// The loop's parameters and every result its body computes.
    varying: HashSet<ValueId>,
    sums: Vec<Sum>,
    conversions: Vec<Conversion>,
    compared: Vec<ValueId>,
    continues: Vec<&'a [ValueId]>,
}

impl<'a> Read<'a> {
    fn of(source: &'a Program, body: RegionId) -> Self {
        let mut read = Self {
            varying: source
                .values(source.region(body).params)
                .iter()
                .copied()
                .collect(),
            sums: Vec::new(),
            conversions: Vec::new(),
            compared: Vec::new(),
            continues: Vec::new(),
        };
        let mut regions = vec![body];
        while let Some(region) = regions.pop() {
            for (op, results) in source.walk(region) {
                if !matches!(op, Op::Constant { .. }) {
                    read.varying.extend(results);
                }
                read.op(*op, results, &mut regions);
            }
            if let Some(Terminator {
                exit: Exit::Continue,
                values,
                ..
            }) = source.region(region).terminator
            {
                read.continues.push(source.values(values));
            }
        }
        read
    }

    fn op(&mut self, op: Op, results: &[ValueId], regions: &mut Vec<RegionId>) {
        match (op, results) {
            (
                Op::If {
                    then_region,
                    else_region,
                    ..
                },
                _,
            ) => regions.extend([then_region, else_region]),
            (
                Op::Binary {
                    op: op @ (Binary::Add | Binary::Sub | Binary::Monus),
                    left,
                    right,
                },
                &[result],
            ) => {
                self.sums.push(Sum {
                    result,
                    op,
                    left,
                    right,
                });
                if op == Binary::Monus {
                    self.compared.extend([left, right]);
                }
            }
            (Op::Convert { value }, &[result]) => {
                self.conversions.push(Conversion { result, value });
            }
            (Op::Compare { left, right, .. }, _) => self.compared.extend([left, right]),
            _ => {}
        }
    }

    /// A sum steps its operand by an amount the loop does not change.
    fn steps(&self) -> HashMap<ValueId, Origin> {
        let is_amount = |value: ValueId| !self.varying.contains(&value);
        let mut steps = HashMap::default();
        for &Sum {
            result,
            op,
            left,
            right,
        } in &self.sums
        {
            let from = if is_amount(right) {
                left
            } else if op == Binary::Add && is_amount(left) {
                right
            } else {
                continue;
            };
            steps.insert(
                result,
                Origin {
                    value: from,
                    stepped: true,
                },
            );
        }
        for &Conversion { result, value } in &self.conversions {
            steps.insert(
                result,
                Origin {
                    value,
                    stepped: false,
                },
            );
        }
        steps
    }
}

#[cfg(test)]
mod tests {
    use faun_machine::ir::{Builder, Class, Relation};

    use super::*;

    /// A loop over `count` from 100, which `next` gives the next state of.
    fn loop_rounds(next: impl Fn(&mut Builder, ValueId, ValueId) -> ValueId) -> Rounds {
        let (mut program, main) = Program::new("main");
        program.define(main, |builder, _| {
            let initial = [
                builder.constant(Class::Word, 100),
                builder.constant(Class::Word, 7),
            ];
            let result = builder.loop_(&initial, &[Class::Word], |builder, params| {
                let zero = builder.constant(Class::Word, 0);
                let done = builder.compare(Relation::Equal, params[0], zero);
                builder.if_(
                    done,
                    &[],
                    |builder| builder.break_(&[params[1]]),
                    |builder| {
                        let count = next(builder, params[0], params[1]);
                        builder.continue_(&[count, params[1]]);
                    },
                );
            });
            builder.ret(&result);
        });
        let body = program.function(main).body().expect("a defined main");
        let looped = program.every(body).find_map(|op| match *op {
            Op::Loop { body, .. } => Some(body),
            _ => None,
        });
        rounds(&program, looped.expect("a loop"))
    }

    #[test]
    fn loop_stepping_what_it_compares_runs_many_rounds() {
        let counted = loop_rounds(|builder, count, _| {
            let one = builder.constant(Class::Word, 1);
            builder.binary(Binary::Sub, count, one)
        });
        assert_eq!(counted, Rounds::Many);
    }

    #[test]
    fn loop_wrapping_what_it_compares_runs_few_rounds() {
        let searched = loop_rounds(|builder, count, room| {
            let one = builder.constant(Class::Word, 1);
            let next = builder.binary(Binary::Add, count, one);
            builder.binary(Binary::Mod, next, room)
        });
        assert_eq!(searched, Rounds::Few);
    }

    #[test]
    fn loop_stepping_by_what_it_changes_runs_few_rounds() {
        let doubled = loop_rounds(|builder, count, _| builder.binary(Binary::Add, count, count));
        assert_eq!(doubled, Rounds::Few);
    }
}
