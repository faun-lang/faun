//! Carry the fold state in place of the list. At each former append,
//! bind the consumer's field reads to the slice and copy its step.
use super::super::{
    Builder, Class, Exit, FunctionId, Op, Program, Terminator, ValueId,
    rewrite::{self, Pass, Rebuild},
};
use super::{Map, Pair};

pub(super) fn apply(p: &Program, pairs: Map<ValueId, Pair>) -> Program {
    let skip = pairs
        .values()
        .map(|pair| p.values(pair.fold.initial)[0])
        .collect();
    let mut plan = Plan {
        skip,
        pairs,
        helpers: Map::default(),
    };
    super::super::prune(&rewrite::rebuild(p, &mut plan))
}

struct Plan {
    skip: rustc_hash::FxHashSet<ValueId>,
    pairs: Map<ValueId, Pair>,
    helpers: Map<(FunctionId, FunctionId), FunctionId>,
}

impl Pass for Plan {
    fn op(&mut self, r: &Rebuild, b: &mut Builder, _: Op, results: &[ValueId]) -> bool {
        let Some(key) = results.first() else {
            return false;
        };
        if self.skip.contains(key) {
            return true;
        }
        let Some(pair) = self.pairs.get(key) else {
            return false;
        };
        let mut args = pair.without_list(r, r.source().values(pair.split.initial));
        let input = r.source().values(pair.fold.initial);
        let output = r.classes(results);
        args.extend(input[3..].iter().map(|&v| r.value(v)));
        let fresh = if let (Some(split), Some(fold)) = (pair.split.function, pair.fold.function) {
            if let Some(at) = pair.omitted {
                args.drain(at..at + 2);
            }
            let helper = *self
                .helpers
                .entry((split, fold))
                .or_insert_with(|| pair.define(r, b, &output));
            b.call(helper, &args)
        } else {
            pair.emit(r, b, args, &output)
        };
        r.stand(results, &fresh);
        true
    }
}

impl Pair {
    fn without_list(&self, r: &Rebuild, values: &[ValueId]) -> Vec<ValueId> {
        let at = self.producer.at;
        values[..at]
            .iter()
            .chain(&values[at + 3..])
            .map(|&v| r.value(v))
            .collect()
    }

    fn params(&self, p: &Program) -> Vec<ValueId> {
        let split = p.values(p.region(self.split.body).params);
        let fold = p.values(p.region(self.fold.body).params);
        let at = self.producer.at;
        [&split[..at], &split[at + 3..], &fold[3..]].concat()
    }

    fn define(&self, r: &Rebuild, b: &mut Builder, output: &[Class]) -> FunctionId {
        let p = r.source();
        let mut params = r.classes(&self.params(p));
        if let Some(at) = self.omitted {
            params.drain(at..at + 2);
        }
        b.define_routine("seq.fold_slices", &params, output, |b, args| {
            let mut initial = args.to_vec();
            if let Some(at) = self.omitted {
                let zero = b.constant(Class::Word, 0);
                initial.splice(at..at, [zero, zero]);
            }
            self.emit(&Rebuild::new(p), b, initial, &[]);
        })
    }

    fn emit(
        &self,
        r: &Rebuild,
        b: &mut Builder,
        mut initial: Vec<ValueId>,
        output: &[Class],
    ) -> Vec<ValueId> {
        let p = r.source();
        let params = self.params(p);
        for (arg, &param) in initial.iter_mut().zip(&params) {
            *arg = b.convert(p.class(param), *arg);
        }
        b.loop_(&initial, output, |b, state| {
            r.stand(&params, state);
            // Constants shared by the loop test and its step dominate both writes.
            for (op, values) in p.walk(self.fold.body) {
                if let Op::Constant { value } = *op {
                    r.stands_for(values[0], b.constant(p.class(values[0]), value));
                }
            }
            let mut writer = Split {
                pair: self,
                state: &state[p.values(self.split.initial).len() - 3..],
            };
            r.region(b, self.split.body, &[], &mut writer);
        })
    }
}

#[derive(Clone, Copy)]
struct Split<'a> {
    pair: &'a Pair,
    state: &'a [ValueId],
}

impl Pass for Split<'_> {
    fn op(&mut self, r: &Rebuild, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let p = r.source();
        let writes = self.pair.producer.writes;
        match op {
            Op::If {
                condition,
                then_region,
                else_region,
            } if results == p.outgoing(self.pair.split.body) => {
                let mut other = *self;
                b.if_(
                    r.value(condition),
                    &[],
                    |b| r.region(b, then_region, &[], self),
                    |b| r.region(b, else_region, &[], &mut other),
                );
                true
            }
            Op::BufferAppend { .. } => writes.iter().any(|w| w.buffer == results[0]),
            Op::Binary { .. } => writes.iter().any(|w| w.length == results[0]),
            _ => false,
        }
    }

    fn exit(&mut self, r: &Rebuild, b: &mut Builder, t: Terminator) -> bool {
        let p = r.source();
        let pair = self.pair;
        let values = p.values(t.values);
        if values == p.outgoing(pair.split.body) {
            return true;
        }
        let at = pair.producer.at;
        let [first, last] = pair.producer.writes;
        let source = p.values(p.region(pair.split.body).params);
        let rest = if t.exit == Exit::Continue && values.get(at) == Some(&source[at]) {
            let mut next = pair.without_list(r, values);
            next.extend(self.state);
            b.continue_(&next);
            return true;
        } else if t.exit == Exit::Continue && values.get(at) == Some(&first.buffer) {
            Some(pair.without_list(r, values))
        } else if t.exit == Exit::Yield && values.first() == Some(&last.buffer) {
            None
        } else {
            return false;
        };
        let piece = if rest.is_some() {
            &first.piece
        } else {
            &last.piece
        };
        let mut step = Step { pair, piece, rest };
        r.region(b, pair.consumer.read, &[], &mut step);
        true
    }
}

struct Step<'a> {
    pair: &'a Pair,
    piece: &'a [ValueId],
    rest: Option<Vec<ValueId>>,
}

impl Pass for Step<'_> {
    fn op(&mut self, r: &Rebuild, _: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        if let Op::BufferField { index, .. } = op {
            r.stands_for(
                results[0],
                r.value(self.piece[usize::try_from(index).expect("slice field")]),
            );
            return true;
        }
        results
            .first()
            .is_some_and(|v| self.pair.consumer.advance.contains(v))
    }
    fn exit(&mut self, r: &Rebuild, b: &mut Builder, t: Terminator) -> bool {
        if t.exit != Exit::Continue {
            return false;
        }
        let next = &r.source().values(t.values)[3..];
        if let Some(rest) = &self.rest {
            let mut args = rest.clone();
            args.extend(next.iter().map(|&v| r.value(v)));
            b.continue_(&args);
        } else {
            let out: Vec<_> = next[..self.pair.consumer.result]
                .iter()
                .map(|&v| r.value(v))
                .collect();
            b.leave(self.pair.fold.exit(), &out);
        }
        true
    }
}
