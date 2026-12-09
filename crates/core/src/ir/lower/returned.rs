//! Calls do not need to return a buffer the caller already passed.
//! Check the physical alias before letting pruning and claims see the
//! caller's reads as uses of the original argument.

use super::{Callee, Demand, Storage, classes};
use crate::ir::data_layout::switches::RETURNED_PIECE_BUFFERS;
use crate::ir::rewrite::{self, Pass, Rebuild};
use crate::ir::{Builder, Class, Exit, Op, Program, RegionId, Terminator, ValueId, steady};

#[derive(Clone, Copy)]
pub(super) struct ReturnedBuffer {
    parameter: usize,
    result: usize,
}

pub(super) fn project(
    optimized: &barb::Optimized,
    demand: &Demand<'_>,
    callees: &[Callee],
    machine: &Program,
) -> Vec<Option<ReturnedBuffer>> {
    if !RETURNED_PIECE_BUFFERS {
        return Vec::new();
    }
    let mut buffers = vec![None; machine.functions().len()];
    for (id, callee) in demand.program.function_ids().zip(callees) {
        if let Callee::Function(machine_id) = *callee
            && machine_id != machine.entry()
        {
            buffers[machine_id.index()] = Projection { demand, id }.buffer(optimized);
        }
    }
    buffers
}

struct Projection<'a> {
    demand: &'a Demand<'a>,
    id: barb::FnId,
}

impl Projection<'_> {
    fn buffer(&self, optimized: &barb::Optimized) -> Option<ReturnedBuffer> {
        let program = self.demand.program;
        let Storage::Seq(result) = self.demand.carries[program.function(self.id).result.index()]
        else {
            return None;
        };
        let [piece] = optimized.returned_pieces(self.id) else {
            return None;
        };
        let result_classes = &self.demand.leaves[result.range()];
        let result = result_classes
            .iter()
            .position(|&class| matches!(class, Class::Buffer(_)))?;
        let parameter = self.buffer_argument(piece.parameter, result_classes[result])?;
        Some(ReturnedBuffer { parameter, result })
    }

    fn buffer_argument(&self, source: usize, buffer: Class) -> Option<usize> {
        let params = self.demand.program.params(self.id);
        let bounds = self.demand.facts.parameter_bounds(self.id);
        let used = &self.demand.takes[self.id.index()];
        let mut offset = 0;
        for (at, ((&ty, &bounds), &used)) in params.iter().zip(bounds).zip(used).enumerate() {
            let storage = self.demand.carries[ty.index()];
            let Some(carried) = used.then(|| storage.representation(bounds)).flatten() else {
                continue;
            };
            let leaves = classes(&self.demand.leaves, &carried);
            if at == source && matches!(storage, Storage::Seq(_)) {
                return leaves
                    .iter()
                    .position(|&class| class == buffer)
                    .map(|leaf| offset + leaf);
            }
            offset += leaves.len();
        }
        None
    }
}

pub(super) fn substitute(source: Program, mut returned: Vec<Option<ReturnedBuffer>>) -> Program {
    if returned.iter().all(Option::is_none) {
        return source;
    }
    let mut proof = Proof {
        source: &source,
        aliases: steady::loop_aliases(&source),
        returns: Vec::new(),
    };
    for (function, returned) in source.functions().iter().zip(&mut returned) {
        let Some(buffer) = *returned else { continue };
        if !function
            .body()
            .is_some_and(|body| proof.keeps_buffer(body, buffer))
        {
            *returned = None;
        }
    }
    if returned.iter().all(Option::is_none) {
        source
    } else {
        rewrite::rebuild(&source, &mut Substitute(returned))
    }
}

struct Proof<'a> {
    source: &'a Program,
    aliases: Vec<Option<ValueId>>,
    returns: Vec<Terminator>,
}

impl Proof<'_> {
    fn keeps_buffer(&mut self, body: RegionId, buffer: ReturnedBuffer) -> bool {
        self.returns.clear();
        self.region(body);
        let parameter = self.source.values(self.source.region(body).params)[buffer.parameter];
        !self.returns.is_empty()
            && self.returns.iter().all(|exit| {
                exit.exit == Exit::Return
                    && self.root(self.source.values(exit.values)[buffer.result]) == parameter
            })
    }

    fn region(&mut self, region: RegionId) -> Option<Terminator> {
        for (op, results) in self.source.walk(region) {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    let exits = [self.region(then_region), self.region(else_region)];
                    let yields = exits
                        .into_iter()
                        .flatten()
                        .filter(|exit| exit.exit == Exit::Yield);
                    let values: Vec<_> =
                        yields.map(|exit| self.source.values(exit.values)).collect();
                    self.join(results, &values);
                }
                Op::Loop { body, .. } => {
                    self.region(body);
                    let breaks = steady::loop_exits(self.source, body, Exit::Break);
                    let values: Vec<_> = breaks.iter().map(Vec::as_slice).collect();
                    self.join(results, &values);
                }
                _ => {}
            }
        }
        let exit = self.source.region(region).terminator?;
        if matches!(exit.exit, Exit::Return | Exit::TailCall(_)) {
            self.returns.push(exit);
        }
        Some(exit)
    }

    fn root(&self, mut value: ValueId) -> ValueId {
        while let Some(next) = self.aliases[value.index()] {
            value = next;
        }
        value
    }

    fn join(&mut self, results: &[ValueId], paths: &[&[ValueId]]) {
        let Some((first, rest)) = paths.split_first() else {
            return;
        };
        for (at, &result) in results.iter().enumerate() {
            let value = self.root(first[at]);
            if rest.iter().all(|path| self.root(path[at]) == value) {
                self.aliases[result.index()] = Some(value);
            }
        }
    }
}

struct Substitute(Vec<Option<ReturnedBuffer>>);

impl Pass for Substitute {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        let Op::Call { function, args } = op else {
            return false;
        };
        let Some(buffer) = self.0[function.index()] else {
            return false;
        };
        let args = rebuild.args(args);
        let mut returned = b.call(function, &args);
        returned[buffer.result] = args[buffer.parameter];
        for (&old, new) in results.iter().zip(returned) {
            rebuild.stands_for(old, new);
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replaces_only_a_buffer_returned_on_every_path() {
        for preserves_buffer in [true, false] {
            let (mut program, main) = Program::new("main");
            let ty = program.declare_type(
                "Bytes",
                crate::ir::Holds::Elements(crate::ir::ListForm::Slice),
            );
            let buffer = Class::Buffer(ty);
            let piece = program.declare("piece", &[buffer, buffer, Class::fixed(1)], &[buffer]);
            program.define(piece, |b, args| {
                b.if_(
                    args[2],
                    &[],
                    |b| b.ret(&[args[0]]),
                    |b| b.ret(&[if preserves_buffer { args[0] } else { args[1] }]),
                );
            });
            program.define(main, |b, _| {
                let bytes = b.shape(&[Class::fixed(8)]);
                let first = b.buffer_empty(ty, bytes);
                let other = b.buffer_empty(ty, bytes);
                let condition = b.constant(Class::fixed(1), 0);
                let result = b.call_one(piece, &[first, other, condition]);
                b.keep(result);
                let zero = b.constant(Class::Word, 0);
                b.ret(&[zero]);
            });
            let given = vec![
                None,
                Some(ReturnedBuffer {
                    parameter: 0,
                    result: 0,
                }),
            ];
            let rewritten = substitute(program, given);
            let body = rewritten.function(main).body().unwrap();
            assert_eq!(keeps_argument(&rewritten, body), preserves_buffer);
        }
    }

    fn keeps_argument(program: &Program, body: RegionId) -> bool {
        let passed = program.walk(body).find_map(|(op, _)| match *op {
            Op::Call { args, .. } => Some(program.values(args)[0]),
            _ => None,
        });
        let kept = program.walk(body).find_map(|(op, _)| match *op {
            Op::Keep { value } => Some(value),
            _ => None,
        });
        assert!(passed.is_some() && kept.is_some());
        passed == kept
    }
}
