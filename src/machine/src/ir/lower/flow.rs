use super::{
    Callee, Class, FunctionIds, LoopBody, LoweredValue, Lowering, Program, ReturnTo, ReturnValue,
    Round, ValueId, calls_of, met, returned, tail_calls, tails,
};
use crate::ir::{Builder, Termination};

pub(super) struct EnclosingLoop {
    id: barb::FnId,
    params: Vec<Class>,
    destination: ReturnTo,
}

/// What a loop starts with, and the classes it holds that at.
#[derive(Clone, Copy)]
pub(super) struct LoopStart<'a> {
    pub(super) held: &'a [Class],
    pub(super) args: &'a [ValueId],
}

impl Lowering<'_> {
    /// Materialize leading constant tables at loop entry. Their managed views
    /// can be borrowed on every iteration and still escape through a result.
    fn source_loop(
        &self,
        b: &mut Builder,
        id: barb::FnId,
        mut body: barb::Body,
        start: LoopStart<'_>,
        returns: &[Class],
        finish: impl FnOnce(&mut Builder, ReturnValue<LoweredValue>),
    ) -> Vec<ValueId> {
        let prefix = self.leading_tables(b, body);
        let run = body.bindings.range();
        body.bindings = barb::Range::of(run.start + prefix.len(), run.len() - prefix.len());
        let around = b.writing();
        let written = self.barb.written(id);
        b.write_at(written.map(|place| self.barb.places().somewhere(place)));
        let of_loop = b.writing();
        let left = b.loop_at(start.held, start.args, returns, |b, state| {
            b.resume(around);
            b.ends(if self.facts.returns(id) {
                Termination::Ends
            } else {
                Termination::MayHang
            });
            let mut locals = self.parameters(b, id, state);
            locals.extend(prefix.into_iter().map(Some));
            let mut statics = vec![None; locals.len()];
            let result = self.body(b, body, &mut locals, &mut statics);
            finish(b, result);
            b.resume(of_loop);
        });
        b.resume(around);
        left
    }

    /// The constant byte tables that `body` begins with, written before it.
    fn leading_tables(&self, b: &mut Builder, body: barb::Body) -> Vec<LoweredValue> {
        let mut prefix = Vec::new();
        for &binding in self.barb.bindings(body.bindings) {
            let barb::Expr::Static(literal) = self.barb.expr(binding) else {
                break;
            };
            let value = self.barb.constant(literal);
            let ty = value.owner();
            if !self.is_sequence(ty) {
                break;
            }
            let barb::TypeShape::Sequence { element, .. } = barb::type_shape(self.barb, ty) else {
                break;
            };
            if !self.is_byte_sequence(element) {
                break;
            }
            let bounds = self.facts.expression_bounds(binding);
            let lowered = self.lower_static_value(b, self.carried(ty, bounds), value);
            prefix.push(self.known_length(b, lowered, bounds));
        }
        prefix
    }

    /// A function calling itself in tail position, which iterates again
    /// instead: the body is a loop over the parameters, and it leaves by
    /// returning. However deep the recursion, the stack is one frame deep.
    /// So too where a loop it holds calls it: that call iterates again,
    /// from inside the held loop.
    pub(super) fn looped(
        &self,
        machine: &mut Program,
        FunctionIds {
            source: id,
            machine: into,
        }: FunctionIds,
        LoopBody {
            body,
            tails,
            nested,
        }: LoopBody,
        destination: &ReturnTo,
    ) -> Result<(), String> {
        *self.looping.borrow_mut() = tails;
        let defined = machine.try_define(into, |b, params| {
            let held = b.parameter_classes(into).to_vec();
            self.round.borrow_mut().push(Round {
                id,
                nested,
                params: held.clone(),
                destination: destination.clone(),
            });
            let mut lowered = Ok(());
            self.source_loop(
                b,
                id,
                body,
                LoopStart {
                    held: &held,
                    args: params,
                },
                &[],
                |b, result| {
                    lowered = returned(b, result, destination);
                },
            );
            lowered
        });
        self.looping.borrow_mut().clear();
        self.round.borrow_mut().clear();
        defined
    }

    /// The loops `body` holds where it answers, each written there, that go
    /// on to another round of `id` by calling it, and only in tail position:
    /// what [`can_nest_loop`] says, for a loop being lowered.
    pub(super) fn nested_loops(&self, id: barb::FnId, body: barb::Body) -> Vec<barb::FnId> {
        tails(self.barb, body)
            .into_iter()
            .filter_map(|expr| match self.barb.expr(expr) {
                barb::Expr::Call(callee, _)
                    if callee != id
                        && matches!(self.callees[callee.index()], Callee::Inline { .. }) =>
                {
                    let nested_body = self.barb.function(callee).body()?;
                    let onward = tail_calls(self.barb, id, nested_body);
                    let all = calls_of(self.barb, nested_body, id);
                    (!onward.is_empty() && all.len() == onward.len()).then_some(callee)
                }
                _ => None,
            })
            .collect()
    }

    /// The function being lowered as a loop, where `id` is a loop it holds
    /// that continues to its next round: what that round takes, and how the
    /// function answers.
    pub(super) fn enclosing_loop(&self, id: barb::FnId) -> Option<EnclosingLoop> {
        let round = self.round.borrow();
        let round = round.last().filter(|round| round.nested.contains(&id))?;
        Some(EnclosingLoop {
            id: round.id,
            params: round.params.clone(),
            destination: round.destination.clone(),
        })
    }

    /// A loop held where the function lowered as a loop answers, which goes
    /// on to the function's next round by calling it: written as a loop
    /// there, left with the next round's arguments, after which the function
    /// iterates. What else it answers, the function answers, from inside
    /// it. Calling the function from inside would leave a frame on the
    /// stack for every round of the function.
    pub(super) fn lower_nested_loop(
        &self,
        b: &mut Builder,
        id: barb::FnId,
        args: &[ValueId],
        EnclosingLoop {
            id: outer,
            params,
            destination,
        }: EnclosingLoop,
    ) {
        let body = self.barb.function(id).body().expect("a loop has a body");
        let tails = self.tail_calls(id, body);
        let onward = tail_calls(self.barb, outer, body);
        let Callee::Inline { params: own, .. } = &self.callees[id.index()] else {
            unreachable!("a nested loop must be emitted at its call site");
        };
        // It may hold loops of its own, which go on to its next round.
        self.round.borrow_mut().push(Round {
            id,
            nested: self.nested_loops(id, body),
            params: own.clone(),
            destination: destination.clone(),
        });
        let looping = self.looping.replace(tails);
        let leaving = self.onward.replace(onward);
        let next = self.source_loop(
            b,
            id,
            body,
            LoopStart { held: own, args },
            &params,
            |b, result| {
                if let Err(why) = returned(b, result, &destination) {
                    self.record_error(why);
                }
            },
        );
        *self.looping.borrow_mut() = looping;
        *self.onward.borrow_mut() = leaving;
        self.round.borrow_mut().pop();
        // What is known of its arguments may leave no path to the next round.
        if b.loop_breaks() {
            b.continue_(&next);
        }
    }

    /// Whether `expr` is a call of the function being lowered as a loop, to
    /// itself in tail position, which iterates again.
    /// A loop called from one place, as a loop there: iterating where it
    /// calls itself, and leaving it with what it returns. `None` where no
    /// path through it returns, so nothing after it is reached.
    pub(super) fn inlined(
        &self,
        b: &mut Builder,
        id: barb::FnId,
        start: LoopStart<'_>,
        returns: &[Class],
    ) -> Option<Vec<ValueId>> {
        let body = self.barb.function(id).body().expect("a loop has a body");
        let tails = self.tail_calls(id, body);
        // The place calling it may be iterating a loop of its own, which
        // it goes back to once this one is left.
        let outer = self.looping.replace(tails);
        let mut leaves = true;
        let left = self.source_loop(b, id, body, start, returns, |b, result| match result {
            ReturnValue::Value(lowered) => {
                let values: Vec<_> = lowered
                    .values()
                    .iter()
                    .zip(returns)
                    .map(|(&value, &class)| met(b, value, class))
                    .collect();
                b.break_(&values);
            }
            ReturnValue::Nothing => b.break_(&[]),
            ReturnValue::Never => leaves = false,
        });
        *self.looping.borrow_mut() = outer;
        debug_assert_eq!(leaves, self.leaves(id), "a loop leaves as its body said");
        leaves.then_some(left)
    }

    /// Whether any path through the loop `id`, written where it is called,
    /// returns: what [`Self::inlined`] finds by lowering it, for whatever
    /// decides what the call is before then.
    pub(super) fn leaves(&self, id: barb::FnId) -> bool {
        let body = self.barb.function(id).body().expect("a loop has a body");
        let mut carried: Vec<_> = self
            .barb
            .params(id)
            .iter()
            .zip(self.facts.parameter_bounds(id))
            .zip(&self.takes[id.index()])
            .map(|((ty, bounds), used)| {
                (*used && self.carries[ty.index()].carried()).then(|| self.carried(*ty, *bounds))
            })
            .collect();
        let outer = self.looping.replace(self.tail_calls(id, body));
        let result = self.body_result(body, &mut carried);
        *self.looping.borrow_mut() = outer;
        !matches!(result, ReturnValue::Never)
    }

    pub(super) fn is_loop_back_edge(&self, expr: barb::ExprId) -> bool {
        self.looping.borrow().contains(&expr)
    }

    /// The calls of `id` to itself in tail position: a body's tail, and
    /// the tails of each arm of a match there.
    pub(super) fn tail_calls(&self, id: barb::FnId, body: barb::Body) -> Vec<barb::ExprId> {
        tail_calls(self.barb, id, body)
    }
}
