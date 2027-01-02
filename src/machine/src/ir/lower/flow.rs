use super::{
    Callee, Class, FunctionIds, LoopBody, LoweredValue, Lowering, ReturnTo, ReturnValue, Round,
    ValueId, calls_of, met, returned, tail_calls, tails,
};
use crate::ir::{Builder, Termination};

pub(super) struct EnclosingLoop {
    id: barb::FnId,
    params: Vec<Class>,
    destination: ReturnTo,
}

/// The arguments a loop starts with, and the classes of its parameters.
#[derive(Clone, Copy)]
pub(super) struct LoopStart<'a> {
    pub(super) held: &'a [Class],
    pub(super) args: &'a [ValueId],
}

impl Lowering<'_> {
    /// Writes a function's body as a loop. Constant tables at the start of the
    /// body are built once, before the loop. Each iteration can borrow them,
    /// and the result can still refer to them.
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

    /// Writes the constant tables of byte strings that `body` starts with.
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

    /// Lowers a function that calls itself in tail position to a loop over its
    /// parameters.
    ///
    /// The recursion then uses one stack frame. A loop nested in the function
    /// may also call the function in tail position, and that call continues the
    /// outer loop.
    pub(super) fn looped(
        &self,
        machine: &mut crate::ir::builder::Batch<'_>,
        FunctionIds {
            source: id,
            machine: into,
        }: FunctionIds,
        LoopBody {
            body,
            tails,
            nested,
            beside,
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
            if let Some(beside) = beside {
                self.in_turns(b, (id, body, &held), beside, params, destination);
                return Ok(());
            }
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

    /// Writes two functions that call each other in tail position as loops that
    /// take turns. Each breaks with the arguments of the other.
    fn in_turns(
        &self,
        b: &mut Builder,
        (first, body, held): (barb::FnId, barb::Body, &[Class]),
        second: barb::FnId,
        params: &[ValueId],
        destination: &ReturnTo,
    ) {
        let Callee::Inline { params: own, .. } = &self.callees[second.index()] else {
            unreachable!("a function written beside another has no function of its own");
        };
        let after = self.barb.function(second).body().expect("it has a body");
        let finish = |b: &mut Builder, result| {
            if let Err(why) = returned(b, result, destination) {
                self.record_error(why);
            }
        };
        b.loop_at(held, params, &[], |b, state| {
            b.ends(Termination::MayHang);
            let start = LoopStart { held, args: state };
            self.onward.replace(tail_calls(self.barb, second, body));
            let passed = self.source_loop(b, first, body, start, own, finish);
            if !b.loop_breaks() {
                return;
            }
            self.looping.replace(self.tail_calls(second, after));
            self.onward.replace(tail_calls(self.barb, first, after));
            self.round.borrow_mut().push(Round {
                id: second,
                nested: self.nested_loops(second, after),
                params: own.clone(),
                destination: destination.clone(),
            });
            let start = LoopStart {
                held: own,
                args: &passed,
            };
            let next = self.source_loop(b, second, after, start, held, finish);
            self.round.borrow_mut().pop();
            if b.loop_breaks() {
                b.continue_(&next);
            }
        });
        self.onward.borrow_mut().clear();
    }

    /// Returns the functions that `body` calls in tail position and that can be
    /// written as nested loops.
    ///
    /// Each one calls `id`, and only in tail position. See `can_nest_loop`,
    /// which makes the same choice for the whole program.
    pub(super) fn nested_loops(&self, id: barb::FnId, body: barb::Body) -> Vec<barb::FnId> {
        tails(self.barb, body)
            .into_iter()
            .filter_map(|expr| match self.barb.expr(expr) {
                barb::Expr::Call(callee, _)
                    if callee != id
                        && self.beside[id.index()] != Some(callee)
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

    /// Returns the function being lowered as a loop, if `id` is a loop nested
    /// in it that continues it.
    pub(super) fn enclosing_loop(&self, id: barb::FnId) -> Option<EnclosingLoop> {
        let round = self.round.borrow();
        let round = round.last().filter(|round| round.nested.contains(&id))?;
        Some(EnclosingLoop {
            id: round.id,
            params: round.params.clone(),
            destination: round.destination.clone(),
        })
    }

    /// Writes a nested loop that can continue the loop around it.
    ///
    /// The nested loop calls the outer function in tail position. That call
    /// breaks out of the nested loop with the new arguments, and the outer loop
    /// then continues with them. Any other result is returned from the outer
    /// function directly. A real call would use a stack frame for each
    /// iteration.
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
        // This loop can contain loops that continue it in turn.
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
        // The known argument values may rule out every path that continues the
        // outer loop.
        if b.loop_breaks() {
            b.continue_(&next);
        }
    }

    /// Writes a function that is called from one place as a loop there.
    ///
    /// The loop continues where the function calls itself and breaks with the
    /// function's result. Returns `None` if no path returns, since the code
    /// after the call is never reached.
    pub(super) fn inlined(
        &self,
        b: &mut Builder,
        id: barb::FnId,
        start: LoopStart<'_>,
        returns: &[Class],
    ) -> Option<Vec<ValueId>> {
        let body = self.barb.function(id).body().expect("a loop has a body");
        let tails = self.tail_calls(id, body);
        // The caller may itself be in the middle of a loop, so its tail calls
        // are restored afterwards.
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

    /// Returns whether any path through the loop `id` returns.
    /// [`Self::inlined`] finds the same by writing the loop, but some choices
    /// about the call are made before that.
    pub(super) fn leaves(&self, id: barb::FnId) -> bool {
        let body = self.barb.function(id).body().expect("a loop has a body");
        let mut carried: Vec<_> = self.parameter_layouts(id).collect();
        let outer = self.looping.replace(self.tail_calls(id, body));
        let result = self.body_result(body, &mut carried);
        *self.looping.borrow_mut() = outer;
        !matches!(result, ReturnValue::Never)
    }

    /// Returns whether `expr` is a tail call of the current loop's function to
    /// itself, which continues the loop.
    pub(super) fn is_loop_back_edge(&self, expr: barb::ExprId) -> bool {
        self.looping.borrow().contains(&expr)
    }

    /// Returns the calls of `id` to itself in tail position, including those in
    /// the arms of a match at the end of the body.
    pub(super) fn tail_calls(&self, id: barb::FnId, body: barb::Body) -> Vec<barb::ExprId> {
        tail_calls(self.barb, id, body)
    }
}
