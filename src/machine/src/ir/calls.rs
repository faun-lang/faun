//! Calls made in loops and the calls they reach.

use super::{Exit, FunctionId, Op, Program, RegionId, Returns, ValueId};

#[derive(Clone, Copy)]
pub(super) enum Purpose {
    /// A call on the way out of a loop doesn't warrant an inline copy.
    Inline,
    /// A block may serve any call in a loop or a recursive function.
    Frame,
}

impl Purpose {
    const fn repeats(self, later: bool, onward: Onward) -> bool {
        match self {
            Self::Inline => later,
            Self::Frame => onward.in_loop,
        }
    }
}

pub(super) struct Call {
    pub(super) function: FunctionId,
    pub(super) first: Option<ValueId>,
    pub(super) repeats: bool,
}

#[derive(Default)]
pub(super) struct Calls {
    pub(super) sites: Vec<Call>,
    pub(super) repeated: bool,
    /// A tail call between functions prevents passing a block in either.
    pub(super) excluded: bool,
}

impl Calls {
    pub(super) fn of(source: &Program, purpose: Purpose) -> Vec<Self> {
        let mut calls: Vec<Self> = source.functions.ids().map(|_| Self::default()).collect();
        for (id, function) in source.functions.iter_enumerated() {
            let Some(body) = function.body() else {
                continue;
            };
            let mut walk = Walk {
                source,
                purpose,
                caller: id,
                calls: &mut calls,
                recursive: false,
            };
            walk.region(body, Onward::default());
            if matches!(purpose, Purpose::Frame) && walk.recursive {
                for site in &mut calls[id.index()].sites {
                    site.repeats = true;
                }
            }
        }
        Self::propagate(&mut calls);
        calls
    }

    /// A repeated call repeats all calls made by its callee.
    fn propagate(calls: &mut [Self]) {
        let mut pending: Vec<_> = calls
            .iter()
            .flat_map(|row| &row.sites)
            .filter(|site| site.repeats)
            .map(|site| site.function)
            .collect();
        while let Some(id) = pending.pop() {
            let row = &mut calls[id.index()];
            if !row.repeated {
                row.repeated = true;
                for site in &mut row.sites {
                    site.repeats = true;
                    pending.push(site.function);
                }
            }
        }
    }
}

struct Walk<'a> {
    source: &'a Program,
    purpose: Purpose,
    caller: FunctionId,
    calls: &'a mut [Calls],
    recursive: bool,
}

#[derive(Clone, Copy, Default)]
struct Onward {
    yields: bool,
    breaks: bool,
    in_loop: bool,
}

impl Walk<'_> {
    fn call(&mut self, function: FunctionId, first: Option<ValueId>, repeats: bool) {
        self.recursive |= self.caller == function;
        self.calls[self.caller.index()].sites.push(Call {
            function,
            first,
            repeats,
        });
    }

    fn tail(&mut self, function: FunctionId) {
        match self.purpose {
            Purpose::Inline => self.call(function, None, false),
            Purpose::Frame if function == self.caller => self.recursive = true,
            Purpose::Frame if self.source.function(function).returns != Returns::Never => {
                self.calls[self.caller.index()].excluded = true;
                self.calls[function.index()].excluded = true;
            }
            Purpose::Frame => {}
        }
    }

    /// Returns whether control can reach another round of the enclosing loop.
    fn region(&mut self, region: RegionId, onward: Onward) -> bool {
        let source = self.source;
        let exit = source.region(region).terminator.map(|end| end.exit);
        if let Some(Exit::TailCall(function)) = exit {
            self.tail(function);
        }
        let mut turns = exit == Some(Exit::Continue);
        let mut later = match exit {
            Some(Exit::Continue) => true,
            Some(Exit::Yield) => onward.yields,
            Some(Exit::Break) => onward.breaks,
            Some(Exit::TailCall(_) | Exit::Return) | None => false,
        };
        for (op, results) in source.walk(region).rev() {
            match *op {
                Op::Call { function, .. } => self.call(
                    function,
                    results.first().copied(),
                    self.purpose.repeats(later, onward),
                ),
                Op::If { .. } => {
                    let mut arm = onward;
                    arm.yields = later;
                    for id in op.regions() {
                        turns |= self.region(id, arm);
                    }
                    later |= turns;
                }
                Op::Loop { body, .. } => {
                    let next = Onward {
                        yields: false,
                        breaks: later,
                        in_loop: true,
                    };
                    self.region(body, next);
                }
                _ => {}
            }
        }
        turns
    }
}
