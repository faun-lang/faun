//! What a program's effects and answers read.
//!
//! An instruction is needed where it acts on the world or something needed
//! reads its result. A value passed on, to a call, round a loop or out of a
//! branch, is read only where what it becomes there is read, so a count
//! that only makes its own next value is not. Marking starts from the
//! effects and follows each value to what wrote it once, however many
//! functions and loops it goes through.

use super::contract::Effects;
use super::{Class, DataId, Exit, FunctionId, Op, Program, Range, RegionId, Terminator, ValueId};

/// What of a program is needed. A loop whose results nothing reads is not,
/// unless something in it is: an effect, or [`Op::MayNotEnd`].
pub(super) struct Live {
    values: Vec<bool>,
    /// By the position of the instruction.
    needed: Vec<bool>,
    returned: Vec<Vec<bool>>,
    globals: Vec<bool>,
    places: Vec<Option<Place>>,
}

/// Where a region is.
#[derive(Clone, Copy)]
struct Place {
    function: FunctionId,
    /// The branch or loop holding it, which is not its function's body.
    holder: Option<usize>,
    /// The body of the loop its `break` and `continue` are of.
    looping: Option<RegionId>,
}

impl Live {
    pub(super) fn of(source: &Program) -> Self {
        let mut marking = Marking::over(source);
        marking.effects();
        while let Some(found) = marking.pending.pop() {
            marking.follow(found);
        }
        marking.live
    }

    pub(super) fn is_read(&self, value: ValueId) -> bool {
        self.values[value.index()]
    }

    /// Whether the instruction at `at` stays.
    pub(super) fn needs(&self, at: usize) -> bool {
        self.needed[at]
    }

    pub(super) fn reaches(&self, region: RegionId) -> bool {
        self.places[region.index()]
            .is_some_and(|place| place.holder.is_none_or(|holder| self.needed[holder]))
    }

    /// Which of the values `function` returns some call reads.
    pub(super) fn returned(&self, function: FunctionId) -> &[bool] {
        &self.returned[function.index()]
    }

    /// Which of the values `region` leaves with are read where they go.
    pub(super) fn carried(&self, source: &Program, region: RegionId, exit: Exit) -> Vec<bool> {
        let Place {
            function,
            holder,
            looping,
        } = self.places[region.index()].expect("a region reached");
        let results = |holder: usize| self.read_of(source.values(source.results[holder]));
        match exit {
            Exit::Return => self.returned(function).to_vec(),
            Exit::Yield => results(holder.expect("a branch holds a region that yields")),
            Exit::Break => {
                let body = looping.expect("a loop around a break");
                results(self.holder(body).expect("a loop holds its body"))
            }
            Exit::Continue => self.taken(source, looping.expect("a loop around a continue")),
            Exit::TailCall(callee) => self.passed(source, callee),
        }
    }

    /// Which of the parameters of `body`, a function's or a loop's, are read.
    pub(super) fn taken(&self, source: &Program, body: RegionId) -> Vec<bool> {
        self.read_of(source.values(source.region(body).params))
    }

    /// Which arguments `callee` takes.
    pub(super) fn passed(&self, source: &Program, callee: FunctionId) -> Vec<bool> {
        let callee = source.function(callee);
        callee.body().map_or_else(
            || vec![true; callee.params.len()],
            |body| self.taken(source, body),
        )
    }

    pub(super) fn read_of(&self, values: &[ValueId]) -> Vec<bool> {
        values.iter().map(|&value| self.is_read(value)).collect()
    }

    fn holder(&self, region: RegionId) -> Option<usize> {
        self.places[region.index()]?.holder
    }
}

/// Something found needed whose own reads are still to be marked.
enum Found {
    Value(ValueId),
    Instruction(usize),
    Returned(FunctionId, usize),
}

/// What wrote a value.
#[derive(Clone, Copy)]
enum Writer {
    Unknown,
    Instruction(usize),
    /// It is a parameter of this function's or loop's body.
    Region(RegionId),
}

/// Where a function is entered.
#[derive(Clone, Copy)]
enum Caller {
    Call(usize),
    Tail(RegionId),
}

struct Marking<'a> {
    source: &'a Program,
    live: Live,
    pending: Vec<Found>,
    writers: Vec<Writer>,
    /// The region holding each instruction.
    homes: Vec<RegionId>,
    /// The regions leaving each loop or function, by its body.
    exits: Vec<Vec<RegionId>>,
    callers: Vec<Vec<Caller>>,
    /// The direct stores to each global, which only a read of it needs.
    stores: Vec<Vec<usize>>,
}

impl<'a> Marking<'a> {
    fn over(source: &'a Program) -> Self {
        let mut marking = Self {
            source,
            live: Live {
                values: vec![false; source.values_count()],
                needed: vec![false; source.ops.len()],
                returned: (source.functions.iter())
                    .map(|function| vec![false; function.returns.classes().len()])
                    .collect(),
                globals: vec![false; source.spans.len()],
                places: vec![None; source.regions.len()],
            },
            pending: Vec::new(),
            writers: vec![Writer::Unknown; source.values_count()],
            homes: vec![RegionId::at(0); source.ops.len()],
            exits: vec![Vec::new(); source.regions.len()],
            callers: vec![Vec::new(); source.functions.len()],
            stores: vec![Vec::new(); source.spans.len()],
        };
        for (function, declared) in source.functions.iter_enumerated() {
            if let Some(body) = declared.body() {
                let place = Place {
                    function,
                    holder: None,
                    looping: None,
                };
                marking.region(body, body, place);
            }
        }
        marking
    }

    /// Note where everything in `region` is, which returns from `root`.
    fn region(&mut self, root: RegionId, region: RegionId, place: Place) {
        let source = self.source;
        self.live.places[region.index()] = Some(place);
        for param in source.values(source.region(region).params) {
            self.writers[param.index()] = Writer::Region(region);
        }
        for at in source.region(region).ops.range() {
            self.homes[at] = region;
            for result in source.values(source.results[at]) {
                self.writers[result.index()] = Writer::Instruction(at);
            }
            let within = Place {
                holder: Some(at),
                ..place
            };
            match source.ops[at] {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.region(root, then_region, within);
                    self.region(root, else_region, within);
                }
                Op::Loop { body, .. } => {
                    let looping = Some(body);
                    self.region(root, body, Place { looping, ..within });
                }
                Op::Call { function, .. } => {
                    self.callers[function.index()].push(Caller::Call(at));
                }
                _ => {}
            }
        }
        match source.region(region).terminator.map(|end| end.exit) {
            Some(Exit::Yield) | None => {}
            Some(Exit::Break | Exit::Continue) => {
                let body = place.looping.expect("a loop around its exits");
                self.exits[body.index()].push(region);
            }
            Some(Exit::Return) => self.exits[root.index()].push(region),
            Some(Exit::TailCall(function)) => {
                self.exits[root.index()].push(region);
                self.callers[function.index()].push(Caller::Tail(region));
            }
        }
    }

    /// Mark what can be observed, whoever reads the results.
    fn effects(&mut self) {
        let source = self.source;
        for (id, function) in source.functions.iter_enumerated() {
            let body = function.body();
            if id == source.entry() || body.is_none() {
                for at in 0..function.returns.classes().len() {
                    self.returned(id, at);
                }
            }
            if let Some(body) = body
                && !source.is_reshapable(id)
            {
                self.read_all(source.region(body).params);
            }
        }
        for region in source.regions.ids() {
            if self.live.places[region.index()].is_none() {
                continue;
            }
            for at in source.region(region).ops.range() {
                match source.ops[at] {
                    Op::Store { address, .. } => match self.global(address) {
                        Some(data) => self.stores[data.index()].push(at),
                        None => self.need(at),
                    },
                    Op::Call { function, .. }
                        if source.function(function).contract.effects != Effects::Inert =>
                    {
                        self.need(at);
                    }
                    Op::MayNotEnd | Op::Keep { .. } | Op::Claim { .. } | Op::Release { .. } => {
                        self.need(at);
                    }
                    Op::Block { block, .. } if block.writes() => self.need(at),
                    // One that never breaks has no results to be needed by.
                    Op::Loop { body, .. } if !self.breaks(body) => self.need(at),
                    _ => {}
                }
            }
            match source.region(region).terminator {
                Some(Terminator {
                    exit: Exit::Yield | Exit::Break | Exit::Continue,
                    ..
                }) => {}
                Some(Terminator {
                    exit: Exit::TailCall(function),
                    values,
                }) => {
                    self.need_around(region);
                    if source.function(function).body().is_none() {
                        self.read_all(values);
                    }
                }
                Some(Terminator {
                    exit: Exit::Return, ..
                })
                | None => self.need_around(region),
            }
        }
    }

    fn breaks(&self, body: RegionId) -> bool {
        let leaves = |&region: &RegionId| self.leaves(region, Exit::Break).is_some();
        self.exits[body.index()].iter().any(leaves)
    }

    /// What `region` carries out, where it leaves by `exit`.
    fn leaves(&self, region: RegionId, exit: Exit) -> Option<&'a [ValueId]> {
        let end = self.source.region(region).terminator?;
        (end.exit == exit).then(|| self.source.values(end.values))
    }

    /// The global `address` is of, written there and nowhere worked out.
    fn global(&self, address: ValueId) -> Option<DataId> {
        match self.writers[address.index()] {
            Writer::Instruction(at) => match self.source.ops[at] {
                Op::AddressOf(data) => Some(data),
                _ => None,
            },
            _ => None,
        }
    }

    fn mark(&mut self, value: ValueId) {
        if !std::mem::replace(&mut self.live.values[value.index()], true) {
            self.pending.push(Found::Value(value));
        }
    }

    /// Mark `value` and, where it is a global's address, what is stored
    /// there: the address may be read through.
    fn read(&mut self, value: ValueId) {
        self.mark(value);
        if let Some(data) = self.global(value)
            && !std::mem::replace(&mut self.live.globals[data.index()], true)
        {
            for at in std::mem::take(&mut self.stores[data.index()]) {
                self.need(at);
            }
        }
    }

    fn read_all(&mut self, values: Range) {
        for &value in self.source.values(values) {
            self.read(value);
        }
    }

    fn need(&mut self, at: usize) {
        if !std::mem::replace(&mut self.live.needed[at], true) {
            self.pending.push(Found::Instruction(at));
        }
    }

    /// Need the branch or loop holding `region`.
    fn need_around(&mut self, region: RegionId) {
        if let Some(holder) = self.live.holder(region) {
            self.need(holder);
        }
    }

    fn returned(&mut self, function: FunctionId, at: usize) {
        // One that never returns, though called to end another, has no
        // results.
        if let Some(returned) = self.live.returned[function.index()].get_mut(at)
            && !std::mem::replace(returned, true)
        {
            self.pending.push(Found::Returned(function, at));
        }
    }

    fn follow(&mut self, found: Found) {
        match found {
            Found::Value(value) => match self.writers[value.index()] {
                Writer::Unknown => {}
                Writer::Instruction(at) => {
                    self.need(at);
                    self.result(at, value);
                }
                Writer::Region(body) => self.parameter(body, value),
            },
            Found::Instruction(at) => self.instruction(at),
            Found::Returned(function, at) => self.answer(function, at),
        }
    }

    /// Mark what `value`, a result of the instruction at `at`, comes from.
    fn result(&mut self, at: usize, value: ValueId) {
        let source = self.source;
        let place = position(source.values(source.results[at]), value);
        match source.ops[at] {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                for arm in [then_region, else_region] {
                    if let Some(values) = self.leaves(arm, Exit::Yield) {
                        self.read(values[place]);
                    }
                }
            }
            Op::Loop { body, .. } => self.leaving(body, Exit::Break, place),
            Op::Call { function, .. } => self.returned(function, place),
            _ => {}
        }
    }

    /// Mark the value at `place` in each `exit` of the loop of `body`.
    fn leaving(&mut self, body: RegionId, exit: Exit, place: usize) {
        for at in 0..self.exits[body.index()].len() {
            if let Some(values) = self.leaves(self.exits[body.index()][at], exit) {
                self.read(values[place]);
            }
        }
    }

    /// Mark what `value`, a parameter of `body`, is passed.
    fn parameter(&mut self, body: RegionId, value: ValueId) {
        let source = self.source;
        let params = source.values(source.region(body).params);
        let place = position(params, value);
        // Later tiers find a list by its start and length after its buffer.
        if matches!(source.class(value), Class::Buffer(_)) {
            for &part in params.iter().skip(place + 1).take(2) {
                self.read(part);
            }
        }
        let Place {
            function, holder, ..
        } = self.live.places[body.index()].expect("a parameter's region");
        if let Some(holder) = holder {
            let Op::Loop { initial, .. } = source.ops[holder] else {
                unreachable!("only a loop's body takes parameters");
            };
            self.read(source.values(initial)[place]);
            self.leaving(body, Exit::Continue, place);
            return;
        }
        for at in 0..self.callers[function.index()].len() {
            let args = match self.callers[function.index()][at] {
                Caller::Call(at) if !self.live.needs(at) => continue,
                Caller::Call(at) => match source.ops[at] {
                    Op::Call { args, .. } => source.values(args),
                    _ => unreachable!("a call calls"),
                },
                Caller::Tail(region) => source.outgoing(region),
            };
            self.read(args[place]);
        }
    }

    /// Mark what the instruction at `at` reads, whichever result is read.
    fn instruction(&mut self, at: usize) {
        let source = self.source;
        self.need_around(self.homes[at]);
        match source.ops[at] {
            Op::If { condition, .. } => self.read(condition),
            Op::Loop { body, .. } => {
                for at in 0..self.exits[body.index()].len() {
                    self.need_around(self.exits[body.index()][at]);
                }
            }
            Op::Call { function, args, .. } => {
                let passed = self.live.passed(source, function);
                for (&arg, passed) in source.values(args).iter().zip(passed) {
                    if passed {
                        self.read(arg);
                    }
                }
            }
            Op::Store { address, value, .. } => {
                // A direct store needs its address but does not read there.
                self.mark(address);
                if self.global(address).is_none() {
                    self.read(address);
                }
                self.read(value);
            }
            op => {
                for value in source.operands(&op) {
                    self.read(value);
                }
            }
        }
    }

    /// Mark what `function` returns at `at`. A function and one it leaves by
    /// a tail call answer as one, so they keep the same results.
    fn answer(&mut self, function: FunctionId, at: usize) {
        let source = self.source;
        for caller in 0..self.callers[function.index()].len() {
            if let Caller::Tail(region) = self.callers[function.index()][caller] {
                let place = self.live.places[region.index()].expect("a region of a function");
                self.returned(place.function, at);
            }
        }
        let Some(body) = source.function(function).body() else {
            return;
        };
        for exit in 0..self.exits[body.index()].len() {
            let Some(end) = source.region(self.exits[body.index()][exit]).terminator else {
                continue;
            };
            match end.exit {
                Exit::Return => self.read(source.values(end.values)[at]),
                Exit::TailCall(callee) => self.returned(callee, at),
                Exit::Yield | Exit::Break | Exit::Continue => {}
            }
        }
    }
}

fn position(values: &[ValueId], value: ValueId) -> usize {
    values
        .iter()
        .position(|&held| held == value)
        .expect("a value where it is written")
}
