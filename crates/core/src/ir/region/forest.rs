//! A single entry-owned forest. Keep the ordinary claims until legalization
//! has proved the buffer and cell representations agree at every use.

use rustc_hash::FxHashSet as Set;

use super::scratch::Scratch;

use crate::ir::{Class, Exit, FunctionId, Op, Program, RegionId, Returns, TypeId, ValueId};

pub(in crate::ir) struct Forest {
    pub(in crate::ir) cell: TypeId,
    pub(in crate::ir) buffer: TypeId,
    pub(in crate::ir) regional_buffers: bool,
    pub(in crate::ir) scratch: Scratch,
    pub(in crate::ir) builders: Set<FunctionId>,
    pub(in crate::ir) root: ValueId,
    stopping: Set<FunctionId>,
}

struct Start {
    region: RegionId,
    body: RegionId,
    root: ValueId,
}

impl Forest {
    pub(in crate::ir) fn of(program: &Program) -> Option<Self> {
        let entry = program.function(program.entry()).body()?;
        for (region, op, results) in sites(program, entry) {
            let Op::Loop { initial, body } = *op else {
                continue;
            };
            for &root in results {
                let Class::Buffer(buffer) = program.class(root) else {
                    continue;
                };
                if !fresh_accumulator(program, region, buffer, program.values(initial)) {
                    continue;
                }
                let start = Start { region, body, root };
                if let Some(forest) = Self::prove(program, entry, buffer, &start) {
                    return Some(forest);
                }
            }
        }
        None
    }

    pub(in crate::ir) fn releases(&self, p: &Program, body: RegionId) -> Vec<usize> {
        sites(p, body)
            .filter_map(|(region, op, _)| {
                matches!(*op, Op::Release { value } if value == self.root).then_some(region.index())
            })
            .collect()
    }

    fn prove(program: &Program, entry: RegionId, buffer: TypeId, start: &Start) -> Option<Self> {
        let cell = element(program, start.body, buffer)?;
        let builders = builders(program, cell, buffer)?;
        let regional_buffers = only_append(program, buffer, cell);
        let mut forest = Self {
            cell,
            buffer,
            regional_buffers,
            scratch: Scratch::default(),
            builders,
            root: start.root,
            stopping: stopping_calls(program),
        };
        forest.check_types(program)?;
        forest.check_functions(program)?;
        forest.check_construction_calls(program, start)?;
        if !forest.check_owner(program, entry, start) {
            return None;
        }
        if forest.regional_buffers {
            forest.scratch = Scratch::of(program, &forest.builders);
        }
        Some(forest)
    }

    fn check_construction_calls(&self, program: &Program, start: &Start) -> Option<()> {
        let no_exit = regions(program, start.body).all(|region| {
            !program
                .region(region)
                .terminator
                .is_some_and(|term| term.exit.is_leaving())
        });
        (no_exit && calls(program, start.body).all(|function| !self.stopping.contains(&function)))
            .then_some(())
    }

    fn check_types(&self, program: &Program) -> Option<()> {
        let own = [self.cell, self.buffer];
        for ty in program.type_ids() {
            if program
                .type_(ty)
                .members
                .iter()
                .any(|member| own.contains(member))
            {
                return None;
            }
        }
        Some(())
    }

    pub(in crate::ir) fn holds(&self, class: Class) -> bool {
        class == Class::Cell(self.cell) || class == Class::Buffer(self.buffer)
    }

    fn touches(&self, program: &Program, op: &Op, results: &[ValueId]) -> bool {
        results
            .iter()
            .copied()
            .chain(program.operands(op))
            .any(|value| self.holds(program.class(value)))
    }

    fn check_functions(&self, program: &Program) -> Option<()> {
        for (id, function) in program.functions.iter_enumerated() {
            let Some(body) = function.body() else {
                continue;
            };
            let builds = self.builders.contains(&id);
            for region in regions(program, body) {
                self.check_transfer(program, region, builds)?;
                if !program
                    .walk(region)
                    .all(|(op, results)| self.accepts(program, op, results))
                {
                    return None;
                }
            }
        }
        Some(())
    }

    fn check_transfer(&self, program: &Program, region: RegionId, builds: bool) -> Option<()> {
        let Some(term) = program.region(region).terminator else {
            return Some(());
        };
        match term.exit {
            Exit::Return if !builds => (!program
                .values(term.values)
                .iter()
                .any(|&v| self.holds(program.class(v))))
            .then_some(()),
            Exit::TailCall(target) => (!self.builders.contains(&target)
                && !program
                    .values(term.values)
                    .iter()
                    .any(|&v| self.holds(program.class(v))))
            .then_some(()),
            _ => Some(()),
        }
    }

    fn accepts(&self, p: &Program, op: &Op, results: &[ValueId]) -> bool {
        if !self.touches(p, op, results) {
            return true;
        }
        match *op {
            Op::Cell { fields, .. } => {
                p.class(results[0]) == Class::Cell(self.cell)
                    && p.values(fields).iter().all(|&v| {
                        matches!(
                            p.class(v),
                            Class::Word
                                | Class::Bounded(_)
                                | Class::Natural
                                | Class::Buffer(_)
                                | Class::Cell(_)
                        )
                    })
            }
            Op::BufferAppend { operands, .. } | Op::BufferPush { operands, .. } => {
                let [buffer, _, _, value] = p.values(operands) else {
                    return false;
                };
                p.class(*buffer) == Class::Buffer(self.buffer)
                    && p.class(*value) == Class::Cell(self.cell)
            }
            Op::Call { function, .. } => program_call(p, function),
            Op::CellField { cell, .. } | Op::CellTag { cell } => {
                p.class(cell) == Class::Cell(self.cell)
            }
            Op::BufferField { buffer, .. } => p.class(buffer) == Class::Buffer(self.buffer),
            Op::BufferEmpty { .. }
            | Op::Known(_)
            | Op::If { .. }
            | Op::Loop { .. }
            | Op::Claim { .. }
            | Op::Release { .. } => true,
            _ => false,
        }
    }

    fn check_owner(&self, p: &Program, entry: RegionId, start: &Start) -> bool {
        let inside: Set<_> = regions(p, start.region).collect();
        let building: Set<_> = regions(p, start.body).collect();
        for (region, op, results) in sites(p, entry) {
            if let Op::Call { function, .. } = *op
                && self.builders.contains(&function)
                && !building.contains(&region)
            {
                return false;
            }
            if self.touches(p, op, results)
                && (!inside.contains(&region)
                    || (Self::builds_member(p, *op) && !building.contains(&region)))
            {
                return false;
            }
        }
        let mut ops = p.walk(start.region);
        for (op, results) in ops
            .by_ref()
            .take_while(|(_, results)| !results.contains(&start.root))
        {
            if self.children_touch(p, *op)
                || (self.touches(p, op, results)
                    && !matches!(op, Op::BufferEmpty { .. } | Op::Known(_)))
            {
                return false;
            }
        }
        self.ends(p, start.region, ops, State::Live) == Some(State::Done)
    }

    fn builds_member(p: &Program, op: Op) -> bool {
        match op {
            Op::Cell { fields, .. } => !p.values(fields).is_empty(),
            Op::BufferAppend { .. } | Op::BufferPush { .. } => true,
            _ => false,
        }
    }

    fn children_touch(&self, p: &Program, op: Op) -> bool {
        let touches = |region| sites(p, region).any(|(_, op, values)| self.touches(p, op, values));
        match op {
            Op::If {
                then_region,
                else_region,
                ..
            } => touches(then_region) || touches(else_region),
            Op::Loop { body, .. } => touches(body),
            _ => false,
        }
    }

    fn ends<'a>(
        &self,
        p: &'a Program,
        region: RegionId,
        ops: impl Iterator<Item = (&'a Op, &'a [ValueId])>,
        mut state: State,
    ) -> Option<State> {
        for (op, results) in ops {
            if state != State::Live && self.touches(p, op, results) {
                return None;
            }
            state = self.next(p, *op, state)?;
        }
        let terminator = p.region(region).terminator;
        if state != State::Live
            && terminator.is_some_and(|term| {
                p.values(term.values)
                    .iter()
                    .any(|&v| self.holds(p.class(v)))
            })
        {
            return None;
        }
        match terminator.map(|term| term.exit) {
            None | Some(Exit::Return | Exit::TailCall(_)) if state == State::Live => None,
            None | Some(Exit::Return) => Some(State::Done),
            _ => Some(state),
        }
    }

    fn next(&self, p: &Program, op: Op, state: State) -> Option<State> {
        match op {
            Op::Release { value } if value == self.root => Some(State::Closed),
            Op::Claim { value } if value == self.root => None,
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                let then = self.ends(p, then_region, p.walk(then_region), state)?;
                let otherwise = self.ends(p, else_region, p.walk(else_region), state)?;
                match (then, otherwise) {
                    (State::Done, other) | (other, State::Done) => Some(other),
                    (left, right) => (left == right).then_some(left),
                }
            }
            Op::Loop { body, .. } => {
                (self.ends(p, body, p.walk(body), state)? == state).then_some(state)
            }
            Op::Call { function, .. } if p.function(function).returns == Returns::Never => {
                (state != State::Live).then_some(State::Done)
            }
            Op::Call { function, .. }
                if state == State::Live && self.stopping.contains(&function) =>
            {
                None
            }
            _ => Some(state),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Live,
    Closed,
    Done,
}

fn program_call(p: &Program, function: FunctionId) -> bool {
    p.function(function).body().is_some()
}

fn only_append(p: &Program, buffer: TypeId, cell: TypeId) -> bool {
    let ops = || {
        p.functions()
            .iter()
            .filter_map(crate::ir::Function::body)
            .flat_map(|body| p.walk_within(body))
    };
    let class = Class::Buffer(buffer);
    let empty: Set<_> = ops()
        .filter_map(|(op, results)| {
            let value = *results.first()?;
            (p.class(value) == class && is_empty(p, *op)).then_some(value)
        })
        .collect();
    ops().all(|(op, results)| match *op {
        Op::BufferPush { operands, .. } => {
            let at = p.values(operands)[0];
            p.class(at) != class || empty.contains(&at)
        }
        Op::Known(id) if p.class(results[0]) == Class::Cell(cell) => p
            .shaped(p.known(id).shape)
            .iter()
            .all(|class| !class.is_object()),
        Op::Known(_) if p.class(results[0]) == class => empty.contains(&results[0]),
        Op::BufferField { buffer, shape, .. } if p.class(buffer) == class => {
            matches!(p.shaped(shape), [Class::Cell(_)])
        }
        _ => true,
    })
}

fn is_empty(p: &Program, op: Op) -> bool {
    match op {
        Op::BufferEmpty { .. } => true,
        Op::Known(id) => p.known(id).leaves.is_empty(),
        _ => false,
    }
}

fn fresh_accumulator(p: &Program, region: RegionId, buffer: TypeId, initial: &[ValueId]) -> bool {
    let mut buffers = initial
        .iter()
        .filter(|&&value| p.class(value) == Class::Buffer(buffer));
    let Some(first) = buffers.next() else {
        return false;
    };
    buffers.next().is_none()
        && p.walk(region)
            .any(|(op, results)| results == [*first] && is_empty(p, *op))
}

fn element(p: &Program, body: RegionId, buffer: TypeId) -> Option<TypeId> {
    let mut candidates = p.every(body).filter_map(|op| {
        let Op::BufferAppend { operands, .. } = *op else {
            return None;
        };
        let [root, _, _, cell] = p.values(operands) else {
            return None;
        };
        let Class::Cell(cell) = p.class(*cell) else {
            return None;
        };
        (p.class(*root) == Class::Buffer(buffer)).then_some(cell)
    });
    let first = candidates.next()?;
    candidates.all(|cell| cell == first).then_some(first)
}

fn builders(p: &Program, cell: TypeId, buffer: TypeId) -> Option<Set<FunctionId>> {
    let mut callers = vec![Vec::new(); p.functions.len()];
    let mut work = Vec::new();
    let mut nested = false;
    for (id, function) in p.functions.iter_enumerated() {
        let Some(body) = function.body() else {
            continue;
        };
        for (_, op, results) in sites(p, body) {
            if let Op::Call { function, .. } = *op {
                callers[function.index()].push(id);
            }
            if let Op::Cell { fields, .. } = *op
                && p.class(results[0]) == Class::Cell(cell)
                && !p.values(fields).is_empty()
            {
                nested |= p
                    .values(fields)
                    .iter()
                    .any(|&v| p.class(v) == Class::Buffer(buffer));
                work.push(id);
            }
        }
    }
    if !nested {
        return None;
    }
    let mut group = Set::default();
    while let Some(id) = work.pop() {
        if id != p.entry() && group.insert(id) {
            work.extend(&callers[id.index()]);
        }
    }
    Some(group)
}

fn calls(p: &Program, body: RegionId) -> impl Iterator<Item = FunctionId> {
    regions(p, body).flat_map(move |region| {
        let tail = p
            .region(region)
            .terminator
            .and_then(|term| match term.exit {
                Exit::TailCall(function) => Some(function),
                _ => None,
            });
        p.ops(region)
            .iter()
            .filter_map(|op| match *op {
                Op::Call { function, .. } => Some(function),
                _ => None,
            })
            .chain(tail)
    })
}

fn stopping_calls(p: &Program) -> Set<FunctionId> {
    let mut callers = vec![Vec::new(); p.functions.len()];
    let mut work = Vec::new();
    for (id, function) in p.functions.iter_enumerated() {
        if function.returns == Returns::Never {
            work.push(id);
        }
        if let Some(body) = function.body() {
            for called in calls(p, body) {
                callers[called.index()].push(id);
            }
        }
    }
    let mut stopping = Set::default();
    while let Some(id) = work.pop() {
        if stopping.insert(id) {
            work.extend(&callers[id.index()]);
        }
    }
    stopping
}

pub(super) fn regions(p: &Program, entry: RegionId) -> impl Iterator<Item = RegionId> {
    let mut regions = vec![entry];
    std::iter::from_fn(move || {
        let region = regions.pop()?;
        for op in p.ops(region) {
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => regions.extend([else_region, then_region]),
                Op::Loop { body, .. } => regions.push(body),
                _ => {}
            }
        }
        Some(region)
    })
}

pub(super) fn sites(
    p: &Program,
    entry: RegionId,
) -> impl Iterator<Item = (RegionId, &Op, &[ValueId])> {
    regions(p, entry).flat_map(move |region| {
        p.walk(region)
            .map(move |(op, results)| (region, op, results))
    })
}
