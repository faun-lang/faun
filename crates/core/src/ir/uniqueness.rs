//! Prove that sequence buffers have no other owners so legalization can omit
//! runtime uniqueness checks.
//!
//! A loop that rewrites its buffer can establish uniqueness on entry and reuse
//! it on each iteration. Only plain elements qualify because replacing them
//! releases no claims.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::ownership;
use super::{Class, Exit, Op, Program, RegionId, ShapeId, ValueId};

#[derive(Default)]
pub(super) struct Unique {
    pub(super) replaced: HashSet<ValueId>,
    /// The carried start and length occupy the two positions after the buffer.
    pub(super) owned: HashMap<RegionId, Vec<(usize, ShapeId)>>,
}

pub(super) fn unique(
    source: &Program,
    owned: &[Vec<bool>],
    plain: &dyn Fn(ShapeId) -> bool,
) -> Unique {
    // Establish uniqueness with the same copy routine as replacement for that
    // layout.
    let replaced: HashSet<ShapeId> = source
        .functions()
        .iter()
        .filter_map(super::Function::body)
        .flat_map(|body| source.walk_within(body))
        .filter_map(|(op, _)| match *op {
            Op::BufferReplace { shape, .. } => Some(shape),
            _ => None,
        })
        .collect();
    let ownable = |shape: ShapeId| plain(shape) && replaced.contains(&shape);
    let mut found = Unique::default();
    let borrows = ownership::Borrows::of(source, owned);
    for function in source.functions() {
        if let Some(body) = function.body() {
            let mut walk = Walk::new(source, owned, &borrows);
            walk.region(
                body,
                RegionContext {
                    within: None,
                    inside: None,
                    path: 0,
                },
            );
            walk.decide(plain, &ownable, &mut found);
        }
    }
    found
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Site {
    position: usize,
    inside: Option<RegionId>,
    path: usize,
}

#[derive(Clone, Copy)]
struct Use {
    site: Site,
    kind: UseKind,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum UseKind {
    Borrow,
    Consume,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Arm {
    Then,
    Else,
}

#[derive(Clone, Copy)]
struct Branch {
    instruction: usize,
    arm: Arm,
}

#[derive(Clone, Copy)]
struct RegionContext {
    within: Option<usize>,
    inside: Option<RegionId>,
    path: usize,
}

#[derive(Clone, Copy)]
enum Def {
    Result(usize, usize),
    Carried(RegionId, usize),
}

type Carried = HashSet<(RegionId, usize)>;

type Fresh = HashMap<ValueId, bool>;

struct Instruction {
    op: Op,
    results: Vec<ValueId>,
    site: Site,
}

struct Transfer {
    values: Vec<ValueId>,
    site: Site,
}

struct Walk<'a> {
    source: &'a Program,
    owned: &'a [Vec<bool>],
    borrows: &'a ownership::Borrows,
    ops: Vec<Instruction>,
    defs: HashMap<ValueId, Def>,
    /// Uses inside a loop cannot move a value defined outside it because later
    /// iterations still need it.
    homes: HashMap<ValueId, Option<RegionId>>,
    uses: HashMap<ValueId, Vec<Use>>,
    paths: Vec<Vec<Branch>>,
    position: usize,
    yields: HashMap<usize, Vec<Transfer>>,
    continues: HashMap<RegionId, Vec<Transfer>>,
    breaks: HashMap<RegionId, Vec<Transfer>>,
    loops: HashMap<RegionId, usize>,
}

impl<'a> Walk<'a> {
    fn new(source: &'a Program, owned: &'a [Vec<bool>], borrows: &'a ownership::Borrows) -> Self {
        Self {
            source,
            owned,
            borrows,
            ops: Vec::new(),
            defs: HashMap::default(),
            homes: HashMap::default(),
            uses: HashMap::default(),
            paths: vec![Vec::new()],
            position: 0,
            yields: HashMap::default(),
            continues: HashMap::default(),
            breaks: HashMap::default(),
            loops: HashMap::default(),
        }
    }

    fn arm(&mut self, path: usize, instruction: usize, arm: Arm) -> usize {
        let mut arms = self.paths[path].clone();
        arms.push(Branch { instruction, arm });
        self.paths.push(arms);
        self.paths.len() - 1
    }

    /// Paths on opposite branches of the same conditional cannot both execute.
    fn exclusive(&self, a: usize, b: usize) -> bool {
        for (x, y) in self.paths[a].iter().zip(&self.paths[b]) {
            if x.instruction != y.instruction {
                return false;
            }
            if x.arm != y.arm {
                return true;
            }
        }
        false
    }

    fn read(&mut self, value: ValueId, site: Site, kind: UseKind) {
        self.uses.entry(value).or_default().push(Use { site, kind });
    }

    fn region(&mut self, region: RegionId, context: RegionContext) {
        let RegionContext { inside, path, .. } = context;
        let ops: Vec<(Op, Vec<ValueId>)> = self
            .source
            .walk(region)
            .map(|(op, results)| (*op, results.to_vec()))
            .collect();
        for (op, results) in ops {
            self.instruction(op, results, inside, path);
        }
        self.position += 1;
        let site = Site {
            position: self.position,
            inside,
            path,
        };
        if let Some(terminator) = self.source.region(region).terminator {
            self.leave(terminator, site, context);
        }
    }

    fn instruction(
        &mut self,
        op: Op,
        results: Vec<ValueId>,
        inside: Option<RegionId>,
        path: usize,
    ) {
        let source = self.source;
        let at = self.ops.len();
        self.position += 1;
        let site = Site {
            position: self.position,
            inside,
            path,
        };
        let mut taken = Vec::new();
        ownership::taken_by(
            source,
            &op,
            &results,
            ownership::Ownership {
                owned: self.owned,
                borrows: self.borrows,
            },
            &mut taken,
        );
        for operand in source.operands(&op) {
            let kind = if taken.contains(&operand) {
                UseKind::Consume
            } else {
                UseKind::Borrow
            };
            self.read(operand, site, kind);
        }
        for (index, &result) in results.iter().enumerate() {
            self.defs.insert(result, Def::Result(at, index));
            self.homes.insert(result, inside);
        }
        self.ops.push(Instruction { op, results, site });
        self.track_operation(op, at, inside, path);
    }

    fn track_operation(&mut self, op: Op, at: usize, inside: Option<RegionId>, path: usize) {
        let source = self.source;
        match op {
            Op::If {
                then_region,
                else_region,
                ..
            } => {
                for (region, arm) in [(then_region, Arm::Then), (else_region, Arm::Else)] {
                    let path = self.arm(path, at, arm);
                    self.region(
                        region,
                        RegionContext {
                            within: Some(at),
                            inside,
                            path,
                        },
                    );
                }
            }
            Op::Loop { body, .. } => {
                self.loops.insert(body, at);
                let params = source.values(source.region(body).params);
                for (index, &param) in params.iter().enumerate() {
                    self.defs.insert(param, Def::Carried(body, index));
                    self.homes.insert(param, Some(body));
                }
                self.region(
                    body,
                    RegionContext {
                        within: None,
                        inside: Some(body),
                        path,
                    },
                );
            }
            _ => {}
        }
    }

    fn leave(
        &mut self,
        terminator: super::Terminator,
        site: Site,
        RegionContext { within, inside, .. }: RegionContext,
    ) {
        let leaving = self.source.values(terminator.values).to_vec();
        for &value in &leaving {
            self.read(value, site, UseKind::Consume);
        }
        let exit = Transfer {
            values: leaving,
            site,
        };
        match terminator.exit {
            Exit::Yield => {
                if let Some(at) = within {
                    self.yields.entry(at).or_default().push(exit);
                }
            }
            Exit::Continue => {
                if let Some(body) = inside {
                    self.continues.entry(body).or_default().push(exit);
                }
            }
            Exit::Break => {
                if let Some(body) = inside {
                    self.breaks.entry(body).or_default().push(exit);
                }
            }
            Exit::Return => {}
        }
    }

    /// A move must occur in the defining loop, with no other claims or later
    /// reads on a compatible path.
    fn moved(&self, value: ValueId, site: Site) -> bool {
        let Some(uses) = self.uses.get(&value) else {
            return false;
        };
        self.homes.get(&value) == Some(&site.inside)
            && uses
                .iter()
                .filter(|reading| reading.site.position == site.position)
                .count()
                == 1
            && uses.iter().all(|reading| {
                reading.site.position == site.position
                    || self.exclusive(reading.site.path, site.path)
                    || (reading.kind == UseKind::Borrow && reading.site.position < site.position)
            })
    }

    /// Cache uniqueness only for one set of assumptions about loop parameters,
    /// so converging paths reuse results safely.
    fn fresh(&self, value: ValueId, carried: &Carried, known: &mut Fresh) -> bool {
        if let Some(&found) = known.get(&value) {
            return found;
        }
        let found = self.is_fresh(value, carried, known);
        known.insert(value, found);
        found
    }

    fn is_fresh(&self, value: ValueId, carried: &Carried, known: &mut Fresh) -> bool {
        match self.defs.get(&value) {
            Some(&Def::Result(at, 0))
                if matches!(
                    self.ops[at].op,
                    Op::BufferReplace { .. }
                        | Op::BufferMove { .. }
                        | Op::BufferPush { .. }
                        | Op::BufferAppend { .. }
                ) =>
            {
                true
            }
            Some(&Def::Result(at, index)) => {
                let exits = match self.ops[at].op {
                    Op::If { .. } => self.yields.get(&at),
                    Op::Loop { body, .. } => self.breaks.get(&body),
                    _ => return false,
                };
                exits.is_some_and(|exits| {
                    exits.iter().all(|Transfer { values, site }| {
                        self.fresh(values[index], carried, known)
                            && self.moved(values[index], *site)
                    })
                })
            }
            Some(&Def::Carried(body, index)) => carried.contains(&(body, index)),
            None => false,
        }
    }

    fn initial(&self, body: RegionId) -> Transfer {
        let Instruction { op, site, .. } = &self.ops[self.loops[&body]];
        let Op::Loop { initial, .. } = *op else {
            unreachable!("a loop's body belongs to a loop");
        };
        Transfer {
            site: *site,
            values: self.source.values(initial).to_vec(),
        }
    }

    fn shape(&self, buffer: ValueId) -> Option<ShapeId> {
        self.ops
            .iter()
            .find_map(|instruction| match instruction.op {
                Op::BufferField {
                    buffer: read,
                    shape,
                    ..
                } if read == buffer => Some(shape),
                Op::BufferReplace { operands, shape }
                    if self.source.values(operands)[0] == buffer =>
                {
                    Some(shape)
                }
                _ => None,
            })
    }

    fn decide(
        &self,
        plain: &dyn Fn(ShapeId) -> bool,
        ownable: &dyn Fn(ShapeId) -> bool,
        found: &mut Unique,
    ) {
        // Start by assuming carried buffers are unique. Remove invalid
        // assumptions until the set stabilizes.
        let shapes = self.candidates(ownable);
        let mut carried: Carried = shapes.keys().copied().collect();
        loop {
            let mut known = Fresh::default();
            let kept: Carried = carried
                .iter()
                .copied()
                .filter(|&(body, index)| self.carries_its_own(body, index, &carried, &mut known))
                .collect();
            if kept == carried {
                break;
            }
            carried = kept;
        }
        let mut known = Fresh::default();
        for &(body, index) in &carried {
            let Transfer {
                site,
                values: initial,
            } = self.initial(body);
            let entered = initial[index];
            if !(self.fresh(entered, &carried, &mut known) && self.moved(entered, site)) {
                found
                    .owned
                    .entry(body)
                    .or_default()
                    .push((index, shapes[&(body, index)]));
            }
        }
        for Instruction { op, results, site } in &self.ops {
            if let Op::BufferReplace { operands, shape } = *op {
                let buffer = self.source.values(operands)[0];
                if plain(shape)
                    && self.fresh(buffer, &carried, &mut known)
                    && self.moved(buffer, *site)
                {
                    found.replaced.insert(results[0]);
                }
            }
        }
    }

    /// The buffer parameter must be followed by its start and length.
    fn candidates(&self, ownable: &dyn Fn(ShapeId) -> bool) -> HashMap<(RegionId, usize), ShapeId> {
        let source = self.source;
        let mut shapes = HashMap::default();
        for &body in self.loops.keys() {
            let params = source.values(source.region(body).params);
            for (index, &param) in params.iter().enumerate() {
                let sequence = params.get(index..index + 3).is_some_and(|run| {
                    source.class(run[0]) == Class::Buffer
                        && run[1..]
                            .iter()
                            .all(|&leaf| source.class(leaf).fits(Class::Word, source.word()))
                });
                if sequence && let Some(shape) = self.shape(param).filter(|&shape| ownable(shape)) {
                    shapes.insert((body, index), shape);
                }
            }
        }
        shapes
    }

    /// A read-only loop cannot benefit from copying its input on entry.
    fn carries_its_own(
        &self,
        body: RegionId,
        index: usize,
        carried: &Carried,
        known: &mut Fresh,
    ) -> bool {
        let param = self.source.values(self.source.region(body).params)[index];
        self.continues.get(&body).is_none_or(|rounds| {
            rounds.iter().all(|Transfer { values, site }| {
                values[index] != param
                    && self.fresh(values[index], carried, known)
                    && self.moved(values[index], *site)
            })
        })
    }
}
