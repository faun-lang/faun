//! Build a cell in the block of one just given up.
//!
//! A function taking a cell apart and building another, as an insert into a
//! tree does at each node on its way down, gives up one block and asks for
//! another as large. Each cell given up is paired here with the first one
//! built after it that fits its block, on every way there: its block is kept
//! where nothing else held it, and the new cell is written there, where the
//! fields it keeps already lie. Where a branch builds none, the block is
//! given up as the branch is entered.
//!
//! A value is only held once if whoever passes it on hands over its claim.
//! So [`wanted`] says which values are worth owning: those taken apart and
//! rebuilt, and those whose parts are.

use rustc_hash::FxHashMap as HashMap;

use super::{Exit, FunctionId, Op, Program, Range, RegionId, ShapeId, ValueId};

mod map;
pub(in crate::ir) use map::{Map, is_step, maps, tail_loop};

/// Where a cell is given up: a region, and the instruction's place in it.
pub(super) type Site = (RegionId, usize);

pub(super) type Maps = HashMap<FunctionId, Map>;

#[derive(Default)]
pub(super) struct Reuse {
    pub(super) maps: Maps,
    /// The shape of each cell given up whose block is kept.
    pub(super) kept: HashMap<Site, ShapeId>,
    /// The block each of these cells is built in.
    pub(super) built: HashMap<ValueId, Site>,
    /// The blocks given up on entering a region.
    pub(super) unused: HashMap<RegionId, Vec<Site>>,
    /// Where a cell something else holds is copied whole as it is given
    /// up, and a cell built in the copy.
    pub(super) copied: Vec<(Site, BuiltCell)>,
}

/// Whether something holds of a field, by its index.
pub(super) type OfField<'a> = dyn Fn(usize) -> bool + 'a;

/// What a target's layouts say of building a cell in another's block.
pub(super) struct Rules<'a> {
    /// Whether a cell of the second shape can lie in a block of the first.
    pub(super) fits: &'a dyn Fn(ShapeId, ShapeId) -> bool,
    /// Whether to copy a cell of a shape whole and write over the copy,
    /// where the fields a test names are left as they were.
    pub(super) copies: &'a dyn Fn(ShapeId, &OfField<'_>) -> bool,
}

impl Reuse {
    /// Pair the cells `source` gives up with those it builds.
    pub(super) fn of(
        source: &Program,
        rules: &Rules<'_>,
        skipped: &dyn Fn(FunctionId) -> bool,
    ) -> Self {
        let mut reuse = Self::default();
        for (id, function) in source.functions.iter_enumerated() {
            if let Some(body) = function.body()
                && !skipped(id)
            {
                reuse.region(source, body, rules, &mut Shapes::default());
            }
        }
        reuse
    }

    fn region(
        &mut self,
        source: &Program,
        region: RegionId,
        rules: &Rules<'_>,
        shapes: &mut Shapes,
    ) {
        let outside = shapes.read.len();
        for (at, (op, results)) in source.walk(region).enumerate() {
            match *op {
                Op::CellField { cell, index, shape } => {
                    shapes.read.push((cell, shape));
                    shapes.fields.insert(results[0], (cell, index));
                }
                Op::Release { value } => {
                    if let Some(shape) = shapes.of(value) {
                        let given = Given {
                            site: (region, at),
                            cell: value,
                            shape,
                        };
                        self.pair(source, given, rules, shapes);
                    }
                }
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.region(source, then_region, rules, shapes);
                    self.region(source, else_region, rules, shapes);
                }
                Op::Loop { body, .. } => self.region(source, body, rules, shapes),
                _ => {}
            }
        }
        shapes.read.truncate(outside);
    }

    fn pair(&mut self, source: &Program, given: Given, rules: &Rules<'_>, shapes: &Shapes) {
        let Given { site, cell, shape } = given;
        let search = Search {
            source,
            accepts: &|built, at| (rules.fits)(shape, at) && !self.built.contains_key(&built),
        };
        let Some(found) = search.after(site.0, site.1 + 1) else {
            return;
        };
        self.kept.insert(site, shape);
        let copies = |built: &BuiltCell| {
            let fields = source.values(built.fields);
            let left = |at: usize| {
                shapes
                    .fields
                    .get(&fields[at])
                    .is_some_and(|&(of, index)| of == cell && usize::try_from(index) == Ok(at))
            };
            built.shape == shape && (rules.copies)(shape, &left)
        };
        if found.unused.is_empty() && found.built.iter().all(copies) {
            self.copied.push((site, found.built[0]));
        }
        self.built
            .extend(found.built.into_iter().map(|built| (built.cell, site)));
        for region in found.unused {
            self.unused.entry(region).or_default().push(site);
        }
    }
}

/// A cell given up.
#[derive(Clone, Copy)]
struct Given {
    site: Site,
    cell: ValueId,
    shape: ShapeId,
}

/// The shape each cell is known to have: reading a field of one says which
/// constructor made it, wherever the reading has happened.
#[derive(Default)]
struct Shapes {
    read: Vec<(ValueId, ShapeId)>,
    /// The cell each value was read from, and which field it was.
    fields: HashMap<ValueId, (ValueId, u32)>,
}

impl Shapes {
    fn of(&self, cell: ValueId) -> Option<ShapeId> {
        let read = self.read.iter().rev().find(|&&(value, _)| value == cell);
        read.map(|&(_, shape)| shape)
    }
}

/// The cells built in one block, one on each way that builds any, and the
/// regions entered by the other ways.
#[derive(Default)]
struct Found {
    built: Vec<BuiltCell>,
    unused: Vec<RegionId>,
}

#[derive(Clone, Copy)]
pub(super) struct BuiltCell {
    pub(super) cell: ValueId,
    pub(super) tag: u32,
    pub(super) shape: ShapeId,
    fields: Range,
}

impl Found {
    fn add(&mut self, other: Self) {
        self.built.extend(other.built);
        self.unused.extend(other.unused);
    }
}

struct Search<'a> {
    source: &'a Program,
    accepts: &'a dyn Fn(ValueId, ShapeId) -> bool,
}

impl Search<'_> {
    /// The first cells accepted from instruction `from` of `region` on.
    /// A loop can use the block only to build the cell it breaks with.
    fn after(&self, region: RegionId, from: usize) -> Option<Found> {
        let mut found = Found::default();
        for (op, results) in self.source.walk(region).skip(from) {
            if let Some(built) = self.accepted(op, results) {
                found.built.push(built);
                return Some(found);
            }
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    let arms = [then_region, else_region];
                    let within = arms.map(|arm| self.after(arm, 0));
                    if within.iter().all(Option::is_none) {
                        if !arms.iter().all(|&arm| self.leaving(arm, &mut found.unused)) {
                            return None;
                        }
                        continue;
                    }
                    for (arm, within) in arms.into_iter().zip(within) {
                        match within {
                            Some(within) => found.add(within),
                            None => found.unused.push(arm),
                        }
                    }
                    return Some(found);
                }
                Op::Loop { body, .. } if let Some(built) = self.built_at_break(body) => {
                    found.built.extend(built);
                    return Some(found);
                }
                Op::Loop { body, .. } if self.returns(body) => return None,
                _ => {}
            }
        }
        None
    }

    fn accepted(&self, op: &Op, results: &[ValueId]) -> Option<BuiltCell> {
        let Op::Cell { tag, fields, shape } = *op else {
            return None;
        };
        let cell = results[0];
        let accepted = !fields.is_empty() && (self.accepts)(cell, shape);
        accepted.then_some(BuiltCell {
            cell,
            tag,
            shape,
            fields,
        })
    }

    fn built_at_break(&self, body: RegionId) -> Option<Vec<BuiltCell>> {
        if self.source.word().bits() < 32 {
            return None;
        }
        let end = self.source.region(body).terminator?;
        let &[cell] = self.source.values(end.values) else {
            return None;
        };
        if end.exit != Exit::Break || !self.only_rounds_or_yields(body) {
            return None;
        }
        let mut built = Vec::new();
        if self.builds_result(body, cell, &mut built) && !built.is_empty() {
            return Some(built);
        }
        None
    }

    fn only_rounds_or_yields(&self, region: RegionId) -> bool {
        self.source.ops(region).iter().all(|op| match *op {
            Op::Loop { .. } => false,
            Op::If {
                then_region,
                else_region,
                ..
            } => [then_region, else_region].iter().all(|&arm| {
                self.source
                    .region(arm)
                    .terminator
                    .is_some_and(|end| matches!(end.exit, Exit::Continue | Exit::Yield))
                    && self.only_rounds_or_yields(arm)
            }),
            _ => true,
        })
    }

    fn builds_result(&self, region: RegionId, value: ValueId, built: &mut Vec<BuiltCell>) -> bool {
        for (op, results) in self.source.walk(region).rev() {
            let at = results.iter().position(|&result| result == value);
            match (*op, at) {
                (Op::Cell { .. }, Some(_)) if let Some(cell) = self.accepted(op, results) => {
                    built.push(cell);
                    return true;
                }
                (
                    Op::If {
                        then_region,
                        else_region,
                        ..
                    },
                    Some(at),
                ) => {
                    return [then_region, else_region].iter().all(|&arm| {
                        let end = self
                            .source
                            .region(arm)
                            .terminator
                            .expect("checked loop arm");
                        end.exit == Exit::Continue
                            || self.builds_result(arm, self.source.values(end.values)[at], built)
                    });
                }
                (Op::If { .. }, _) | (_, Some(_)) => return false,
                _ => {}
            }
        }
        false
    }

    /// The arms within `arm`, or it, that leave for further than the branch.
    /// False where a loop in it does, which may have been round before.
    fn leaving(&self, arm: RegionId, out: &mut Vec<RegionId>) -> bool {
        let terminator = self.source.region(arm).terminator;
        if terminator.is_none_or(|terminator| terminator.exit != Exit::Yield) {
            out.push(arm);
            return true;
        }
        self.source.ops(arm).iter().all(|op| match *op {
            Op::If {
                then_region,
                else_region,
                ..
            } => self.leaving(then_region, out) && self.leaving(else_region, out),
            Op::Loop { body, .. } => !self.returns(body),
            _ => true,
        })
    }

    /// Whether a loop may leave for further than what follows it.
    fn returns(&self, region: RegionId) -> bool {
        let terminator = self.source.region(region).terminator;
        terminator.is_none_or(|terminator| terminator.exit.is_leaving())
            || self.source.ops(region).iter().any(|op| match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => self.returns(then_region) || self.returns(else_region),
                Op::Loop { body, .. } => self.returns(body),
                _ => false,
            })
    }
}

/// Which cells are worth owning: each taken apart where one like it is then
/// built, each passed on to become one, and each holding one. A function
/// borrowing such a cell would leave its block, and the cells below it,
/// held by its caller, and build copies of them all.
pub(super) fn wanted(source: &Program) -> Vec<bool> {
    let builds = |op: &Op| matches!(op, Op::Cell { fields, .. } if !fields.is_empty());
    if !source.ops.iter().any(builds) {
        return vec![false; source.values_count()];
    }
    let mut wanted = Wanted {
        source,
        last: vec![HashMap::default(); source.regions.len()],
        becomes: vec![Vec::new(); source.values_count()],
        found: vec![false; source.values_count()],
    };
    for function in source.functions() {
        if let Some(body) = function.body() {
            wanted.last_uses(body);
            wanted.flow(body, None);
            wanted.rebuilt_in(body);
        }
    }
    wanted.spread()
}

struct Wanted<'a> {
    source: &'a Program,
    /// The last instruction of each region reading each cell, or the number
    /// of them where the region's exit does. A claim counted reads nothing,
    /// so that this is the same before and after claims are placed.
    last: Vec<HashMap<ValueId, usize>>,
    /// The values each value is passed on from, or is a part of.
    becomes: Vec<Vec<ValueId>>,
    found: Vec<bool>,
}

/// The loop an instruction lies in: its body's parameters and its results.
#[derive(Clone, Copy)]
struct Within<'a> {
    params: &'a [ValueId],
    results: &'a [ValueId],
}

impl<'a> Wanted<'a> {
    fn last_uses(&mut self, region: RegionId) {
        let mut last = HashMap::default();
        let source = self.source;
        let is_cell = |&value: &ValueId| source.class(value).is_cell();
        for (at, (op, _)) in source.walk(region).enumerate() {
            if matches!(op, Op::Claim { .. } | Op::Release { .. }) {
                continue;
            }
            last.extend(source.operands(op).filter(is_cell).map(|cell| (cell, at)));
            for within in regions(op) {
                self.last_uses(within);
                last.extend(self.last[within.index()].keys().map(|&cell| (cell, at)));
            }
        }
        let exit = source.ops(region).len();
        let outgoing = source.outgoing(region).iter().copied();
        last.extend(outgoing.filter(is_cell).map(|cell| (cell, exit)));
        self.last[region.index()] = last;
    }

    /// Note what each value in `region` is passed on from.
    fn flow(&mut self, region: RegionId, within: Option<Within<'a>>) {
        let source = self.source;
        for (op, results) in source.walk(region) {
            match *op {
                Op::CellField { cell, .. } => self.pass(&[cell], results),
                Op::Call { function, args, .. } => {
                    if let Some(body) = source.function(function).body() {
                        let params = source.values(source.region(body).params);
                        self.pass(source.values(args), params);
                    }
                }
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    for arm in [then_region, else_region] {
                        self.flow(arm, within);
                        self.leave(arm, Exit::Yield, results);
                    }
                }
                Op::Loop { initial, body } => {
                    let params = source.values(source.region(body).params);
                    self.pass(source.values(initial), params);
                    self.flow(body, Some(Within { params, results }));
                }
                _ => {}
            }
        }
        if let Some(Within { params, results }) = within {
            self.leave(region, Exit::Continue, params);
            self.leave(region, Exit::Break, results);
        }
    }

    fn leave(&mut self, region: RegionId, exit: Exit, into: &[ValueId]) {
        if let Some(terminator) = self.source.region(region).terminator
            && terminator.exit == exit
        {
            self.pass(self.source.values(terminator.values), into);
        }
    }

    fn pass(&mut self, from: &[ValueId], into: &[ValueId]) {
        for (&from, &into) in from.iter().zip(into) {
            if [from, into]
                .iter()
                .all(|&value| self.source.class(value).is_cell())
            {
                self.becomes[into.index()].push(from);
            }
        }
    }

    /// Note each cell first met in `region`, or a region in it, that is
    /// taken apart where one like it is then built.
    fn rebuilt_in(&mut self, region: RegionId) {
        let source = self.source;
        let params = source.values(source.region(region).params);
        let results = source.walk(region).flat_map(|(_, results)| results);
        for &value in params.iter().chain(results) {
            if source.class(value).is_cell() {
                self.found[value.index()] = self.rebuilt(region, value, None);
            }
        }
        for op in source.ops(region) {
            for within in regions(op) {
                self.rebuilt_in(within);
            }
        }
    }

    fn rebuilt(&self, region: RegionId, cell: ValueId, known: Option<ShapeId>) -> bool {
        let ops = self.source.ops(region);
        let read = ops.iter().find_map(|op| match *op {
            Op::CellField {
                cell: of, shape, ..
            } if of == cell => Some(shape),
            _ => None,
        });
        let shape = read.or(known);
        let built = |from| {
            let accepts = |_, built| Some(built) == shape;
            let search = Search {
                source: self.source,
                accepts: &accepts,
            };
            shape.is_some() && search.after(region, from).is_some()
        };
        match self.last[region.index()].get(&cell) {
            None => built(0),
            Some(&at) => match ops.get(at) {
                Some(op @ Op::If { .. }) => regions(op).any(|arm| self.rebuilt(arm, cell, shape)),
                Some(Op::Loop { .. }) | None => false,
                Some(_) => built(at + 1),
            },
        }
    }

    /// Every cell found, and those it comes from.
    fn spread(mut self) -> Vec<bool> {
        let found = self.found.iter().enumerate().filter(|&(_, &found)| found);
        let mut pending: Vec<_> = found.map(|(at, _)| at).collect();
        while let Some(at) = pending.pop() {
            for from in &self.becomes[at] {
                if !std::mem::replace(&mut self.found[from.index()], true) {
                    pending.push(from.index());
                }
            }
        }
        self.found
    }
}

/// The regions an instruction holds.
pub(super) fn regions(op: &Op) -> impl Iterator<Item = RegionId> + use<> {
    let held = match *op {
        Op::If {
            then_region,
            else_region,
            ..
        } => [Some(then_region), Some(else_region)],
        Op::Loop { body, .. } => [Some(body), None],
        _ => [None, None],
    };
    held.into_iter().flatten()
}
