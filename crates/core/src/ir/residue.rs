//! Counts what the passes leave in a program that a reader, and sometimes a
//! target, would rather not find: values nothing reads, conversions that
//! change nothing, work written twice.
//!
//! Enter through [`Residue::of`]. Nothing here changes a program. The counts
//! are a diagnostic to run between passes, and a regression check where a
//! count is pinned.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::{
    Binary, Class, DataId, Direction, Exit, Function, Op, Program, RegionId, Relation, ValueId,
};

/// How many of each kind of leftover a program contains.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Residue {
    pub instructions: usize,
    pub regions: usize,
    pub conversions: usize,
    /// A conversion to the class its operand already has.
    pub identity_conversions: usize,
    /// A conversion between two ranges of one width, which no target encodes.
    pub restated_ranges: usize,
    /// A conversion back to the class of a value whose conversion kept
    /// every bit.
    pub undone_conversions: usize,
    /// A conversion of such a conversion to a third class, which one
    /// conversion would replace.
    pub chained_conversions: usize,
    /// A conversion of a constant, where the constant could have the class.
    pub converted_constants: usize,
    /// An instruction without effects whose results nothing reads.
    pub unused_values: usize,
    /// A constant a region already has at the same class.
    pub repeated_constants: usize,
    /// A scalar calculation a region already has, operands and class alike.
    pub repeated_calculations: usize,
    /// A constant outside the range its class states.
    pub placeholders: usize,
    pub empty_regions: usize,
    /// An `if` with two empty arms that return the same values.
    pub idle_branches: usize,
    /// A region that is one call, `if` or loop, returning what that returns.
    pub wrapping_regions: usize,
    /// A function that passes its own parameters to one call and returns
    /// that call's results.
    pub forwarding_functions: usize,
    /// A loop parameter that every `continue` passes back unchanged.
    pub carried_parameters: usize,
    /// A carried parameter that nothing else reads.
    pub unread_carried_parameters: usize,
    /// A region no function reaches.
    pub unreached_regions: usize,
}

impl Residue {
    /// The kinds a cleaned program has none of, by name.
    pub const NAMES: [&str; 19] = [
        "instructions",
        "regions",
        "conversions",
        "identity-conversions",
        "restated-ranges",
        "undone-conversions",
        "chained-conversions",
        "converted-constants",
        "unused-values",
        "repeated-constants",
        "repeated-calculations",
        "placeholders",
        "empty-regions",
        "idle-branches",
        "wrapping-regions",
        "forwarding-functions",
        "carried-parameters",
        "unread-carried-parameters",
        "unreached-regions",
    ];

    /// Each count, in the order of [`Self::NAMES`].
    #[must_use]
    pub const fn counts(&self) -> [usize; 19] {
        [
            self.instructions,
            self.regions,
            self.conversions,
            self.identity_conversions,
            self.restated_ranges,
            self.undone_conversions,
            self.chained_conversions,
            self.converted_constants,
            self.unused_values,
            self.repeated_constants,
            self.repeated_calculations,
            self.placeholders,
            self.empty_regions,
            self.idle_branches,
            self.wrapping_regions,
            self.forwarding_functions,
            self.carried_parameters,
            self.unread_carried_parameters,
            self.unreached_regions,
        ]
    }

    /// Count what every function body of `program` contains.
    ///
    /// # Panics
    /// If the program is not valid.
    #[must_use]
    pub fn of(program: &Program) -> Self {
        let mut count = Count {
            program,
            residue: Self::default(),
            wrote: vec![None; program.values_count()],
            read: vec![false; program.values_count()],
            uses: program.use_counts(),
        };
        for function in program.functions() {
            if let Some(body) = function.body() {
                count.definitions(body);
            }
        }
        for function in program.functions() {
            if let Some(body) = function.body() {
                count.function(function, body);
            }
        }
        count.residue.unreached_regions = program.regions.len() - count.residue.regions;
        count.residue
    }
}

struct Count<'a> {
    program: &'a Program,
    residue: Residue,
    wrote: Vec<Option<Op>>,
    read: Vec<bool>,
    uses: Vec<usize>,
}

/// The results an enclosing `if` and an enclosing loop give their exits.
#[derive(Clone, Copy, Default)]
struct Enclosing<'a> {
    yields: &'a [ValueId],
    breaks: &'a [ValueId],
}

/// A scalar calculation without its operands.
#[derive(PartialEq, Eq, Hash)]
enum Kind {
    Address(DataId),
    Binary(Binary),
    Compare(Relation),
    Convert,
    Shift(Direction, u16),
    Float(barb::float::Float),
    Count(barb::BitCount),
}

/// What a region has written so far.
#[derive(Default)]
struct Written {
    constants: HashMap<(Class, u64), ValueId>,
    /// The first constant equal to a later one.
    same: HashMap<ValueId, ValueId>,
    calculations: HashSet<Calculation>,
}

#[derive(PartialEq, Eq, Hash)]
struct Calculation {
    kind: Kind,
    operands: Vec<ValueId>,
    class: Class,
}

impl Count<'_> {
    fn definitions(&mut self, region: RegionId) {
        for (op, results) in self.program.walk_within(region) {
            for result in results {
                self.wrote[result.index()] = Some(*op);
            }
        }
    }

    fn function(&mut self, function: &Function, body: RegionId) {
        let program = self.program;
        self.reads(body, Enclosing::default());
        self.region(body);
        let params = program.values(program.region(body).params);
        if let [Op::Call { args, .. }] = *program.ops(body)
            && program.values(args) == params
            && function.params.len() == params.len()
            && self.wraps(body)
        {
            self.residue.forwarding_functions += 1;
        }
    }

    /// Marks what is read, last instruction first, so that every read of a
    /// value is seen before the instruction that wrote it.
    fn reads(&mut self, region: RegionId, enclosing: Enclosing<'_>) {
        let program = self.program;
        self.leaves(region, enclosing);
        for (op, results) in program.walk(region).rev() {
            if !has_effects(program, op) && !results.iter().any(|value| self.read[value.index()]) {
                self.residue.unused_values += 1;
                continue;
            }
            for value in program.operands(op) {
                self.read[value.index()] = true;
            }
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    let arms = Enclosing {
                        yields: results,
                        ..enclosing
                    };
                    self.reads(then_region, arms);
                    self.reads(else_region, arms);
                }
                Op::Loop { body, .. } => {
                    let exits = Enclosing {
                        yields: &[],
                        breaks: results,
                    };
                    self.reads(body, exits);
                }
                _ => {}
            }
        }
    }

    fn leaves(&mut self, region: RegionId, enclosing: Enclosing<'_>) {
        let program = self.program;
        let Some(terminator) = program.region(region).terminator else {
            return;
        };
        let into = match terminator.exit {
            Exit::Return | Exit::Continue => None,
            Exit::Yield => Some(enclosing.yields),
            Exit::Break => Some(enclosing.breaks),
        };
        for (at, value) in program.values(terminator.values).iter().enumerate() {
            self.read[value.index()] |= into.is_none_or(|into| self.read[into[at].index()]);
        }
    }

    fn region(&mut self, region: RegionId) {
        let program = self.program;
        self.residue.regions += 1;
        self.residue.instructions += program.ops(region).len();
        self.residue.empty_regions += usize::from(program.ops(region).is_empty());
        if program.ops(region).len() == 1 && self.wraps(region) {
            self.residue.wrapping_regions += 1;
        }
        let mut written = Written::default();
        for (op, results) in program.walk(region) {
            self.repeated(op, results, &mut written);
            match *op {
                Op::Constant { value } => {
                    let class = program.class(results[0]);
                    self.residue.placeholders += usize::from(is_placeholder(class, value));
                }
                Op::Convert { value } => self.conversion(value, results[0]),
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.residue.idle_branches +=
                        usize::from(self.is_idle(then_region, else_region));
                    self.region(then_region);
                    self.region(else_region);
                }
                Op::Loop { body, .. } => {
                    self.carried(body);
                    self.region(body);
                }
                _ => {}
            }
        }
    }

    fn repeated(&mut self, op: &Op, results: &[ValueId], written: &mut Written) {
        let program = self.program;
        if let Op::Constant { value } = *op {
            let first = *written
                .constants
                .entry((program.class(results[0]), value))
                .or_insert(results[0]);
            if first != results[0] {
                self.residue.repeated_constants += 1;
                written.same.insert(results[0], first);
            }
        }
        let Some(kind) = Kind::of(op) else { return };
        let calculation = Calculation {
            kind,
            operands: program
                .operands(op)
                .map(|value| written.same.get(&value).copied().unwrap_or(value))
                .collect(),
            class: program.class(results[0]),
        };
        if !written.calculations.insert(calculation) {
            self.residue.repeated_calculations += 1;
        }
    }

    fn is_idle(&self, then_region: RegionId, else_region: RegionId) -> bool {
        let program = self.program;
        let exit = |region| {
            program
                .region(region)
                .terminator
                .map(|terminator| terminator.exit)
        };
        program.ops(then_region).is_empty()
            && program.ops(else_region).is_empty()
            && exit(then_region) == exit(else_region)
            && program.outgoing(then_region) == program.outgoing(else_region)
    }

    fn conversion(&mut self, from: ValueId, to: ValueId) {
        let program = self.program;
        let (source, class) = (program.class(from), program.class(to));
        self.residue.conversions += 1;
        if source == class {
            self.residue.identity_conversions += 1;
        } else if let (Class::Bounded(source), Class::Bounded(class)) = (source, class)
            && source.width() == class.width()
        {
            self.residue.restated_ranges += 1;
        }
        match self.wrote[from.index()] {
            Some(Op::Convert { value: original })
                if program.class(original).converts_through(source, class) =>
            {
                if program.class(original) == class {
                    self.residue.undone_conversions += 1;
                } else {
                    self.residue.chained_conversions += 1;
                }
            }
            Some(Op::Constant { .. }) => self.residue.converted_constants += 1,
            _ => {}
        }
    }

    /// Whether the region leaves with exactly what its last instruction
    /// wrote, or cannot leave because that instruction does not return.
    fn wraps(&self, region: RegionId) -> bool {
        let program = self.program;
        let Some((op, results)) = program.walk(region).next_back() else {
            return false;
        };
        matches!(op, Op::Call { .. } | Op::If { .. } | Op::Loop { .. })
            && program
                .region(region)
                .terminator
                .is_none_or(|terminator| program.values(terminator.values) == results)
    }

    fn carried(&mut self, body: RegionId) {
        let program = self.program;
        let params = program.values(program.region(body).params);
        let mut passed_back = vec![0; params.len()];
        let mut continues = 0;
        self.continues(body, &mut |values: &[ValueId]| {
            continues += 1;
            for (at, param) in params.iter().enumerate() {
                passed_back[at] += usize::from(values[at] == *param);
            }
        });
        for (param, passed_back) in params.iter().zip(passed_back) {
            if continues == 0 || passed_back != continues {
                continue;
            }
            self.residue.carried_parameters += 1;
            if self.uses[param.index()] == continues {
                self.residue.unread_carried_parameters += 1;
            }
        }
    }

    fn continues(&self, region: RegionId, visit: &mut impl FnMut(&[ValueId])) {
        let program = self.program;
        if let Some(terminator) = program.region(region).terminator
            && terminator.exit == Exit::Continue
        {
            visit(program.values(terminator.values));
        }
        for op in program.ops(region) {
            if let Op::If {
                then_region,
                else_region,
                ..
            } = *op
            {
                self.continues(then_region, visit);
                self.continues(else_region, visit);
            }
        }
    }
}

fn has_effects(program: &Program, op: &Op) -> bool {
    match *op {
        Op::Call { function, .. } => !program.function(function).inert,
        Op::Store { .. }
        | Op::Keep { .. }
        | Op::Claim { .. }
        | Op::Release { .. }
        | Op::If { .. }
        | Op::Loop { .. } => true,
        _ => false,
    }
}

fn is_placeholder(class: Class, value: u64) -> bool {
    class
        .facts()
        .is_some_and(|bounds| value < bounds.low || bounds.high.is_some_and(|high| value > high))
}

impl Kind {
    const fn of(op: &Op) -> Option<Self> {
        Some(match *op {
            Op::AddressOf(data) => Self::Address(data),
            Op::Binary { op, .. } => Self::Binary(op),
            Op::Compare { relation, .. } => Self::Compare(relation),
            Op::Convert { .. } => Self::Convert,
            Op::Shift { direction, by, .. } => Self::Shift(direction, by),
            Op::Float { float, .. } => Self::Float(float),
            Op::Count { count, .. } => Self::Count(count),
            _ => return None,
        })
    }
}
