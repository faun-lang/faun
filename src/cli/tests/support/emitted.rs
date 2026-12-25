//! Inspect compiler results directly. Render a function only when an assertion fails.

use std::collections::{BTreeSet, HashMap};

use super::Package;
use faun_machine::ir::{
    Binary, Class, Detail, Exit, Offset, Op, Program, RegionId, Relation, Rendering, ValueId,
    Width, block::BlockKind,
};
use faun_machine::targets::{prepare, with_claims};

#[path = "../../src/targets.rs"]
mod targets;

#[derive(Clone, Copy)]
pub(crate) enum Stage {
    Claims,
    Target,
}

pub(crate) struct Emitted(Program);

/// One operation or terminator to look for in a function.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Pattern {
    Call(&'static str),
    CallPrefix(&'static str),
    LastArgument(u64),
    CallWith(&'static str, u64),
    Binary(Binary),
    Bounded(Binary, u64),
    Float(barb::float::Operation),
    Compare(Relation),
    Uses(u64),
    Yield(u64),
    Load(Width),
    Memory,
    /// A load or store at this offset of memory outside the frame.
    At(Offset),
    StoreAt(i32, u64),
    Frame(u32, u32),
    Loop,
    Select,
    Claim,
    Release,
    Cell,
    BufferAppend,
    BufferPush,
    BufferRepeat,
    BufferDifference,
    BufferConcat,
    BufferExtend,
    BlockEqual,
    Find(faun_machine::ir::block::Match),
    /// A search for any byte.
    Search,
}

impl Pattern {
    const fn matches_kind(self, op: Op) -> bool {
        matches!(
            (op, self),
            (Op::Load { .. } | Op::Store { .. }, Self::Memory)
                | (Op::Loop { .. }, Self::Loop)
                | (Op::Claim { .. }, Self::Claim)
                | (Op::Release { .. }, Self::Release)
                | (Op::Select { .. }, Self::Select)
                | (Op::Cell { .. }, Self::Cell)
                | (Op::BufferPush { .. }, Self::BufferPush)
                | (Op::BufferAppend { .. }, Self::BufferAppend)
                | (Op::BufferRepeat { .. }, Self::BufferRepeat)
                | (Op::BufferDifference { .. }, Self::BufferDifference)
                | (Op::BufferConcat { .. }, Self::BufferConcat)
                | (Op::BufferExtend { .. }, Self::BufferExtend)
        )
    }
}

pub(crate) const fn bounded(high: u64) -> Class {
    Class::Bounded(barb::Bounds {
        low: 0,
        high: Some(high),
    })
}

impl Emitted {
    pub(crate) fn of(stage: Stage, source: &str) -> Self {
        Self::of_target(stage, "x86_64-linux", source)
    }

    pub(crate) fn of_target(stage: Stage, name: &str, source: &str) -> Self {
        Self::built_for(stage, targets::named(name).unwrap(), source)
    }

    /// For x86-64 Linux at the instruction set level named `level`.
    pub(crate) fn of_level(stage: Stage, level: &str, source: &str) -> Self {
        let linux = targets::named("x86_64-linux").unwrap();
        Self::built_for(stage, targets::at_level(linux, level).unwrap(), source)
    }

    fn built_for(
        stage: Stage,
        target: &'static dyn faun_machine::targets::Target,
        source: &str,
    ) -> Self {
        faun_driver::load_standard();
        let package = Package::new("emitted", source);
        let platform = faun_driver::platform(target);
        let barb = faun_frontend::lower_to_barb(&package.entry(), &platform).unwrap();
        let optimized = faun_driver::optimize(barb, target);
        let machine = faun_driver::lower_to_machine_ir(&optimized, target).unwrap();
        Self(match stage {
            Stage::Claims => with_claims(target, &machine),
            Stage::Target => prepare(target, &machine).unwrap().into_program(),
        })
    }

    pub(crate) fn has(&self, name: &str) -> bool {
        self.0
            .functions_named(name)
            .iter()
            .any(|&id| self.0.function(id).body().is_some())
    }

    pub(crate) fn function(&self, name: &str) -> Function<'_> {
        let candidates = self.0.functions_named(name);
        let [id] = candidates[..] else {
            panic!("expected one function named {name}, got {candidates:?}")
        };
        Function::new(&self.0, self.0.function(id))
    }

    pub(crate) fn calls(&self, name: &'static str) -> usize {
        self.count(Pattern::Call(name))
    }

    /// Loops that work out several elements a round.
    pub(crate) fn batches(&self) -> usize {
        self.0.byte_chunks().len()
    }

    pub(crate) fn count(&self, pattern: Pattern) -> usize {
        self.0
            .functions()
            .iter()
            .filter(|f| f.body().is_some())
            .map(|f| Function::new(&self.0, f).count(pattern))
            .sum()
    }
}

pub(crate) struct Function<'a> {
    program: &'a Program,
    definition: &'a faun_machine::ir::Function,
    constants: HashMap<ValueId, u64>,
    regions: Vec<RegionId>,
    sites: Vec<Site<'a>>,
}

struct Site<'a> {
    region: RegionId,
    in_loop: bool,
    op: &'a Op,
    results: &'a [ValueId],
}

impl<'a> Function<'a> {
    fn new(program: &'a Program, function: &'a faun_machine::ir::Function) -> Self {
        let mut f = Self {
            program,
            definition: function,
            constants: HashMap::new(),
            regions: Vec::new(),
            sites: Vec::new(),
        };
        f.collect(function.body().expect("defined function"), false);
        f
    }

    fn collect(&mut self, region: RegionId, in_loop: bool) {
        self.regions.push(region);
        for (op, results) in self.program.walk(region) {
            match *op {
                Op::Constant { value } => {
                    self.constants.insert(results[0], value);
                }
                Op::Convert { value } => {
                    if let Some(&constant) = self.constants.get(&value) {
                        self.constants.insert(results[0], constant);
                    }
                }
                _ => {}
            }
            self.sites.push(Site {
                region,
                in_loop,
                op,
                results,
            });
            match *op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => {
                    self.collect(then_region, in_loop);
                    self.collect(else_region, in_loop);
                }
                Op::Loop { body, .. } => self.collect(body, true),
                _ => {}
            }
        }
    }

    pub(crate) fn params(&self) -> &[Class] {
        self.program.signature(self.definition.params)
    }

    pub(crate) fn returns(&self) -> &[Class] {
        self.program.signature(self.definition.returns.classes())
    }

    pub(crate) fn has_natural(&self) -> bool {
        self.params().contains(&Class::Natural) || self.returns().contains(&Class::Natural)
    }

    #[expect(clippy::too_many_lines, reason = "one arm for each pattern")]
    fn matches(&self, site: &Site<'_>, pattern: Pattern) -> bool {
        let p = self.program;
        let number = |id: ValueId| self.constants.get(&id).copied();
        let call = |id| p.name(p.function(id).name);
        match (*site.op, pattern) {
            (Op::Call { function, .. }, Pattern::Call(name)) => call(function) == name,
            (Op::Call { function, .. }, Pattern::CallPrefix(prefix)) => {
                call(function).starts_with(prefix)
            }
            (Op::Call { args, .. }, Pattern::LastArgument(value)) => {
                p.values(args).last().copied().and_then(number) == Some(value)
            }
            (Op::Call { args, function, .. }, Pattern::CallWith(name, value)) => {
                call(function) == name
                    && matches!(p.values(args), [id] if number(*id) == Some(value))
            }
            (Op::Binary { op, .. }, Pattern::Binary(wanted)) => op == wanted,
            (Op::Float { float, .. }, Pattern::Float(wanted)) => float.operation == wanted,
            (Op::Binary { op, .. }, Pattern::Bounded(wanted, high)) => {
                op == wanted && p.class(site.results[0]) == bounded(high)
            }
            (Op::Compare { relation, .. }, Pattern::Compare(wanted)) => relation == wanted,
            (_, Pattern::Uses(value)) => p.operands(site.op).any(|id| number(id) == Some(value)),
            (Op::Load { width, .. }, Pattern::Load(wanted)) => width == wanted,
            (
                Op::Load {
                    offset, address, ..
                }
                | Op::Store {
                    offset, address, ..
                },
                Pattern::At(wanted),
            ) => offset == wanted && !p.class(address).is_frame(),
            (
                Op::Store {
                    offset: Offset::Bytes(at),
                    value,
                    ..
                },
                Pattern::StoreAt(wanted, n),
            ) => (at, number(value)) == (wanted, Some(n)),
            (Op::Frame { bytes, align }, Pattern::Frame(n, a)) => bytes == n && align.bytes() == a,
            (Op::Block { block, .. }, Pattern::BlockEqual) => block.kind == BlockKind::Equal,
            (Op::Block { block, .. }, Pattern::Search) => {
                matches!(block.kind, BlockKind::Find(_))
            }
            (Op::Block { block, .. }, Pattern::Find(kind)) => block.kind == BlockKind::Find(kind),
            (op, kind) => kind.matches_kind(op),
        }
    }

    pub(crate) fn calls(&self, name: &'static str) -> usize {
        self.count(Pattern::Call(name))
    }

    pub(crate) fn count(&self, pattern: Pattern) -> usize {
        if let Pattern::Yield(value) = pattern {
            return self
                .regions
                .iter()
                .filter_map(|&id| self.program.region(id).terminator)
                .filter(|exit| {
                    exit.exit == Exit::Yield
                        && matches!(
                            self.program.values(exit.values),
                            [id] if self.constants.get(id) == Some(&value)
                        )
                })
                .count();
        }
        self.sites
            .iter()
            .filter(|site| self.matches(site, pattern))
            .count()
    }

    pub(crate) fn count_in_loops(&self, pattern: Pattern) -> usize {
        self.sites
            .iter()
            .filter(|site| site.in_loop && self.matches(site, pattern))
            .count()
    }

    pub(crate) fn count_within(&self, pattern: Pattern, beside: Pattern) -> usize {
        let mut within: BTreeSet<_> = self
            .sites
            .iter()
            .filter(|s| self.matches(s, beside))
            .map(|s| s.region)
            .collect();
        let mut count = 0;
        for s in &self.sites {
            if !within.contains(&s.region) {
                continue;
            }
            count += usize::from(self.matches(s, pattern));
            match *s.op {
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => within.extend([then_region, else_region]),
                Op::Loop { body, .. } => within.extend([body]),
                _ => {}
            }
        }
        count
    }

    pub(crate) fn has_before(&self, first: Pattern, second: Pattern) -> bool {
        let at = |pattern| self.sites.iter().position(|s| self.matches(s, pattern));
        matches!((at(first), at(second)), (Some(a), Some(b)) if a < b)
    }
}

impl std::fmt::Debug for Function<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let ids = self
            .program
            .functions_named(self.program.name(self.definition.name));
        f.write_str(&self.program.render_with(Rendering {
            functions: Some(&ids),
            detail: Detail::Compact,
        }))
    }
}
