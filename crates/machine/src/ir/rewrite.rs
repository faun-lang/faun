//! Rewriting machine IR.
//!
//! [`Replacements`] redirects uses of redundant instructions and compacts
//! their storage in place. Surviving values and regions retain their IDs.
//! Passes changing the shape of the program use [`Rebuild`] to write a
//! fresh program with dense IDs.
//!
//! What every pass would otherwise write for itself is the walk between the
//! two -- the exhaustive descent past `If` and `Loop`, and the map from a
//! value in the old program to whatever stands for it in the new one. That
//! is here, once, so a pass is only the decision it came to make.
//!
//! A pass supplies [`Pass::op`]. Answering `false` copies the instruction;
//! answering `true` means the pass wrote what it wanted instead and said,
//! through [`Rebuild::stands_for`], which value each old result now names.
//! A pass that changes what crosses a boundary also answers [`Pass::enter`]
//! and [`Pass::exit`], and hands [`rebuild_declared`] the declarations it
//! rewrote.

use super::BufferPosition;
use std::cell::Cell;

use barb::index::Pool;

use super::model::{Parameter, Reads};
use super::{
    Builder, Class, Definition, Function, FunctionId, Op, Program, Range, RegionId, Terminator,
    ValueId,
};

/// One decision, made instruction by instruction.
pub(super) trait Pass {
    /// Write what this instruction becomes, or answer `false` to copy it.
    ///
    /// A pass that writes nothing and points the old results at values it
    /// already has is how an instruction goes away.
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool;

    /// Whether every instruction of a function would be copied, and its
    /// parameters kept. Such a function is not written again.
    fn keeps(&self, _source: &Program, _function: FunctionId, _body: RegionId) -> bool {
        false
    }

    /// Start a region, including a loop body or a branch.
    fn region(&mut self, _id: RegionId) {}

    /// Open a function's body: what each of the old body's parameters is,
    /// given the new body's. A pass that keeps signatures keeps these.
    fn enter(
        &mut self,
        _rebuild: &Rebuild<'_>,
        _b: &mut Builder,
        _function: FunctionId,
        params: &[ValueId],
    ) -> Vec<ValueId> {
        params.to_vec()
    }

    /// Write how a region leaves, or answer `false` to copy it.
    fn exit(&mut self, _rebuild: &Rebuild<'_>, _b: &mut Builder, _terminator: Terminator) -> bool {
        false
    }
}

/// Every function declaration, and the pools their signatures and parameter
/// names are runs of. A pass changing signatures writes new ones; the
/// function IDs, names and definitions they describe stay as they were.
pub(super) struct Declarations {
    pub functions: Pool<FunctionId, Function>,
    pub signature: Vec<Class>,
    pub parameters: Vec<Parameter>,
    pub types: super::program::Types,
}

impl Declarations {
    /// The declarations as `source` has them.
    pub(super) fn of(source: &Program) -> Self {
        Self {
            functions: source.functions.clone(),
            signature: source.signature.clone(),
            parameters: source.parameters.clone(),
            types: source.types.clone(),
        }
    }
}

/// The old program, and what the new one calls each of its values.
pub(super) struct Rebuild<'a> {
    source: &'a Program,
    /// Interior mutability because the walk hands `&self` to the builder's
    /// region callbacks, which is where most values come to stand for one
    /// another.
    values: Vec<Cell<Option<ValueId>>>,
}

/// Read `source`, writing what `pass` makes of it.
///
/// Data, globals, names, function declarations and function IDs are carried
/// over untouched; only bodies are walked. An external declaration has no
/// body and is copied as it stands.
pub(super) fn rebuild<P: Pass>(source: &Program, pass: &mut P) -> Program {
    rebuild_declared(source, Declarations::of(source), pass)
}

/// Read `source` into a program declared as `declared` says.
///
/// Each function keeps its ID and definition kind; a body is opened with
/// parameters minted from its new signature and passed to [`Pass::enter`].
pub(super) fn rebuild_declared<P: Pass>(
    source: &Program,
    declared: Declarations,
    pass: &mut P,
) -> Program {
    let bodies: Vec<_> = source
        .functions
        .iter_enumerated()
        .filter_map(|(id, function)| Some((id, function.body()?)))
        .collect();
    let changed: Vec<_> = bodies
        .iter()
        .copied()
        .filter(|&(id, body)| !pass.keeps(source, id, body))
        .collect();
    let rebuild = Rebuild::new(source);
    if changed.len() == bodies.len() {
        let mut output = skeleton(source, declared);
        reserve_body_storage(source, &mut output);
        for (id, body) in changed {
            rebuild.function(&mut output, id, body, pass);
        }
        return output;
    }
    let mut output = source.clone();
    output.functions = declared.functions;
    output.signature = declared.signature;
    output.parameters = declared.parameters;
    output.types = declared.types;
    let mut dropped = vec![false; source.ops.len()];
    for (id, body) in changed {
        for region in source.regions_within(body) {
            dropped[source.regions[region].ops.range()].fill(true);
            output.regions[region] = super::Region::EMPTY;
        }
        declare(&mut output, id);
        rebuild.function(&mut output, id, body, pass);
    }
    dropped.resize(output.ops.len(), false);
    compact(&mut output, &dropped);
    output
}

// Even one extra instruction near the end of a rewrite can otherwise
// force a copy of the entire arena. Allow for small expansions.
const fn rewrite_capacity(len: usize) -> usize {
    len + len / 16
}

pub(super) fn reserve_body_storage(source: &Program, output: &mut Program) {
    // Most rewrites keep about as many instructions as they read.
    output.ops.reserve_exact(rewrite_capacity(source.ops.len()));
    output
        .results
        .reserve_exact(rewrite_capacity(source.results.len()));
    output
        .operands
        .reserve_exact(rewrite_capacity(source.operands.len()));
}

/// The same program with its bodies emptied: every pool a rebuild keeps,
/// and none of the arenas it writes again.
pub(super) fn skeleton(source: &Program, declared: Declarations) -> Program {
    let values = rewrite_capacity(source.values_count());
    let mut output = Program {
        chunks: vec![],
        layout: source.layout,
        word: source.word,
        compared_floats: source.compared_floats,
        runtime_cells: source.runtime_cells,
        runtime_naturals: source.runtime_naturals,
        walks_borrow: source.walks_borrow,
        kept_heap: source.kept_heap,
        census: source.census,
        data: source.data.clone(),
        globals: source.globals.clone(),
        spans: source.spans.clone(),
        functions: declared.functions,
        classes: Pool::with_capacity(values),
        signature: declared.signature,
        parameters: declared.parameters,
        ops: Vec::new(),
        results: Vec::new(),
        operands: Vec::new(),
        regions: Pool::with_capacity(rewrite_capacity(source.regions.len())),
        names: source.names.clone(),
        symbols: source.symbols.clone(),
        shapes: source.shapes.clone(),
        shaped: source.shaped.clone(),
        stored_lists: source.stored_lists.clone(),
        known: source.known.clone(),
        types: declared.types,
        convertible: Pool::with_capacity(values),
        fitted: rustc_hash::FxHashSet::default(),
        writing: None,
        lines: Vec::new(),
    };
    for id in output.functions.ids() {
        if output.functions[id].body().is_some() {
            declare(&mut output, id);
        }
    }
    output
}

fn declare(output: &mut Program, id: FunctionId) {
    let params = output.mint_from(output.functions[id].params);
    let body = output.regions.push(super::Region {
        params,
        ops: Range::EMPTY,
        terminator: None,
    });
    output.functions[id].definition = Definition::Declared(body);
}

impl<'a> Rebuild<'a> {
    fn function(&self, output: &mut Program, id: FunctionId, body: RegionId, pass: &mut impl Pass) {
        output.define(id, |b, params| {
            let params = pass.enter(self, b, id, params);
            self.region(b, body, &params, pass);
        });
    }

    /// The program being read.
    #[must_use]
    /// A rebuild of `source` with nothing yet standing for anything, for a
    /// pass that walks regions itself.
    pub(super) fn new(source: &'a Program) -> Self {
        Self {
            source,
            values: vec![Cell::new(None); source.values_count()],
        }
    }

    pub(super) const fn source(&self) -> &'a Program {
        self.source
    }

    /// What the new program calls an old value.
    ///
    /// # Panics
    /// If the value has not been written yet, which validated IR cannot ask
    /// for: an operand names something the walk has already passed.
    #[must_use]
    pub(super) fn value(&self, old: ValueId) -> ValueId {
        self.values[old.index()]
            .get()
            .expect("a value written before it is read")
    }

    /// Say that `new` is what the new program has instead of `old`.
    pub(super) fn stands_for(&self, old: ValueId, new: ValueId) {
        self.values[old.index()].set(Some(new));
    }

    /// What the new program has instead of `old` so far, if anything, and
    /// saying so again, for a pass that names an old value differently
    /// within one region and then as it was.
    pub(super) fn standing(&self, old: ValueId) -> Option<ValueId> {
        self.values[old.index()].get()
    }

    pub(super) fn restand(&self, old: ValueId, new: Option<ValueId>) {
        self.values[old.index()].set(new);
    }

    /// A run of operands, each as the new program names it.
    #[must_use]
    pub(super) fn args(&self, operands: Range) -> Vec<ValueId> {
        self.source
            .values(operands)
            .iter()
            .map(|&old| self.value(old))
            .collect()
    }

    /// The type of `old`, a cell or a buffer.
    ///
    /// # Panics
    /// If `old` is neither.
    #[must_use]
    pub(super) fn object_type(&self, old: ValueId) -> super::TypeId {
        self.source
            .class(old)
            .object_type()
            .expect("a cell or a buffer has a type")
    }

    /// The classes a run of results is held at.
    #[must_use]
    pub(super) fn classes(&self, results: &[ValueId]) -> Vec<Class> {
        results.iter().map(|&old| self.source.class(old)).collect()
    }

    /// Write a region's instructions, then how it leaves.
    ///
    /// `params` are what the new region was opened with, standing for the
    /// old region's own.
    pub(super) fn region<P: Pass>(
        &self,
        b: &mut Builder,
        region: RegionId,
        params: &[ValueId],
        pass: &mut P,
    ) {
        pass.region(region);
        let old = self.source.region(region);
        for (&was, &now) in self.source.values(old.params).iter().zip(params) {
            self.stands_for(was, now);
        }
        for (op, results) in self.source.walk(region) {
            b.in_place_of(self.source.written_at(*op, results), |b| {
                if !pass.op(self, b, *op, results) {
                    self.copied(b, *op, results, pass);
                }
            });
        }
        if let Some(terminator) = old.terminator
            && !pass.exit(self, b, terminator)
        {
            self.exit(b, terminator);
        }
    }

    /// Write one instruction as it stands, with its operands renamed and any
    /// region it holds walked through `pass`.
    pub(super) fn copy<P: Pass>(&self, b: &mut Builder, op: Op, results: &[ValueId], pass: &mut P) {
        b.in_place_of(self.source.written_at(op, results), |b| {
            self.copied(b, op, results, pass);
        });
    }

    fn copied<P: Pass>(&self, b: &mut Builder, op: Op, results: &[ValueId], pass: &mut P) {
        let fresh = match op {
            Op::If {
                condition,
                then_region,
                else_region,
            } => self.if_(
                b,
                self.value(condition),
                results,
                then_region,
                else_region,
                pass,
            ),
            Op::Loop { initial, body } => {
                // A loop iterates at the classes it was written with,
                // however much narrower what now starts it is.
                let params = self.source.values(self.source.region(body).params);
                let initial: Vec<_> = self
                    .args(initial)
                    .into_iter()
                    .zip(params)
                    .map(|(value, &param)| {
                        let class = self.source.class(param);
                        if b.class(value) == class {
                            value
                        } else {
                            b.convert(class, value)
                        }
                    })
                    .collect();
                b.loop_(&initial, &self.classes(results), |b, params| {
                    self.region(b, body, params, pass);
                })
            }
            plain => return self.plainly(b, plain, results),
        };
        self.stand(results, &fresh);
    }

    pub(super) fn stand(&self, results: &[ValueId], fresh: &[ValueId]) {
        for (&was, &now) in results.iter().zip(fresh) {
            self.stands_for(was, now);
        }
    }

    /// The instructions that hold no region: each written again, reading
    /// whatever the new program has instead of what the old one read.
    ///
    /// # Panics
    /// If passed one that does hold a region, which [`Self::copy`] takes
    /// first because a region is walked rather than named.
    pub(super) fn plain(&self, b: &mut Builder, op: Op, results: &[ValueId]) {
        b.in_place_of(self.source.written_at(op, results), |b| {
            self.plainly(b, op, results);
        });
    }

    fn plainly(&self, b: &mut Builder, op: Op, results: &[ValueId]) {
        let reads_view = |buffer| b.class(self.value(buffer)) == Class::Address;
        let single = match op {
            Op::Constant { value } => b.constant(self.source.class(results[0]), value),
            Op::Convert { value } => {
                let class = self.source.class(results[0]);
                let value = self.value(value);
                if self.source.fitted.contains(&results[0]) {
                    b.fit_word(class, value)
                } else {
                    b.convert(class, value)
                }
            }
            Op::BufferAt {
                buffer,
                start,
                shape,
            } if reads_view(buffer) => b.buffer_at(
                BufferPosition::new(self.value(buffer), self.value(start)),
                shape,
            ),
            Op::BufferField {
                buffer,
                start,
                index,
                shape,
            } if reads_view(buffer) => b.buffer_field(
                self.source.class(results[0]),
                shape,
                BufferPosition::new(self.value(buffer), self.value(start)),
                index,
            ),
            // The new program may declare what the function returns otherwise.
            Op::Call { function, args, .. } => {
                return self.stand(results, &b.call(function, &self.args(args)));
            }
            Op::If { .. } | Op::Loop { .. } => unreachable!("a region is walked, not written"),
            _ => return self.verbatim(b, op, results),
        };
        self.stands_for(results[0], single);
    }

    /// Write `op` with its operands renamed and its results held as they
    /// were, but for a buffer, which is of the type of the one it extends.
    fn verbatim(&self, b: &mut Builder, mut op: Op, results: &[ValueId]) {
        match op.reads() {
            Reads::Inline(values) => {
                for value in values.into_iter().flatten() {
                    *value = self.value(*value);
                }
            }
            Reads::Run(run) => {
                let old = self.source.values(*run).iter();
                *run = b.store_operands(old.map(|&old| self.value(old)));
            }
        }
        let extended = op.extends().map(|run| b.class(b.values(run)[0]));
        let classes = results.iter().enumerate().map(|(at, &old)| match extended {
            Some(buffer) if at == 0 => buffer,
            _ => self.source.class(old),
        });
        let fresh = b.write(op, classes);
        self.stand(results, b.values(fresh));
    }

    /// An `if` whose arms are two of the old program's regions, in the order
    /// given. A pass swapping them writes the same call with the regions the
    /// other way round.
    pub(super) fn if_<P: Pass>(
        &self,
        b: &mut Builder,
        condition: ValueId,
        results: &[ValueId],
        then_region: RegionId,
        else_region: RegionId,
        pass: &mut P,
    ) -> Vec<ValueId> {
        // Both arms walk with the same pass, and `if_` builds them one after
        // the other, so they share it in turn rather than at once.
        let pass = std::cell::RefCell::new(pass);
        b.if_(
            condition,
            &self.classes(results),
            |b| {
                let mut pass = pass.borrow_mut();
                self.region(b, then_region, &[], &mut **pass);
            },
            |b| {
                let mut pass = pass.borrow_mut();
                self.region(b, else_region, &[], &mut **pass);
            },
        )
    }

    /// How a region leaves, with what it carries renamed.
    pub(super) fn exit(&self, b: &mut Builder, terminator: Terminator) {
        b.leave(terminator.exit, &self.args(terminator.values));
    }
}

/// Remove pure single-result instructions in favor of an existing value
/// of the same class up to its range within one width. Replacements must
/// name surviving definitions.
#[derive(Default)]
pub(super) struct Replacements(Vec<(ValueId, ValueId)>);

impl Replacements {
    pub(super) fn record(&mut self, old: ValueId, kept: ValueId) {
        self.0.push((old, kept));
    }

    pub(super) fn apply(self, program: &mut Program) {
        if self.0.is_empty() {
            return;
        }
        let names = self.names(program);
        let renamed =
            |run: &Range| matches!(program.values(*run), &[value] if names[value.index()] != value);
        let dropped: Vec<_> = program.results.iter().map(renamed).collect();
        compact(program, &dropped);
        rename(program, &names);
    }

    /// Have every instruction and way out read the values kept, leaving
    /// what wrote the others for pruning.
    pub(super) fn read_instead(self, program: &mut Program) {
        let names = self.names(program);
        let exits = program
            .regions
            .iter()
            .filter_map(|region| region.terminator);
        let mut runs: Vec<_> = exits.map(|exit| exit.values).collect();
        for op in &mut program.ops {
            match op.reads() {
                Reads::Inline(values) => {
                    for value in values.into_iter().flatten() {
                        *value = names[value.index()];
                    }
                }
                Reads::Run(run) => runs.push(*run),
            }
        }
        for run in runs {
            for value in &mut program.operands[run.range()] {
                *value = names[value.index()];
            }
        }
        rename_sources(program, &names);
    }

    /// What each value is called now. One kept in place of another may have
    /// been replaced itself, earlier.
    fn names(self, program: &Program) -> Vec<ValueId> {
        let mut names: Vec<_> = (0..program.values_count()).map(ValueId::at).collect();
        for (old, kept) in self.0 {
            debug_assert_eq!(
                program.class(old).whole_width(),
                program.class(kept).whole_width()
            );
            names[old.index()] = names[kept.index()];
        }
        names
    }
}

fn rename(program: &mut Program, names: &[ValueId]) {
    for op in &mut program.ops {
        if let Reads::Inline(values) = op.reads() {
            for value in values.into_iter().flatten() {
                *value = names[value.index()];
            }
        }
    }
    // The pool contains arguments (including terminators), parameters
    // and results. Only the removed instructions defined renamed values.
    for value in &mut program.operands {
        *value = names[value.index()];
    }
    rename_sources(program, names);
    program
        .fitted
        .retain(|value| names[value.index()] == *value);
}

/// Have what a builder converts again convert the values kept.
fn rename_sources(program: &mut Program, names: &[ValueId]) {
    for entry in &mut program.convertible {
        if let Some(super::program::Convertible::Converted(value)) = entry {
            *value = names[value.index()];
        }
    }
}

/// Write each of `constants` first in its region.
pub(super) fn begin_with(program: &mut Program, mut constants: Vec<(RegionId, ValueId)>) {
    constants.sort_by_key(|&(region, _)| region.index());
    let mut dropped = vec![false; program.ops.len()];
    for run in constants.chunk_by(|(one, _), (other, _)| one == other) {
        let old = program.regions[run[0].0].ops.range();
        let start = program.ops.len();
        for &(_, constant) in run {
            let value = program.constant_value(constant).expect("a constant");
            let result = program.store_operands(&[constant]);
            program.ops.push(Op::Constant { value });
            program.results.push(result);
        }
        program.ops.extend_from_within(old.clone());
        program.results.extend_from_within(old.clone());
        dropped[old].fill(true);
        program.regions[run[0].0].ops = Range::of(start, program.ops.len() - start);
    }
    dropped.resize(program.ops.len(), false);
    compact(program, &dropped);
}

/// Number again, in the order they were, the values that a parameter or an
/// instruction of `program` still writes, and hold no other: what asks for
/// every value, as a target does of their classes, is not told of one that
/// is gone.
pub(super) fn renumber(program: &mut Program) {
    let written = written(program);
    let mut kept = 0;
    let places: Vec<Option<ValueId>> = (written.iter())
        .map(|&written| {
            let place = written.then(|| ValueId::at(kept));
            kept += usize::from(written);
            place
        })
        .collect();
    let place = |value: ValueId| places[value.index()];

    store_operands_as(program, |value| {
        place(value).expect("a value something writes")
    });
    let mut held = written.iter();
    program.classes.retain(|_| held.next() == Some(&true));
    let mut held = written.iter();
    program.lines.retain(|_| held.next() == Some(&true));
    let mut held = written.iter();
    program.convertible.retain(|_| held.next() == Some(&true));
    for entry in &mut program.convertible {
        if let Some(super::program::Convertible::Converted(from)) = *entry {
            *entry = place(from).map(super::program::Convertible::Converted);
        }
    }
    program.fitted = (program.fitted.iter())
        .filter_map(|&value| place(value))
        .collect();
}

/// Which values a parameter or an instruction writes.
fn written(program: &Program) -> Vec<bool> {
    let mut written = vec![false; program.values_count()];
    let params = program.regions.iter().map(|region| region.params);
    for run in params.chain(program.results.iter().copied()) {
        for value in program.values(run) {
            written[value.index()] = true;
        }
    }
    written
}

/// Store the operands of `program` again under the names `name` gives them,
/// without the runs nothing holds any more.
fn store_operands_as(program: &mut Program, name: impl Fn(ValueId) -> ValueId) {
    let from = std::mem::take(&mut program.operands);
    let to = &mut program.operands;
    to.reserve(from.len());
    let mut copy = |run: &mut Range| {
        let start = to.len();
        let values = from[run.range()].iter();
        to.extend(values.map(|&value| name(value)));
        *run = Range::of(start, to.len() - start);
    };
    for op in &mut program.ops {
        match op.reads() {
            Reads::Inline(values) => {
                for value in values.into_iter().flatten() {
                    *value = name(*value);
                }
            }
            Reads::Run(run) => copy(run),
        }
    }
    program.results.iter_mut().for_each(&mut copy);
    for region in &mut program.regions {
        copy(&mut region.params);
        if let Some(terminator) = &mut region.terminator {
            copy(&mut terminator.values);
        }
    }
}

/// Region IDs need not be in storage order. Translate both ends of each
/// instruction run using the number of survivors before each old position.
pub(super) fn compact(program: &mut Program, dropped: &[bool]) {
    // A vector alternative refers to the original operands and instruction order.
    program.chunks.clear();
    let mut starts = Vec::with_capacity(program.ops.len() + 1);
    let mut write = 0;
    for (read, &dropped) in dropped.iter().enumerate() {
        starts.push(write);
        if !dropped {
            program.ops[write] = program.ops[read];
            program.results[write] = program.results[read];
            write += 1;
        }
    }
    starts.push(write);
    program.ops.truncate(write);
    program.results.truncate(write);
    for region in &mut program.regions {
        let old = region.ops.range();
        let start = starts[old.start];
        region.ops = Range::of(start, starts[old.end] - start);
    }
}
