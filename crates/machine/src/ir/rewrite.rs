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

use super::{BufferMove, BufferPosition, BufferSlice};
use std::cell::Cell;

use barb::index::Pool;

use super::model::Parameter;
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
    let mut output = skeleton(source, declared);
    reserve_body_storage(source, &mut output);
    let rebuild = Rebuild {
        source,
        values: vec![Cell::new(None); source.values_count()],
    };
    for (id, function) in source.functions.iter_enumerated() {
        if let Some(body) = function.body() {
            rebuild.function(&mut output, id, body, pass);
        }
    }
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
    let mut output = empty(
        source,
        declared,
        rewrite_capacity(source.values_count()),
        rewrite_capacity(source.regions.len()),
    );
    for id in output.functions.ids() {
        if output.functions[id].body().is_some() {
            declare(&mut output, id);
        }
    }
    output
}

pub(super) fn declare(output: &mut Program, id: FunctionId) {
    let params = output.mint_from(output.functions[id].params);
    let body = output.regions.push(super::Region {
        params,
        ops: Range::EMPTY,
        terminator: None,
    });
    output.functions[id].definition = Definition::Declared(body);
}

pub(super) fn empty(
    source: &Program,
    declared: Declarations,
    values: usize,
    regions: usize,
) -> Program {
    Program {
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
        regions: Pool::with_capacity(regions),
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
    }
}

impl<'a> Rebuild<'a> {
    pub(super) fn function(
        &self,
        output: &mut Program,
        id: FunctionId,
        body: RegionId,
        pass: &mut impl Pass,
    ) {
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
                    self.copy(b, *op, results, pass);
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
            bounded => return self.plainly(b, bounded, results),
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

    #[expect(
        clippy::too_many_lines,
        reason = "one arm per instruction; the length is the patterns"
    )]
    fn plainly(&self, b: &mut Builder, op: Op, results: &[ValueId]) {
        let single = match op {
            Op::Constant { value } => b.constant(self.source.class(results[0]), value),
            Op::NaturalConstant(data) => b.natural_constant_at(data),
            Op::AddressOf(data) => b.address_of(data),
            Op::Frame { bytes, align } => b.frame(bytes, align),
            Op::Select {
                condition,
                then,
                otherwise,
            } => b.select_at(
                self.source.class(results[0]),
                self.value(condition),
                self.value(then),
                self.value(otherwise),
            ),
            Op::Cell { tag, fields, shape } => {
                let ty = self.object_type(results[0]);
                b.cell(ty, tag, shape, &self.args(fields))
            }
            Op::CellTag { cell } => b.cell_tag(self.value(cell)),
            Op::BufferEmpty { shape } => b.buffer_empty(self.object_type(results[0]), shape),
            Op::Known(id) => b.push_known(id, self.source.class(results[0])),
            Op::BufferPush { operands, shape } => {
                let operands = self.args(operands);
                let (sequence, fields) = operands.split_at(3);
                return self.stand(
                    results,
                    &b.buffer_push(
                        BufferSlice::new(sequence[0], sequence[1], sequence[2]),
                        shape,
                        fields,
                    ),
                );
            }
            Op::BufferAppend { operands, shape } => {
                let operands = self.args(operands);
                let (sequence, fields) = operands.split_at(3);
                return self.stand(
                    results,
                    &b.buffer_append(
                        BufferSlice::new(sequence[0], sequence[1], sequence[2]),
                        shape,
                        fields,
                    ),
                );
            }
            Op::BufferMove { operands, shape } => {
                let operands = self.args(operands);
                return self.stand(
                    results,
                    &b.buffer_move(
                        BufferSlice::new(operands[0], operands[1], operands[2]),
                        BufferMove::new(operands[3], operands[4], operands[5]),
                        shape,
                    ),
                );
            }
            Op::BufferReplace { operands, shape } => {
                let operands = self.args(operands);
                let (sequence, fields) = operands.split_at(4);
                return self.stand(
                    results,
                    &b.buffer_replace(
                        BufferSlice::new(sequence[0], sequence[1], sequence[2]),
                        sequence[3],
                        shape,
                        fields,
                    ),
                );
            }
            Op::BufferPrepend { operands, shape } => {
                let operands = self.args(operands);
                return self.stand(
                    results,
                    &b.buffer_prepend(
                        BufferSlice::new(operands[0], operands[1], operands[2]),
                        BufferSlice::new(operands[3], operands[4], operands[5]),
                        shape,
                    ),
                );
            }
            Op::BufferExtend { operands, shape } => {
                let operands = self.args(operands);
                return self.stand(
                    results,
                    &b.buffer_extend(
                        BufferSlice::new(operands[0], operands[1], operands[2]),
                        BufferSlice::new(operands[3], operands[4], operands[5]),
                        shape,
                    ),
                );
            }
            Op::BufferConcat {
                operands,
                shape,
                format,
            } => {
                let operands = self.args(operands);
                let parts: Vec<_> = operands
                    .as_chunks::<3>()
                    .0
                    .iter()
                    .map(|part| BufferSlice::read(part))
                    .collect();
                b.buffer_concat(&parts, shape, format)
            }
            Op::BufferReserve { operands, shape } => {
                let operands = self.args(operands);
                return self.stand(
                    results,
                    &b.buffer_reserve(
                        BufferSlice::new(operands[0], operands[1], operands[2]),
                        operands[3],
                        shape,
                    ),
                );
            }
            Op::BufferDifference { operands, shape } => {
                let o = self.args(operands);
                let runs = [
                    BufferSlice::new(o[0], o[1], o[2]),
                    BufferSlice::new(o[3], o[4], o[5]),
                ];
                b.buffer_difference(runs, shape)
            }
            Op::BufferRepeat { operands, shape } => {
                let ty = self.object_type(results[0]);
                let o = self.args(operands);
                b.buffer_repeat(ty, o[0], &o[1..], shape)
            }
            Op::BufferRoom { count, shape } => {
                let ty = self.object_type(results[0]);
                b.buffer_room(ty, self.value(count), shape)
            }
            Op::BufferAt {
                buffer,
                start,
                shape,
            } => b.buffer_at(
                BufferPosition::new(self.value(buffer), self.value(start)),
                shape,
            ),
            Op::Keep { value } => {
                b.keep(self.value(value));
                return;
            }
            Op::Claim { value } => {
                b.claim(self.value(value));
                return;
            }
            Op::Release { value } => {
                b.release(self.value(value));
                return;
            }
            Op::BufferField {
                buffer,
                start,
                index,
                shape,
            } => b.buffer_field(
                self.source.class(results[0]),
                shape,
                BufferPosition::new(self.value(buffer), self.value(start)),
                index,
            ),
            Op::CellField { cell, index, shape } => b.cell_field(
                self.source.class(results[0]),
                shape,
                self.value(cell),
                index,
            ),
            Op::Binary { op, left, right } => b.binary_at(
                self.source.class(results[0]),
                op,
                self.value(left),
                self.value(right),
            ),
            Op::Compare {
                relation,
                left,
                right,
            } => b.compare(relation, self.value(left), self.value(right)),
            Op::Load {
                width,
                address,
                offset,
            } => b.load_as(
                width,
                self.value(address),
                offset,
                self.source.class(results[0]),
            ),
            Op::Store {
                width,
                address,
                offset,
                value,
            } => {
                b.store(width, self.value(address), offset, self.value(value));
                return;
            }
            Op::Float { float, operands } => b.float(float, &self.args(operands)),
            Op::Count { count, value } => b.count(count, self.value(value)),
            Op::Truncate { format, value } => b.truncate(format, self.value(value)),
            Op::Block { block, operands } => {
                let Some(value) = b.block(block, &self.args(operands)) else {
                    return;
                };
                value
            }
            Op::Convert { value } => {
                let class = self.source.class(results[0]);
                let value = self.value(value);
                if self.source.fitted.contains(&results[0]) {
                    b.fit_word(class, value)
                } else {
                    b.convert(class, value)
                }
            }
            Op::Shift {
                direction,
                value,
                by,
            } => b.shift(
                self.source.class(results[0]),
                direction,
                self.value(value),
                by,
            ),
            Op::Call { function, args, .. } => {
                return self.stand(results, &b.call(function, &self.args(args)));
            }
            Op::If { .. } | Op::Loop { .. } => unreachable!("a region is walked, not written"),
        };
        self.stands_for(results[0], single);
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
        let mut names: Vec<_> = (0..program.values_count()).map(ValueId::at).collect();
        for (old, kept) in self.0 {
            debug_assert_eq!(
                program.class(old).whole_width(),
                program.class(kept).whole_width()
            );
            names[old.index()] = kept;
        }
        compact(program, &names);
        // The pool contains arguments (including terminators), parameters
        // and results. Only the removed instructions defined renamed values.
        for value in &mut program.operands {
            *value = names[value.index()];
        }
        for entry in &mut program.convertible {
            if let Some(super::program::Convertible::Converted(value)) = entry {
                *value = names[value.index()];
            }
        }
        program
            .fitted
            .retain(|value| names[value.index()] == *value);
    }
}

/// Region IDs need not be in storage order. Translate both ends of each
/// instruction run using the number of survivors before each old position.
fn compact(program: &mut Program, names: &[ValueId]) {
    // A vector alternative refers to the original operands and instruction order.
    program.chunks.clear();
    let mut starts = Vec::with_capacity(program.ops.len() + 1);
    let mut write = 0;
    for read in 0..program.ops.len() {
        starts.push(write);
        let results = program.results[read];
        if let &[value] = program.values(results)
            && names[value.index()] != value
        {
            continue;
        }
        let mut op = program.ops[read];
        rename_inline(&mut op, names);
        program.ops[write] = op;
        program.results[write] = results;
        write += 1;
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

/// Operand runs are renamed together in the program's flat pool.
#[expect(
    clippy::too_many_lines,
    reason = "exhaustive over inline and pooled operands"
)]
fn rename_inline(op: &mut Op, names: &[ValueId]) {
    let rename = |v: &mut ValueId| *v = names[v.index()];
    match op {
        Op::CellTag { cell: value }
        | Op::CellField { cell: value, .. }
        | Op::BufferRoom { count: value, .. }
        | Op::Keep { value }
        | Op::Claim { value }
        | Op::Release { value }
        | Op::Load { address: value, .. }
        | Op::Convert { value }
        | Op::Shift { value, .. }
        | Op::Count { value, .. }
        | Op::Truncate { value, .. }
        | Op::If {
            condition: value, ..
        } => rename(value),
        Op::Binary { left, right, .. }
        | Op::Compare { left, right, .. }
        | Op::BufferField {
            buffer: left,
            start: right,
            ..
        }
        | Op::BufferAt {
            buffer: left,
            start: right,
            ..
        }
        | Op::Store {
            address: left,
            value: right,
            ..
        } => {
            rename(left);
            rename(right);
        }
        Op::Select {
            condition,
            then,
            otherwise,
        } => {
            rename(condition);
            rename(then);
            rename(otherwise);
        }
        Op::Constant { .. }
        | Op::NaturalConstant(_)
        | Op::AddressOf(_)
        | Op::Frame { .. }
        | Op::BufferEmpty { .. }
        | Op::Known(_)
        | Op::Cell { .. }
        | Op::BufferPush { .. }
        | Op::BufferAppend { .. }
        | Op::BufferReplace { .. }
        | Op::BufferMove { .. }
        | Op::BufferPrepend { .. }
        | Op::BufferExtend { .. }
        | Op::BufferConcat { .. }
        | Op::BufferReserve { .. }
        | Op::BufferDifference { .. }
        | Op::BufferRepeat { .. }
        | Op::Call { .. }
        | Op::Block { .. }
        | Op::Float { .. }
        | Op::Loop { .. } => {}
    }
}
