//! Helpers for passes that rewrite machine IR.
//!
//! [`Replacements`] redirects the uses of redundant instructions to other
//! values, and removes the instructions in place. The other values and regions
//! keep their IDs.
//!
//! Passes that change the shape of the program use [`Rebuild`]. It writes a new
//! program with dense IDs. The code here walks every `If` and `Loop`, and maps
//! each value of the old program to its replacement in the new one.
//!
//! A pass implements [`Pass::op`]. If it returns `false`, the instruction is
//! copied. If it returns `true`, the pass has written its own instructions, and
//! has called [`Rebuild::stands_for`] for each old result to say which new
//! value replaces it.
//!
//! A pass that changes function signatures also implements [`Pass::enter`] and
//! [`Pass::exit`], and passes the new declarations to [`rebuild_declared`].

use super::BufferPosition;
use std::cell::Cell;

use barb::index::{Pool, append_range};

use super::model::{Parameter, Reads};
use super::{
    Builder, Class, Definition, Function, FunctionId, Op, Program, Range, RegionId, Terminator,
    ValueId,
};

/// A rewrite that decides what to do with one instruction at a time.
pub(super) trait Pass {
    /// Writes the replacement for an instruction and returns `true`, or returns
    /// `false` to have it copied.
    ///
    /// To delete an instruction, write nothing and map its old results to
    /// values that already exist.
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool;

    /// Called at the start of each region, including loop bodies and branches.
    fn region(&mut self, _id: RegionId) {}

    /// Called at the start of a function's body with its new parameters.
    /// Returns the new value for each of the old parameters.
    ///
    /// The default suits a pass that doesn't change signatures.
    fn enter(
        &mut self,
        _rebuild: &Rebuild<'_>,
        _b: &mut Builder,
        _function: FunctionId,
        params: &[ValueId],
    ) -> Vec<ValueId> {
        params.to_vec()
    }

    /// Writes the end of a region and returns `true`, or returns `false` to
    /// have its terminator copied.
    fn exit(&mut self, _rebuild: &Rebuild<'_>, _b: &mut Builder, _terminator: Terminator) -> bool {
        false
    }
}

/// The function declarations, and the pools that hold their signatures and
/// parameter names.
///
/// A pass that changes signatures builds a new set. Function IDs, names and
/// definitions must stay the same.
pub(super) struct Declarations {
    pub functions: Pool<FunctionId, Function>,
    pub signature: Vec<Class>,
    pub parameters: Vec<Parameter>,
    pub types: super::program::Types,
}

impl Declarations {
    /// Rewrites parameter classes and names together, then the result classes
    /// of returning functions. Both pools keep only the new signatures.
    pub(super) fn map_signatures(
        source: &Program,
        params: impl Fn(
            FunctionId,
            &mut Function,
            &mut super::program::Types,
            &[Class],
            &[Parameter],
        ) -> (Vec<Class>, Vec<Parameter>),
        returns: impl Fn(FunctionId, &mut super::program::Types, &[Class]) -> Vec<Class>,
    ) -> Self {
        let mut declared = Self::of(source);
        declared.signature.clear();
        declared.parameters.clear();
        for id in source.functions.ids() {
            let function = &mut declared.functions[id];
            let classes = source.signature(function.params);
            let names = &source.parameters[function.parameters.range()];
            let (classes, names) = params(id, function, &mut declared.types, classes, names);
            function.params = append_range(&mut declared.signature, &classes);
            function.parameters = append_range(&mut declared.parameters, &names);
            if let super::Returns::Values(range) = function.returns {
                let results = returns(id, &mut declared.types, source.signature(range));
                function.returns =
                    super::Returns::Values(append_range(&mut declared.signature, &results));
            }
        }
        declared
    }

    /// Returns a copy of the declarations of `source`.
    pub(super) fn of(source: &Program) -> Self {
        Self {
            functions: source.functions.clone(),
            signature: source.signature.clone(),
            parameters: source.parameters.clone(),
            types: source.types.clone(),
        }
    }
}

/// The old program, and a map from its values to those of the new one.
pub(super) struct Rebuild<'a> {
    source: &'a Program,
    /// In cells because the builder's region callbacks set most of the entries
    /// while they hold only `&self`.
    values: Vec<Cell<Option<ValueId>>>,
}

/// Rebuilds `source`, giving `pass` each instruction of each body.
///
/// Data, globals, names and function declarations are copied unchanged, and
/// functions keep their IDs. A function without a body is copied as it is.
pub(super) fn rebuild<P: Pass>(source: &Program, pass: &mut P) -> Program {
    rebuild_declared(source, Declarations::of(source), pass)
}

/// Rebuilds `source` with new function declarations.
///
/// Each function keeps its ID and its kind of definition. Its body starts with
/// parameters for the new signature, which are passed to [`Pass::enter`].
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

// Even one extra instruction near the end of a rewrite could otherwise force a
// copy of the entire arena. The slack allows for small expansions.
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

/// Returns `source` with empty bodies.
///
/// Everything that a rebuild keeps is copied. The arenas that it writes again
/// are empty, with room reserved for some of them.
pub(super) fn skeleton(source: &Program, declared: Declarations) -> Program {
    let values = rewrite_capacity(source.values_count());
    let mut output = Program {
        chunks: vec![],
        layout: source.layout,
        word: source.word,
        compared_floats: source.compared_floats,
        runtime_cells: source.runtime_cells,
        runtime_naturals: source.runtime_naturals,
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
        placed: source.placed.emptied(),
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
        termination: super::Termination::Unsaid,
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

    #[must_use]
    /// Returns a rebuild that maps no values yet, for a pass that walks regions
    /// itself.
    pub(super) fn new(source: &'a Program) -> Self {
        Self {
            source,
            values: vec![Cell::new(None); source.values_count()],
        }
    }

    pub(super) const fn source(&self) -> &'a Program {
        self.source
    }

    /// Returns the new value for an old one.
    ///
    /// # Panics
    /// If the old value has no replacement yet. This can't happen in validated
    /// IR, because an operand is always written before it is read.
    #[must_use]
    pub(super) fn value(&self, old: ValueId) -> ValueId {
        self.values[old.index()]
            .get()
            .expect("a value written before it is read")
    }

    /// Records that `new` replaces `old` in the new program.
    pub(super) fn stands_for(&self, old: ValueId, new: ValueId) {
        self.values[old.index()].set(Some(new));
    }

    /// Returns the replacement recorded for `old` so far, if any.
    ///
    /// A pass can map an old value to something else within one region. It
    /// saves the old replacement with this, and restores it with
    /// [`Self::restand`].
    pub(super) fn standing(&self, old: ValueId) -> Option<ValueId> {
        self.values[old.index()].get()
    }

    pub(super) fn restand(&self, old: ValueId, new: Option<ValueId>) {
        self.values[old.index()].set(new);
    }

    /// Returns the new values for a run of old operands.
    #[must_use]
    pub(super) fn args(&self, operands: Range) -> Vec<ValueId> {
        self.renamed(operands).collect()
    }

    fn renamed(&self, operands: Range) -> impl Iterator<Item = ValueId> {
        self.source
            .values(operands)
            .iter()
            .map(|&old| self.value(old))
    }

    /// Resolves a slice of old values in the new program.
    #[must_use]
    pub(super) fn values(&self, old: &[ValueId]) -> Vec<ValueId> {
        old.iter().map(|&value| self.value(value)).collect()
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

    /// Returns the classes that `results` have in the old program.
    #[must_use]
    pub(super) fn classes(&self, results: &[ValueId]) -> Vec<Class> {
        results.iter().map(|&old| self.source.class(old)).collect()
    }

    /// Returns the old classes of the parameters of the loop with this body.
    pub(super) fn held(&self, body: RegionId) -> Vec<Class> {
        self.classes(self.source.params(body))
    }

    /// The initial values viewed as the loop parameters. A pass that reads a
    /// parameter before the loop must use its class even if it starts narrower.
    pub(super) fn started(&self, b: &mut Builder, initial: Range, body: RegionId) -> Vec<ValueId> {
        self.args_as(b, initial, self.source.params(body))
    }

    /// Passes arguments at the classes of the original values they replace.
    pub(super) fn args_as(&self, b: &mut Builder, args: Range, values: &[ValueId]) -> Vec<ValueId> {
        self.source
            .values(args)
            .iter()
            .zip(values)
            .map(|(&arg, &param)| b.convert(self.source.class(param), self.value(arg)))
            .collect()
    }

    /// Writes a region's instructions and its terminator.
    ///
    /// `params` are the new values for the old region's parameters.
    pub(super) fn region<P: Pass>(
        &self,
        b: &mut Builder,
        region: RegionId,
        params: &[ValueId],
        pass: &mut P,
    ) {
        pass.region(region);
        let old = self.source.region(region);
        b.ends(old.termination);
        self.stand(self.source.values(old.params), params);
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

    /// Copies one instruction with its operands renamed. Regions inside it are
    /// walked with `pass`.
    pub(super) fn copy<P: Pass>(&self, b: &mut Builder, op: Op, results: &[ValueId], pass: &mut P) {
        b.in_place_of(self.source.written_at(op, results), |b| {
            self.copied(b, op, results, pass);
        });
    }

    fn copied<P: Pass>(&self, b: &mut Builder, op: Op, results: &[ValueId], pass: &mut P) {
        match op {
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                self.if_(
                    b,
                    self.value(condition),
                    results,
                    then_region,
                    else_region,
                    pass,
                );
            }
            Op::Loop { initial, body } => {
                // Keep the loop's own classes, even if its new starting values
                // are narrower.
                let held = self.held(body);
                let initial = self.args(initial);
                let fresh = b.loop_at(&held, &initial, &self.classes(results), |b, params| {
                    self.region(b, body, params, pass);
                });
                self.stand(results, &fresh);
            }
            plain => self.plainly(b, plain, results),
        }
    }

    pub(super) fn stand(&self, results: &[ValueId], fresh: &[ValueId]) {
        for (&was, &now) in results.iter().zip(fresh) {
            self.stands_for(was, now);
        }
    }

    /// Copies an instruction that holds no region, with its operands renamed.
    ///
    /// # Panics
    /// If the instruction holds a region. Use [`Self::copy`] for those.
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
            // The function's results may have other classes in the new program,
            // so `call` takes them from its declaration.
            Op::Call { function, args, .. } => {
                return self.stand(results, b.call_from(function, self.renamed(args)));
            }
            Op::If { .. } | Op::Loop { .. } => unreachable!("a region is walked, not written"),
            _ => return self.verbatim(b, op, results),
        };
        self.stands_for(results[0], single);
    }

    /// Writes `op` with its operands renamed. Its results keep their classes,
    /// except that a buffer that extends another one takes that buffer's class.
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
        if let &[old] = results {
            let class = extended.unwrap_or_else(|| self.source.class(old));
            self.stands_for(old, b.push_one(op, class));
            return;
        }
        let classes = results.iter().enumerate().map(|(at, &old)| match extended {
            Some(buffer) if at == 0 => buffer,
            _ => self.source.class(old),
        });
        let fresh = b.write(op, classes);
        self.stand(results, b.values(fresh));
    }

    /// Writes an `if` whose arms are two regions of the old program. A pass can
    /// swap the arms by passing the regions in the other order.
    pub(super) fn if_<P: Pass>(
        &self,
        b: &mut Builder,
        condition: ValueId,
        results: &[ValueId],
        then_region: RegionId,
        else_region: RegionId,
        pass: &mut P,
    ) {
        // Both arms need the pass mutably, but `b.branch` builds them one after
        // the other, so they never borrow it at the same time.
        let pass = std::cell::RefCell::new(pass);
        let op = b.branch(
            condition,
            |b| {
                let mut pass = pass.borrow_mut();
                self.region(b, then_region, &[], &mut **pass);
            },
            |b| {
                let mut pass = pass.borrow_mut();
                self.region(b, else_region, &[], &mut **pass);
            },
        );
        let fresh = b.write(op, results.iter().map(|&old| self.source.class(old)));
        self.stand(results, b.values(fresh));
    }

    /// Writes a terminator with its values renamed.
    pub(super) fn exit(&self, b: &mut Builder, terminator: Terminator) {
        b.leave_as(terminator, self.renamed(terminator.values));
    }
}

/// Each pair redirects reads to a value of the same width. Record a
/// replacement before any other pair that uses it. Only `apply` also drops
/// the defining instructions, which must then be pure with one result.
#[derive(Default)]
pub(super) struct Replacements(Vec<(ValueId, ValueId)>);

impl Replacements {
    pub(super) fn record(&mut self, old: ValueId, kept: ValueId) {
        self.0.push((old, kept));
    }

    /// Redirect uses while leaving definitions in place. A call can still
    /// produce a result that its caller already has in another value.
    pub(super) fn redirect(self, program: &mut Program) {
        if self.0.is_empty() {
            return;
        }
        let names = self.names(program);
        rename(program, &names);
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

    /// Applies the replacements, and removes exactly the instructions that
    /// `dropped` marks.
    ///
    /// The values that the removed instructions wrote keep their IDs until
    /// [`drop_unwritten`] runs.
    pub(super) fn apply_without(self, program: &mut Program, dropped: &[bool]) {
        if dropped.contains(&true) {
            compact(program, dropped);
        }
        if !self.0.is_empty() {
            let names = self.names(program);
            rename(program, &names);
        }
    }

    /// Returns the new name of each value. If the value to use was itself
    /// replaced by an earlier pair, its replacement is used.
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
    let redirect = |value: &mut ValueId| *value = names[value.index()];
    let mut run = |values: Range| {
        program.operands[values.range()]
            .iter_mut()
            .for_each(redirect);
    };
    for op in &mut program.ops {
        match op.reads() {
            Reads::Inline(values) => values.into_iter().flatten().for_each(redirect),
            Reads::Run(values) => run(*values),
        }
    }
    for region in &program.regions {
        if let Some(end) = region.terminator {
            run(end.values);
        }
    }
    for entry in &mut program.convertible {
        if let Some(super::program::Convertible::Converted(value)) = entry {
            redirect(value);
        }
    }
    program
        .fitted
        .retain(|value| names[value.index()] == *value);
}

/// Removes the values that no parameter or instruction writes any more, and
/// renumbers the others in the same order.
///
/// A target reads the class of every value in the program, so values that are
/// gone must not be listed.
pub(crate) fn drop_unwritten(program: &mut Program) {
    let written = written(program);
    if !written.contains(&false) {
        return;
    }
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
    program.placed.values.retain(|_| held.next() == Some(&true));
    let mut held = written.iter();
    program.convertible.retain(|_| held.next() == Some(&true));
    for entry in &mut program.convertible {
        if let Some(super::program::Convertible::Converted(from)) = *entry {
            *entry = place(from).map(super::program::Convertible::Converted);
        }
    }
    program.fitted = program.fitted.iter().copied().filter_map(place).collect();
}

/// Returns, for each value, whether a parameter or an instruction writes it.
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

/// Stores the operands again with `name` applied to each value. Runs that
/// nothing refers to are left out.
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

/// Removes the instructions that `dropped` marks.
///
/// Regions needn't be stored in the order of their IDs. Each region's run is
/// therefore updated on its own, from the number of remaining instructions
/// before each old position.
fn compact(program: &mut Program, dropped: &[bool]) {
    // Chunks refer to the original operands and instruction order.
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
