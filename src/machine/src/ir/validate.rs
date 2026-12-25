//! Invariants checked before a target consumes machine IR.

use super::model::{
    Binary, Class, Definition, Exit, Function, FunctionId, Op, Origin, Range, RegionId, Returns,
    ShapeId, Symbol, Terminator, ValueId, Width,
};
use super::program::{Convertible, Program};
use super::{Alignment, Slot};
use barb::index::{Id, Pool};

/// [`validate`] between two passes, where a failure names the pass that
/// broke the program. A release build skips it: what a target is given is
/// validated whole, and that is the check that keeps wrong code out of an image.
///
/// # Errors
///
/// As [`validate`], in a build with debug assertions.
pub(crate) fn validate_between_passes(program: &Program) -> Result<(), String> {
    if cfg!(debug_assertions) {
        validate(program)
    } else {
        Ok(())
    }
}

/// Check pool references, lexical SSA scope, and operation/control-flow
/// classes.
///
/// Narrow values may flow to wider consumers according to [`Class::fits`].
/// This is a structural check, not a proof of arithmetic bounds or memory
/// safety.
///
/// # Errors
///
/// Names the first disagreement found, without indexing an unchecked pool
/// reference.
pub fn validate(program: &Program) -> Result<(), String> {
    pools(program)?;
    let Some(entry) = program.functions.get(program.entry()) else {
        return Err("missing entry function".into());
    };
    if entry.body().is_none()
        || !matches!(entry.returns, Returns::Values(_))
        || program.signature(entry.returns.classes()) != [Class::Word]
    {
        return Err("entry must have a body and return one word".into());
    }
    let mut checker = Checker {
        program,
        defined: vec![false; program.classes.len()],
        visible: vec![false; program.classes.len()],
        entered: Vec::new(),
        regions: vec![false; program.regions.len()],
        ops: vec![false; program.ops.len()],
    };
    for (id, function) in program.functions.iter_enumerated() {
        checker
            .function(function, id == program.entry())
            .map_err(|error| format!("{} {error}", program.name(function.name)))?;
    }
    // A release build validates only what a target is given, which holds no
    // cell or buffer: a walk for their types would find none.
    if cfg!(debug_assertions) {
        super::types::check(program)?;
    }
    Ok(())
}

/// That only a frame operation, a frame address moved by a number of bytes,
/// or a construct passing one on makes a frame address.
fn frame_from(program: &Program, op: &Op, results: &[ValueId]) -> Result<(), String> {
    let makes = match *op {
        Op::Frame { .. } | Op::Select { .. } | Op::If { .. } | Op::Loop { .. } => true,
        Op::Binary { op, .. } => matches!(op, Binary::Add | Binary::Sub),
        _ => false,
    };
    if !makes && results.iter().any(|&value| program.class(value).is_frame()) {
        return Err(format!("{op:?} makes a frame address"));
    }
    Ok(())
}

fn slice<T>(pool: &[T], range: Range) -> Result<&[T], String> {
    let start = usize::try_from(range.start()).map_err(|_| "pool offset overflow")?;
    let end = start
        .checked_add(range.len())
        .ok_or("pool range overflow")?;
    pool.get(start..end)
        .ok_or_else(|| "invalid pool range".into())
}

/// Validate pool references before indexed access, which assumes every ID is
/// valid.
fn pools(p: &Program) -> Result<(), String> {
    let refs = References(p);
    refs.declarations()?;
    refs.shapes()?;
    for span in &p.spans {
        let blob = match span.origin {
            Origin::Data => &p.data,
            Origin::Globals => &p.globals,
        };
        let start = usize::try_from(span.start).map_err(|_| "datum offset overflow")?;
        let len = usize::try_from(span.len).map_err(|_| "datum length overflow")?;
        slice(blob, Range::of(start, len))?;
    }
    if p.ops.len() != p.results.len() {
        return Err("operation and result pools have different lengths".into());
    }
    for &results in &p.results {
        refs.values(results)?;
    }
    for region in &p.regions {
        refs.values(region.params)?;
        slice(&p.ops, region.ops)?;
        if let Some(terminator) = region.terminator {
            refs.values(terminator.values)?;
        }
    }
    for op in &p.ops {
        refs.op(*op)?;
    }
    Ok(())
}

fn reference<I: Id, T>(pool: &Pool<I, T>, id: I, what: &str) -> Result<(), String> {
    pool.get(id)
        .map(|_| ())
        .ok_or_else(|| format!("invalid {what} reference"))
}

struct References<'a>(&'a Program);

impl References<'_> {
    /// The object must supply exactly one leaf per shape entry.
    fn known(&self, id: super::KnownId) -> Result<(), String> {
        let p = self.0;
        reference(&p.known.pool, id, "known object")?;
        let known = &p.known.pool[id];
        reference(&p.shapes, known.shape, "shape")?;
        let per = p.shaped(known.shape).len();
        let count = usize::try_from(known.count).expect("a count fits");
        if known.leaves.len() != per * count || (known.tag.is_some() && count != 1) {
            return Err("a known object's leaves do not fill its shape".into());
        }
        for (at, leaf) in known.leaves.iter().enumerate() {
            let class = p.shaped(known.shape)[at % per.max(1)];
            let fits = match leaf {
                super::KnownLeaf::Object(object) => {
                    reference(&p.known.pool, object, "known object")?;
                    let tagged = p.known.pool[object].tag.is_some();
                    (class.is_cell() && tagged) || (class.is_buffer() && !tagged)
                }
                super::KnownLeaf::Natural(_) => class == Class::Natural,
                super::KnownLeaf::Number(_) => !class.is_object() && class != Class::Address,
            };
            if !fits {
                return Err(format!("a known object's leaf {at} is not of its class"));
            }
        }
        Ok(())
    }

    fn value(&self, id: ValueId) -> Result<(), String> {
        reference(&self.0.classes, id, "value")
    }

    fn values(&self, range: Range) -> Result<(), String> {
        for &id in slice(&self.0.operands, range)? {
            self.value(id)?;
        }
        Ok(())
    }

    fn region(&self, id: RegionId) -> Result<(), String> {
        reference(&self.0.regions, id, "region")
    }

    fn symbol(&self, id: Symbol) -> Result<&str, String> {
        let range = self.0.symbols.get(id).ok_or("invalid symbol reference")?;
        std::str::from_utf8(slice(&self.0.names, *range)?).map_err(|_| "invalid name text".into())
    }

    fn declarations(&self) -> Result<(), String> {
        let p = self.0;
        for function in &p.functions {
            let name = self.symbol(function.name)?;
            if matches!(function.definition, Definition::Declared(_)) {
                return Err(format!("function `{name}` has not been defined"));
            }
            let params = slice(&p.signature, function.params)?;
            if params.contains(&Class::Frame(Slot::Own)) {
                return Err(format!(
                    "function `{name}` takes its own frame slot, where a parameter borrows one"
                ));
            }
            let names = slice(&p.parameters, function.parameters)?;
            if params.len() != names.len() {
                return Err(format!(
                    "function `{name}` has the wrong number of parameter names"
                ));
            }
            for parameter in names {
                self.symbol(parameter.name)?;
            }
            if slice(&p.signature, function.returns.classes())?
                .iter()
                .any(|class| class.is_frame())
            {
                return Err(format!(
                    "function `{name}` returns a frame address, which outlives its frame"
                ));
            }
            if let Some(body) = function.body() {
                self.region(body)?;
            }
        }
        Ok(())
    }

    fn shapes(&self) -> Result<(), String> {
        let p = self.0;
        for shape in &p.shapes {
            if slice(&p.shaped, *shape)?
                .iter()
                .any(|class| class.is_frame())
            {
                return Err("a cell or buffer holds a frame address".into());
            }
        }
        Ok(())
    }

    fn datum(&self, id: super::model::DataId) -> Result<&super::model::Span, String> {
        self.0
            .spans
            .get(id)
            .ok_or_else(|| "invalid datum reference".into())
    }

    fn natural_datum(&self, id: super::model::DataId) -> Result<(), String> {
        if self.datum(id)?.origin != Origin::Data {
            return Err("natural constant must use immutable data".into());
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive operation dispatch keeps each operand reference check adjacent"
    )]
    fn op(&self, op: Op) -> Result<(), String> {
        let p = self.0;
        match op {
            Op::Constant { .. } | Op::Frame { .. } => {}
            Op::BufferEmpty { shape } => reference(&p.shapes, shape, "shape")?,
            Op::Known(id) => self.known(id)?,
            Op::NaturalConstant(id) => self.natural_datum(id)?,
            Op::AddressOf(id) => return self.datum(id).map(|_| ()),
            Op::Cell { fields, shape, .. } => {
                reference(&p.shapes, shape, "shape")?;
                self.values(fields)?;
            }
            Op::CellTag { cell } => self.value(cell)?,
            Op::CellField { cell, shape, .. } => {
                reference(&p.shapes, shape, "shape")?;
                self.value(cell)?;
            }
            Op::BufferField { shape, .. } | Op::BufferAt { shape, .. }
                if p.shapes.get(shape).is_none() =>
            {
                return Err("invalid shape reference".into());
            }
            Op::BufferRoom { count, shape } => {
                reference(&p.shapes, shape, "shape")?;
                self.value(count)?;
            }
            Op::Select {
                condition,
                then,
                otherwise,
            } => {
                self.value(condition)?;
                self.value(then)?;
                self.value(otherwise)?;
            }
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
                self.value(left)?;
                self.value(right)?;
            }
            Op::Load { address: value, .. }
            | Op::Convert { value, .. }
            | Op::Shift { value, .. }
            | Op::Count { value, .. }
            | Op::SwapBytes { value, .. }
            | Op::Truncate { value, .. }
            | Op::Keep { value }
            | Op::Claim { value }
            | Op::Release { value } => self.value(value)?,
            Op::Call { function, args, .. } => {
                reference(&p.functions, function, "function")?;
                self.values(args)?;
            }
            Op::BufferPush { operands, shape }
            | Op::BufferAppend { operands, shape }
            | Op::BufferReplace { operands, shape }
            | Op::BufferMove { operands, shape }
            | Op::BufferPrepend { operands, shape }
            | Op::BufferExtend { operands, shape }
            | Op::BufferConcat {
                operands, shape, ..
            }
            | Op::BufferReserve { operands, shape }
            | Op::BufferDifference { operands, shape }
            | Op::BufferRepeat { operands, shape } => {
                reference(&p.shapes, shape, "shape")?;
                self.values(operands)?;
            }
            Op::Float { operands, .. } | Op::Block { operands, .. } => self.values(operands)?,
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                self.value(condition)?;
                self.region(then_region)?;
                self.region(else_region)?;
            }
            Op::Loop { initial, body } => {
                self.values(initial)?;
                self.region(body)?;
            }
        }
        Ok(())
    }
}

struct Context<'a> {
    returns: Option<&'a [Class]>,
    yields: Option<&'a [Class]>,
    // These classes belong to the nearest enclosing loop.
    loops: Option<LoopSignature<'a>>,
    /// The entry's return ends the program, so it has no caller to become.
    entry: bool,
}

#[derive(Clone, Copy)]
struct LoopSignature<'a> {
    carried: &'a [Class],
    results: &'a [Class],
}

/// Transfers to enclosing constructs can coexist on different paths.
#[derive(Clone, Copy, Default)]
struct Transfers {
    yields: bool,
    breaks: bool,
}

impl Transfers {
    const fn merge(&mut self, other: Self) {
        self.yields |= other.yields;
        self.breaks |= other.breaks;
    }
}

struct Flow {
    next: bool,
    transfers: Transfers,
}

impl Flow {
    const NEXT: Self = Self {
        next: true,
        transfers: Transfers {
            yields: false,
            breaks: false,
        },
    };
}

struct Checker<'a> {
    program: &'a Program,
    // Definitions must be unique across the program. Visibility is lexical.
    defined: Vec<bool>,
    visible: Vec<bool>,
    entered: Vec<ValueId>,
    regions: Vec<bool>,
    ops: Vec<bool>,
}

impl Checker<'_> {
    fn function(&mut self, function: &Function, entry: bool) -> Result<(), String> {
        super::contract::check(self.program, function)?;
        let Some(body) = function.body() else {
            return Ok(());
        };
        let p = self.program;
        if !p
            .values(p.region(body).params)
            .iter()
            .map(|&v| p.class(v))
            .eq(p.signature(function.params).iter().copied())
        {
            return Err("function and body parameters disagree".into());
        }
        let slots = super::FrameLayout::of(p, body).bytes();
        if slots > super::FRAME_LIMIT {
            return Err(format!(
                "has {slots} bytes of frame slots, more than the {} a frame may have",
                super::FRAME_LIMIT
            ));
        }
        let context = Context {
            returns: match function.returns {
                Returns::Never => None,
                Returns::Values(classes) => Some(p.signature(classes)),
            },
            yields: None,
            loops: None,
            entry,
        };
        self.region(body, &context).map(|_| ())
    }

    fn define(&mut self, value: ValueId) -> Result<(), String> {
        if std::mem::replace(&mut self.defined[value.index()], true) {
            return Err(format!("defines {value:?} twice"));
        }
        self.visible[value.index()] = true;
        self.entered.push(value);
        Ok(())
    }

    fn read(&self, value: ValueId) -> Result<Class, String> {
        if !self.visible[value.index()] {
            return Err(format!(
                "reads {value:?} before it is available in this scope"
            ));
        }
        Ok(self.program.class(value))
    }

    fn require(&self, value: ValueId, expected: Class) -> Result<(), String> {
        let actual = self.read(value)?;
        if !self.program.fits(actual, expected) {
            return Err(format!("{actual:?} read as {expected:?}"));
        }
        Ok(())
    }

    fn classes(&self, values: &[ValueId]) -> Vec<Class> {
        values.iter().map(|&v| self.program.class(v)).collect()
    }

    fn check_arguments(
        &self,
        values: &[ValueId],
        expected: &[Class],
        what: &str,
    ) -> Result<(), String> {
        if values.len() != expected.len() {
            return Err(format!(
                "{what}: expected {} values, found {}",
                expected.len(),
                values.len()
            ));
        }
        for (&value, &class) in values.iter().zip(expected) {
            self.require(value, class)
                .map_err(|error| format!("{what}: {error}"))?;
        }
        Ok(())
    }

    fn one(&self, results: &[ValueId]) -> Result<Class, String> {
        let [result] = results else {
            return Err("operation must have one result".into());
        };
        Ok(self.program.class(*result))
    }

    fn results(&self, results: &[ValueId], expected: &[Class]) -> Result<(), String> {
        let found = self.classes(results);
        if found != expected {
            return Err(format!(
                "operation results {found:?}, expected {expected:?}"
            ));
        }
        Ok(())
    }

    fn region(&mut self, id: RegionId, context: &Context<'_>) -> Result<Transfers, String> {
        if std::mem::replace(&mut self.regions[id.index()], true) {
            return Err(format!("region {id:?} is cyclic or has multiple owners"));
        }
        let p = self.program;
        let region = p.region(id);
        let mark = self.entered.len();
        for &param in p.values(region.params) {
            self.define(param)?;
        }
        let mut flow = self.instructions(region.ops, context)?;
        match (flow.next, region.terminator) {
            (true, Some(terminator)) => {
                self.terminator(terminator, context)?;
                flow.transfers.merge(Transfers {
                    yields: terminator.exit == Exit::Yield,
                    breaks: terminator.exit == Exit::Break,
                });
            }
            (false, None) => {}
            (true, None) => return Err("region can fall through but has no terminator".into()),
            (false, Some(_)) => return Err("region does not come back but has a terminator".into()),
        }
        for value in self.entered.drain(mark..) {
            self.visible[value.index()] = false;
        }
        Ok(flow.transfers)
    }

    fn instructions(&mut self, ops: Range, context: &Context<'_>) -> Result<Flow, String> {
        let p = self.program;
        let mut flow = Flow::NEXT;
        for at in ops.range() {
            if std::mem::replace(&mut self.ops[at], true) {
                return Err("instruction has multiple region owners".into());
            }
            if !flow.next {
                return Err("instruction follows control flow that does not come back".into());
            }
            let results = p.values(p.results[at]);
            frame_from(p, &p.ops[at], results)?;
            let next = self.instruction(&p.ops[at], results, context)?;
            flow.next = next.next;
            flow.transfers.merge(next.transfers);
            for &result in results {
                self.define(result)?;
            }
        }
        Ok(flow)
    }

    fn terminator(&self, terminator: Terminator, context: &Context<'_>) -> Result<(), String> {
        if let Exit::TailCall(function) = terminator.exit {
            return self.tail_call(function, terminator.values, context);
        }
        let expected = match terminator.exit {
            Exit::Return => context.returns,
            Exit::Yield => context.yields,
            Exit::Continue => context.loops.map(|signature| signature.carried),
            Exit::Break => context.loops.map(|signature| signature.results),
            Exit::TailCall(_) => unreachable!("checked above"),
        }
        .ok_or_else(|| format!("{:?} has no enclosing receiver", terminator.exit))?;
        self.check_arguments(
            self.program.values(terminator.values),
            expected,
            &format!("{:?}", terminator.exit),
        )
    }

    #[expect(
        clippy::too_many_lines,
        reason = "exhaustive operation validation keeps each result and operand contract adjacent"
    )]
    fn instruction(
        &mut self,
        op: &Op,
        results: &[ValueId],
        context: &Context<'_>,
    ) -> Result<Flow, String> {
        match *op {
            // Null is a valid address constant.
            Op::Constant { .. } => {
                if self.one(results)?.is_object() {
                    return Err("a managed value cannot be fabricated by a scalar constant".into());
                }
            }
            Op::Cell { fields, shape, .. } => {
                self.shaped(self.program.values(fields), shape)?;
                self.object(results, Class::is_cell)?;
            }
            Op::CellTag { cell } => {
                self.require_object(cell, Class::is_cell)?;
                self.results(results, &[Class::Word])?;
            }
            Op::CellField {
                cell, index, shape, ..
            } => {
                self.require_object(cell, Class::is_cell)?;
                self.leaf(results, index, shape)?;
            }
            Op::BufferEmpty { .. } => {
                self.object(results, Class::is_buffer)?;
            }
            Op::Known(id) => {
                if self.program.known(id).tag.is_some() {
                    self.object(results, Class::is_cell)?;
                } else {
                    self.object(results, Class::is_buffer)?;
                }
            }
            Op::BufferPush { operands, shape } | Op::BufferAppend { operands, shape } => {
                let operands = self.program.values(operands);
                let Some((sequence, fields)) = operands.split_first_chunk::<3>() else {
                    return Err("a push names no sequence".into());
                };
                let buffer = self.sequence(*sequence)?;
                self.shaped(fields, shape)?;
                self.results(results, &[buffer, Class::Word])?;
            }
            Op::BufferReplace { operands, shape } => {
                let operands = self.program.values(operands);
                let Some((sequence, rest)) = operands.split_first_chunk::<3>() else {
                    return Err("a replacement names no sequence".into());
                };
                let Some((index, fields)) = rest.split_first() else {
                    return Err("a replacement names no index".into());
                };
                let buffer = self.sequence(*sequence)?;
                self.length(*index)?;
                self.shaped(fields, shape)?;
                self.results(results, &[buffer, Class::Word])?;
            }
            Op::BufferMove { operands, .. } => {
                let operands = self.program.values(operands);
                let Ok(moved) = <[ValueId; 6]>::try_from(operands) else {
                    return Err("a move names a sequence and three counts".into());
                };
                let buffer = self.sequence([moved[0], moved[1], moved[2]])?;
                for count in &moved[3..] {
                    self.length(*count)?;
                }
                self.results(results, &[buffer, Class::Word])?;
            }
            Op::BufferReserve { operands, .. } => {
                let operands = self.program.values(operands);
                let Ok(reserved) = <[ValueId; 4]>::try_from(operands) else {
                    return Err("a reservation names a sequence and a count".into());
                };
                let buffer = self.sequence([reserved[0], reserved[1], reserved[2]])?;
                self.length(reserved[3])?;
                self.results(results, &[buffer, Class::Word])?;
            }
            Op::BufferPrepend { operands, .. } | Op::BufferExtend { operands, .. } => {
                let operands = self.program.values(operands);
                let Ok(both) = <[ValueId; 6]>::try_from(operands) else {
                    return Err("a prepend names two sequences".into());
                };
                let buffer = self.sequence([both[0], both[1], both[2]])?;
                let other = self.sequence([both[3], both[4], both[5]])?;
                if !self.program.fits(other, buffer) {
                    return Err("two sequences joined are of different types".into());
                }
                self.results(results, &[buffer, Class::Word])?;
            }
            Op::BufferConcat {
                operands,
                shape,
                format,
                ..
            } => {
                self.concat(operands, shape, format, results)?;
            }
            Op::BufferField {
                buffer,
                start,
                index,
                shape,
            } => {
                self.require_object(buffer, Class::is_buffer)?;
                self.length(start)?;
                self.leaf(results, index, shape)?;
            }
            Op::BufferRoom { count, .. } => {
                self.length(count)?;
                self.object(results, Class::is_buffer)?;
            }
            Op::BufferAt { buffer, start, .. } => {
                self.require_object(buffer, Class::is_buffer)?;
                self.length(start)?;
                self.results(results, &[Class::Address])?;
            }
            Op::BufferRepeat { operands, shape } => {
                let operands = self.program.values(operands);
                let Some((&count, fields)) = operands.split_first() else {
                    return Err("a repeat names a count".into());
                };
                self.length(count)?;
                // A natural's zero is the zero word, repeated as a scalar.
                let zero_natural = matches!(fields, &[field] if self.read(field)? == Class::ZERO)
                    && self.program.shaped(shape) == [Class::Natural];
                if !zero_natural {
                    self.shaped(fields, shape)?;
                }
                if fields
                    .iter()
                    .any(|&field| super::ownership::managed(self.program.class(field)))
                {
                    return Err("a repeated element holds only scalars".into());
                }
                self.object(results, Class::is_buffer)?;
            }
            Op::BufferDifference { operands, .. } => {
                let operands = self.program.values(operands);
                let Ok(both) = <[ValueId; 6]>::try_from(operands) else {
                    return Err("a difference names two sequences".into());
                };
                let buffer = self.sequence([both[0], both[1], both[2]])?;
                if self.sequence([both[3], both[4], both[5]])? != buffer {
                    return Err("two sequences compared are of different types".into());
                }
                self.results(results, &[Class::Word])?;
            }
            Op::Keep { value } => {
                if self.read(value)?.is_frame() {
                    return Err("a frame address is kept by its frame, not by a keep".into());
                }
                self.results(results, &[])?;
            }
            Op::Claim { value } | Op::Release { value } => {
                if !matches!(
                    self.read(value)?,
                    Class::Natural | Class::Cell(_) | Class::Buffer(_)
                ) {
                    return Err("a claim is to a natural, cell or buffer".into());
                }
                self.results(results, &[])?;
            }
            Op::Convert { value } => {
                let class = self.one(results)?;
                self.conversion(value, class)?;
            }
            Op::NaturalConstant(_) => self.results(results, &[Class::Natural])?,
            Op::AddressOf(_) => self.results(results, &[Class::Address])?,
            Op::Frame { bytes, align } => self.frame(bytes, align, results)?,
            Op::Select {
                condition,
                then,
                otherwise,
            } => self.select(condition, [then, otherwise], results)?,
            Op::Binary { left, right, .. } if self.is_frame(results) => {
                self.frame_offset(left, right, results)?;
            }
            Op::Binary {
                op: Binary::Monus,
                left,
                right,
            } => self.monus(left, right, results)?,
            // The shift count need not have the value's class.
            Op::Binary {
                op: op @ (Binary::ShiftUp | Binary::ShiftDown),
                left,
                right,
            } => {
                self.shifted(left, right, results)?;
                if op == Binary::ShiftDown {
                    self.shifted_down_within(right, results)?;
                }
            }
            Op::Binary {
                op: Binary::Div | Binary::Mod,
                left,
                right,
            } => self.divided(left, right, results)?,
            Op::Binary { left, right, .. } => self.binary(left, right, results)?,
            Op::Shift { value, by, .. } => self.shift(value, by, results)?,
            Op::Float { float, operands } => self.float(float, operands, results)?,
            Op::Count { count, value } => self.count(count, value, results)?,
            Op::SwapBytes { bits, value } => self.swap_bytes(bits, value, results)?,
            Op::Truncate { format, value } => self.truncate(format, value, results)?,
            Op::Compare {
                relation: super::Relation::FloatNotAbove(format),
                left,
                right,
            } => {
                self.require(left, Class::fixed(format.bits()))?;
                self.require(right, Class::fixed(format.bits()))?;
                self.results(results, &[Class::Word])?;
            }
            Op::Compare { left, right, .. } => {
                self.comparison(left, right)?;
                self.results(results, &[Class::Word])?;
            }
            Op::Load { width, address, .. } => {
                self.width(width)?;
                self.address(address)?;
                // Even a byte load zero-extends to the width of a word.
                let class = self.program.class(results[0]);
                let loaded = if width == Width::Bits64 {
                    Class::fixed(64)
                } else {
                    Class::Word
                };
                if matches!(class, Class::Bounded(_)) && class.fits(loaded, self.program.word()) {
                    self.results(results, &[class])?;
                } else {
                    self.results(results, &[Class::Word])?;
                }
            }
            Op::Store {
                width,
                address,
                value,
                ..
            } => {
                self.width(width)?;
                self.store(width, address, value)?;
                self.results(results, &[])?;
            }
            Op::Block { block, operands } => {
                let operands = self.program.values(operands);
                self.check_arguments(operands, &block.operand_classes(), "a block operation")?;
                self.results(results, block.result().as_slice())?;
            }
            Op::Call { function, .. } => {
                self.call(*op, results)?;
                return Ok(Flow {
                    next: self.program.functions[function].returns != Returns::Never,
                    ..Flow::NEXT
                });
            }
            Op::If { .. } | Op::Loop { .. } => return self.control(*op, results, context),
        }
        Ok(Flow::NEXT)
    }

    #[expect(
        clippy::too_many_lines,
        reason = "two structured receivers, with class and continuation checks"
    )]
    fn control(
        &mut self,
        op: Op,
        results: &[ValueId],
        context: &Context<'_>,
    ) -> Result<Flow, String> {
        let p = self.program;
        match op {
            Op::If {
                condition,
                then_region,
                else_region,
            } => {
                self.require(condition, Class::Word)?;
                let yields = self.classes(results);
                let inner = Context {
                    yields: Some(&yields),
                    ..*context
                };
                let mut transfers = Transfers::default();
                for branch in [then_region, else_region] {
                    if !p.values(p.region(branch).params).is_empty() {
                        return Err("branch region cannot have parameters".into());
                    }
                    transfers.merge(self.region(branch, &inner)?);
                }
                // A yield reaches the branch continuation. A break leaves its
                // enclosing loop.
                Ok(Flow {
                    next: transfers.yields,
                    transfers: Transfers {
                        breaks: transfers.breaks,
                        yields: false,
                    },
                })
            }
            Op::Loop { initial, body } => {
                let carried = self.classes(p.values(p.region(body).params));
                self.check_arguments(p.values(initial), &carried, "loop initial values")?;
                let result_classes = self.classes(results);
                let inner = Context {
                    returns: context.returns,
                    entry: context.entry,
                    yields: None,
                    loops: Some(LoopSignature {
                        carried: &carried,
                        results: &result_classes,
                    }),
                };
                let transfers = self.region(body, &inner)?;
                // Only a break from this loop reaches its continuation.
                Ok(Flow {
                    next: transfers.breaks,
                    ..Flow::NEXT
                })
            }
            _ => unreachable!("only structured control"),
        }
    }

    fn call(&self, op: Op, results: &[ValueId]) -> Result<(), String> {
        let p = self.program;
        let Op::Call { function, args, .. } = op else {
            unreachable!("only calls")
        };
        if function == p.entry() {
            return Err("calls the logical entry, which only the target may enter".into());
        }
        let callee = &p.functions[function];
        let what = format!("calls `{}`", p.name(callee.name));
        let (args, params) = (p.values(args), p.signature(callee.params));
        // The callee borrows the caller's own slots.
        let lent: Vec<Class> = (args.iter().zip(params))
            .map(|(&arg, &param)| match (p.class(arg), param) {
                (Class::Frame(Slot::Own), Class::Frame(Slot::Borrowed)) => Class::Frame(Slot::Own),
                _ => param,
            })
            .chain(params.iter().skip(args.len()).copied())
            .collect();
        self.check_arguments(args, &lent, &what)?;
        self.results(results, p.signature(callee.returns.classes()))
    }

    /// The callee returns to the caller's caller, so it must return what the
    /// caller does, or never return.
    fn tail_call(
        &self,
        function: FunctionId,
        args: Range,
        context: &Context<'_>,
    ) -> Result<(), String> {
        let p = self.program;
        reference(&p.functions, function, "function")?;
        let callee = &p.functions[function];
        let what = format!("tail-calls `{}`", p.name(callee.name));
        if context.entry || function == p.entry() {
            return Err(format!("{what} from or to the logical entry"));
        }
        if callee.definition == Definition::External {
            return Err(format!("{what}, which is external"));
        }
        let returns = match callee.returns {
            Returns::Never => true,
            Returns::Values(classes) => context.returns == Some(p.signature(classes)),
        };
        if !returns {
            return Err(format!("{what}, which returns other than its caller"));
        }
        if p.values(args)
            .iter()
            .any(|&arg| p.class(arg) == Class::Frame(Slot::Own))
        {
            return Err(format!("{what}, lending a slot of the frame it leaves"));
        }
        self.check_arguments(p.values(args), p.signature(callee.params), &what)
    }

    fn length(&self, len: ValueId) -> Result<(), String> {
        let class = self.read(len)?;
        if class.fits(Class::Word, self.program.word()) {
            Ok(())
        } else {
            Err(format!("a buffer length must fit a word, not {class:?}"))
        }
    }

    fn conversion(&self, value: ValueId, class: Class) -> Result<(), String> {
        let from = self.read(value)?;
        if from.is_frame() || class.is_frame() {
            return Err(format!(
                "a conversion from {from:?} to {class:?}: a frame address is never converted"
            ));
        }
        if !(from.is_number() && class.is_number()
            || from == class
            || matches!(
                (from, class),
                (Class::Address, Class::Word) | (Class::Word, Class::Address)
            ))
        {
            return Err(format!("invalid conversion from {from:?} to {class:?}"));
        }
        Ok(())
    }

    fn shifted(&self, value: ValueId, by: ValueId, results: &[ValueId]) -> Result<(), String> {
        let [result] = results else {
            return Err("a shift must have one result".into());
        };
        let result_class = self.program.class(*result);
        if !result_class.is_number() || !self.read(by)?.is_number() {
            return Err("a shift is of a number, by a number".into());
        }
        self.require(value, result_class)
    }

    /// A machine shifts down by a count modulo the width it holds the value
    /// in, where the IR answers zero, so once a program is laid out for one,
    /// a count read at run time is below that width; `expand_shifts` makes it
    /// so.
    fn shifted_down_within(&self, by: ValueId, results: &[ValueId]) -> Result<(), String> {
        let class = self.program.class(results[0]);
        let Some(layout) = self.program.layout else {
            return Ok(());
        };
        if class == Class::Natural {
            return Ok(());
        }
        let word = layout.word_bits;
        let held = class.width().unwrap_or(word).div_ceil(word).max(1) * word;
        let most = self.read(by)?.facts().and_then(|facts| facts.high);
        if most.is_none_or(|most| most >= u64::from(held)) {
            return Err(format!(
                "a shift down by a count that may reach the {held} bits it is held in"
            ));
        }
        Ok(())
    }

    fn binary(&self, left: ValueId, right: ValueId, results: &[ValueId]) -> Result<(), String> {
        let [result] = results else {
            return Err("binary operation must have one result".into());
        };
        let result_class = self.program.class(*result);
        if !result_class.is_number() {
            return Err("arithmetic result must be numeric".into());
        }
        self.require(left, result_class)?;
        self.require(right, result_class)
    }

    /// A quotient or a remainder held in a word reads all of both operands,
    /// as a comparison does, so neither need fit the word.
    fn divided(&self, left: ValueId, right: ValueId, results: &[ValueId]) -> Result<(), String> {
        let [result] = results else {
            return Err("binary operation must have one result".into());
        };
        if self.program.class(*result) != Class::Word {
            return self.binary(left, right, results);
        }
        for operand in [left, right] {
            let class = self.read(operand)?;
            if !matches!(class, Class::Word | Class::Bounded(_)) {
                return Err(format!("{class:?} divided in a word"));
            }
        }
        Ok(())
    }

    /// Monus operands can be wider than the result.
    fn monus(&self, left: ValueId, right: ValueId, results: &[ValueId]) -> Result<(), String> {
        let [result] = results else {
            return Err("binary operation must have one result".into());
        };
        self.comparison(left, right)?;
        let operands = self.read(left)?;
        if operands == Class::Address {
            return Err("a monus subtracts numbers, not addresses".into());
        }
        let result_class = self.program.class(*result);
        let natural = operands == Class::Natural;
        match result_class {
            Class::Address | Class::Frame(_) | Class::Cell(_) | Class::Buffer(_) => {
                Err("arithmetic result must be numeric".into())
            }
            Class::Natural if !natural => Err("a monus of machine values answers one".into()),
            Class::Bounded(_) | Class::Word if natural => {
                Err("a monus of naturals answers a natural".into())
            }
            Class::Natural | Class::Bounded(_) | Class::Word => Ok(()),
        }
    }

    /// The shift count has its own class.
    fn float(
        &self,
        float: barb::float::Float,
        operands: Range,
        results: &[ValueId],
    ) -> Result<(), String> {
        let [result] = results else {
            return Err("a float operation must have one result".into());
        };
        let pattern = Class::fixed(float.format.bits());
        if !self
            .program
            .class(*result)
            .fits(pattern, self.program.word())
            || !pattern.fits(self.program.class(*result), self.program.word())
        {
            return Err(format!(
                "{float} must answer a pattern of {} bits",
                float.format.bits()
            ));
        }
        let operands = self.program.values(operands);
        if operands.len() != float.operation.arity() {
            return Err(format!(
                "{float} takes {} operands",
                float.operation.arity()
            ));
        }
        operands
            .iter()
            .try_for_each(|&operand| self.require(operand, pattern))
    }

    fn count(
        &self,
        count: barb::BitCount,
        value: ValueId,
        results: &[ValueId],
    ) -> Result<(), String> {
        let [result] = results else {
            return Err("a count of bits must have one result".into());
        };
        if !matches!(count.bits, 8 | 16 | 32 | 64) {
            return Err(format!("{count} counts at no word's width"));
        }
        let most = Class::Bounded(barb::Bounds {
            low: 0,
            high: Some(u64::from(count.bits)),
        });
        if !most.fits(self.program.class(*result), self.program.word()) {
            return Err(format!("{count} must answer as many as {}", count.bits));
        }
        self.require(value, Class::fixed(count.bits))
    }

    fn swap_bytes(&self, bits: u16, value: ValueId, results: &[ValueId]) -> Result<(), String> {
        let [result] = results else {
            return Err("a swap of bytes must have one result".into());
        };
        if !matches!(bits, 16 | 32 | 64) {
            return Err(format!(
                "{bits} bits are not a word whose bytes are swapped"
            ));
        }
        if !Class::fixed(bits).fits(self.program.class(*result), self.program.word()) {
            return Err(format!("a swap of {bits} bits must answer as many"));
        }
        self.require(value, Class::fixed(bits))
    }

    fn truncate(
        &self,
        format: barb::float::Format,
        value: ValueId,
        results: &[ValueId],
    ) -> Result<(), String> {
        let [result] = results else {
            return Err("a truncation must have one result".into());
        };
        let class = self.program.class(*result);
        if class != Class::Word && !Class::fixed(63).fits(class, self.program.word()) {
            return Err(format!("{format} truncate must answer as many as 63 bits"));
        }
        self.require(value, Class::fixed(format.bits()))
    }

    fn shift(&self, value: ValueId, by: u16, results: &[ValueId]) -> Result<(), String> {
        let [result] = results else {
            return Err("shift must have one result".into());
        };
        if by == 0 {
            return Err("shift must move at least one place".into());
        }
        let result_class = self.program.class(*result);
        if !matches!(result_class, Class::Bounded(_) | Class::Word) {
            return Err("shift must be over a value the machine holds".into());
        }
        // A machine shifts within the words that hold the value, and may
        // take the distance modulo their width.
        if let Some(layout) = self.program.layout {
            let word = layout.word_bits;
            let held = result_class.width().unwrap_or(word).div_ceil(word).max(1) * word;
            if by >= held {
                return Err(format!(
                    "shift by {by} must move fewer places than the {held} bits it is held in"
                ));
            }
        }
        self.require(value, result_class)
    }

    /// Comparison operands must have compatible kinds.
    fn comparison(&self, left: ValueId, right: ValueId) -> Result<(), String> {
        let (left, right) = (self.read(left)?, self.read(right)?);
        let alike = matches!(
            (left, right),
            (
                Class::Bounded(_) | Class::Word,
                Class::Bounded(_) | Class::Word
            ) | (Class::Natural, Class::Natural)
                | (Class::Address, Class::Address)
        );
        if !alike {
            return Err(format!("{left:?} and {right:?} in one comparison"));
        }
        Ok(())
    }

    /// Each stored field must fit its shape entry.
    fn shaped(&self, fields: &[ValueId], shape: ShapeId) -> Result<(), String> {
        let leaves = self.program.shaped(shape);
        if fields.len() != leaves.len() {
            return Err(format!(
                "{} fields stored as a shape of {} leaves",
                fields.len(),
                leaves.len()
            ));
        }
        for (&field, &leaf) in fields.iter().zip(leaves) {
            let actual = self.read(field)?;
            if !(actual.erased() == leaf || actual.fits(leaf, self.program.word())) {
                return Err(format!("{actual:?} stored as a leaf of {leaf:?}"));
            }
        }
        Ok(())
    }

    /// The class of a sequence's buffer.
    fn concat(
        &self,
        operands: Range,
        shape: ShapeId,
        format: super::model::ConcatFormat,
        results: &[ValueId],
    ) -> Result<(), String> {
        let operands = self.program.values(operands);
        let (parts, extra) = operands.as_chunks::<3>();
        let Some((first, rest)) = parts.split_first() else {
            return Err("a concatenation needs byte slices".into());
        };
        if !extra.is_empty() || !super::fronts::byte_shape(self.program, shape) {
            return Err("a concatenation needs complete slices of bytes".into());
        }
        let dynamic = format.dynamic();
        if parts.len() > super::ConcatFormat::MAX_PARTS
            || u64::from(dynamic) >> parts.len() != 0
            || dynamic & 1 != 0
            || (dynamic != 0 && self.program.word().bits() != 64)
        {
            return Err("invalid dynamic byte concatenation parts".into());
        }
        if !parts.iter().enumerate().any(|(at, part)| {
            self.program.class(part[0]).is_buffer()
                && dynamic & (1 << at) == 0
                && matches!(
                    self.program.convertible[part[2]],
                    Some(Convertible::Constant(1..))
                )
        }) {
            return Err("a concatenation needs a known nonempty slice".into());
        }
        let buffer = self.sequence(*first)?;
        for (at, &part) in (1..).zip(rest) {
            if self.program.class(part[0]).is_number() {
                self.concat_decimal(part, dynamic & (1 << at) != 0)?;
                continue;
            }
            let other = self.sequence(part)?;
            if !self.program.fits(other, buffer) {
                return Err("concatenated slices must have the same type".into());
            }
        }
        self.results(results, &[buffer])
    }

    fn concat_decimal(&self, part: [ValueId; 3], dynamic: bool) -> Result<(), String> {
        self.length(part[0])?;
        if dynamic
            || self.program.word().bits() != 64
            || !matches!(
                self.program.convertible[part[1]],
                Some(Convertible::Constant(0))
            )
        {
            return Err("a decimal concatenation part needs a 64-bit word and zero start".into());
        }
        self.length(part[2])
    }

    fn sequence(&self, [buffer, start, len]: [ValueId; 3]) -> Result<Class, String> {
        let class = self.require_object(buffer, Class::is_buffer)?;
        self.length(start)?;
        self.length(len)?;
        Ok(class)
    }

    fn leaf(&self, results: &[ValueId], index: u32, shape: ShapeId) -> Result<(), String> {
        let class = self.one(results)?;
        let leaves = self.program.shaped(shape);
        let Some(&leaf) = usize::try_from(index)
            .ok()
            .and_then(|index| leaves.get(index))
        else {
            return Err(format!(
                "leaf {index} of a shape of {} leaves",
                leaves.len()
            ));
        };
        if leaf.is_object() && class.erased() != leaf {
            return Err(format!("{class:?} read from a leaf of {leaf:?}"));
        }
        Ok(())
    }

    /// The class of `value`, a cell or a buffer as `is` says.
    fn require_object(&self, value: ValueId, is: fn(Class) -> bool) -> Result<Class, String> {
        let class = self.read(value)?;
        if !is(class) {
            return Err(format!("{class:?} read as an object it is not"));
        }
        Ok(class)
    }

    /// That an operation makes one cell or buffer, as `is` says.
    fn object(&self, results: &[ValueId], is: fn(Class) -> bool) -> Result<(), String> {
        let class = self.one(results)?;
        if !is(class) {
            return Err(format!(
                "operation results {class:?}, not the object it makes"
            ));
        }
        Ok(())
    }

    /// That `address` is one a load or store reads through: of data, a
    /// global or the heap, or of a slot in this function's frame.
    fn address(&self, address: ValueId) -> Result<(), String> {
        match self.read(address)? {
            Class::Address | Class::Frame(_) => Ok(()),
            class => Err(format!("{class:?} read as an address")),
        }
    }

    fn frame(&self, bytes: u32, align: Alignment, results: &[ValueId]) -> Result<(), String> {
        self.results(results, &[Class::Frame(Slot::Own)])?;
        if bytes == 0 {
            return Err("a frame slot of no bytes".into());
        }
        let word = self.program.layout.map_or(8, |layout| layout.word_bits / 8);
        if align.bytes() > u32::from(word) {
            return Err(format!(
                "a frame slot aligned to {} bytes, more than a word of {word}",
                align.bytes()
            ));
        }
        Ok(())
    }

    fn is_frame(&self, results: &[ValueId]) -> bool {
        matches!(results, &[result] if self.program.class(result).is_frame())
    }

    /// A choice of two values of the result's class, which a register holds
    /// and no claim counts, by a condition of zero or one.
    fn select(
        &self,
        condition: ValueId,
        values: [ValueId; 2],
        results: &[ValueId],
    ) -> Result<(), String> {
        self.require(condition, Class::fixed(1))?;
        let class = self.one(results)?;
        if !matches!(
            class,
            Class::Word | Class::Bounded(_) | Class::Address | Class::Frame(_)
        ) {
            return Err(format!(
                "a select chooses {class:?}, which a register does not hold alone"
            ));
        }
        // A number may be chosen from wider ones in a register: the one
        // chosen fits.
        let word = self.program.word();
        let in_register = |class: Class| class.fits(Class::Word, word);
        values.into_iter().try_for_each(|value| {
            let held = self.read(value)?;
            if class.is_number() && in_register(class) && in_register(held) {
                return Ok(());
            }
            self.require(value, class)
        })
    }

    /// A frame address moved by a number of bytes stays one, of the same
    /// frame.
    fn frame_offset(
        &self,
        left: ValueId,
        right: ValueId,
        results: &[ValueId],
    ) -> Result<(), String> {
        self.require(left, self.one(results)?)?;
        self.require(right, Class::Word)
    }

    /// A memory access cannot exceed the program's word width, but for a
    /// number held whole wider than one.
    fn width(&self, width: Width) -> Result<(), String> {
        match self.program.layout {
            Some(layout)
                if width != Width::Bits64
                    && width.bytes(layout.word_bits) > layout.word_bits / 8 =>
            {
                Err(format!(
                    "{width:?} is wider than a {} bit word",
                    layout.word_bits
                ))
            }
            _ => Ok(()),
        }
    }

    fn store(&self, width: Width, address: ValueId, value: ValueId) -> Result<(), String> {
        self.address(address)?;
        let actual = self.read(value)?;
        if actual.is_frame() {
            return Err("a frame address is stored, where it could outlive its frame".into());
        }
        // Byte stores deliberately truncate words.
        let word = self.program.word();
        let fits = match width {
            Width::Bits64 => actual.fits(Class::fixed(64), word),
            _ => actual.fits(Class::Word, word) || width == Width::Word && actual == Class::Address,
        };
        if !fits {
            return Err(format!("invalid stored class {actual:?}"));
        }
        Ok(())
    }
}
