//! Count straight runs of instructions after the last target pass. A nested
//! region can return from the function, so count its continuation separately.

use super::super::pretty::{Detail, Printer};
use super::super::rewrite::{self, Pass, Rebuild};
use super::super::{
    Binary, Builder, Class, DataId, Exit, FunctionId, Offset, Op, Program, RegionId, Returns,
    Terminator, ValueId, Width,
};
use crate::targets::{self, Accepted, Target};
use Class::{Address as A, Word as W};

#[derive(Debug)]
pub struct Run {
    pub function_id: usize,
    pub loop_depth: usize,
    pub operations: Vec<&'static str>,
    pub callee: Option<String>,
    pub function: String,
    pub region: usize,
    pub instructions: Vec<String>,
    pub counter: usize,
    pub bytes: Option<usize>,
}

#[derive(Debug)]
pub struct Counters {
    pub runs: Vec<Run>,
    pub words: usize,
}

/// Instrument a prepared image without feeding the counters to any optimizer.
///
/// # Errors
/// Returns target preparation and validation errors.
pub fn prepare<'t>(
    target: &'t dyn Target,
    program: &Program,
    fd: u64,
) -> Result<(Accepted<'t>, Counters), String> {
    if target.name() != "x86_64-linux" {
        return Err("code census requires x86_64-linux".into());
    }
    let mut p = targets::prepare(target, program)?.into_program();
    let words = slots(&p);
    if i32::try_from(words.saturating_mul(8)).is_err() {
        return Err("code census exceeds the addressable counter table".into());
    }
    let table = p.global(&vec![0; 8 * words]);
    let write = p.external("write!", &[W, A, W], Returns::Values(&[W]));
    let mut pass = Count {
        printer: Printer::new(&p, Detail::Full),
        caller: p.entry(),
        region: 0,
        depth: 0,
        runs: Vec::new(),
        start: true,
        next: 0,
        table,
        write,
        fd,
        words,
    };
    let result = rewrite::rebuild(&p, &mut pass);
    if pass.next > words {
        return Err("code census exceeded the counter table".into());
    }
    Ok((
        Accepted::by(target, result)?,
        Counters {
            runs: pass.runs,
            words,
        },
    ))
}

// One run per region, another after each control transfer that can
// return, and a separate volume counter for each bulk operation.
fn slots(p: &Program) -> usize {
    p.regions.len()
        + p.ops
            .iter()
            .map(|op| match op {
                Op::If { .. } | Op::Loop { .. } | Op::Call { .. } => 1,
                Op::Block { .. } => 2,
                _ => 0,
            })
            .sum::<usize>()
}

struct Count<'a> {
    printer: Printer<'a>,
    caller: FunctionId,
    region: usize,
    depth: usize,
    runs: Vec<Run>,
    start: bool,
    next: usize,
    table: DataId,
    write: FunctionId,
    fd: u64,
    words: usize,
}

impl Count<'_> {
    fn add(&mut self, b: &mut Builder, amount: ValueId) -> usize {
        let index = self.next;
        self.next += 1;
        let at = b.address_of(self.table);
        let offset = Offset::Words(i32::try_from(index).expect("bounded counter table"));
        let count = b.load(Width::Word, at, offset);
        let sum = b.binary(Binary::Add, count, amount);
        b.store(Width::Word, at, offset, sum);
        index
    }

    fn record(&mut self, p: &Program, b: &mut Builder, instruction: String, kind: &'static str) {
        if self.start {
            let one = b.constant(W, 1);
            let counter = self.add(b, one);
            self.runs.push(Run {
                function_id: self.caller.index(),
                loop_depth: self.depth,
                operations: Vec::new(),
                callee: None,
                function: p.name(p.function(self.caller).name).to_owned(),
                region: self.region,
                instructions: Vec::new(),
                counter,
                bytes: None,
            });
            self.start = false;
        }
        let run = self.runs.last_mut().expect("open run");
        run.instructions.push(instruction);
        run.operations.push(kind);
    }

    fn before_call(&mut self, p: &Program, b: &mut Builder, id: FunctionId) {
        let f = p.function(id);
        self.runs.last_mut().expect("call site").callee = Some(p.name(f.name).to_owned());
        if super::ends_program(f) {
            self.finish(b);
        }
    }

    fn finish(&self, b: &mut Builder) {
        let fd = b.constant(W, self.fd);
        let table = b.address_of(self.table);
        let bytes = b.constant(
            W,
            u64::try_from(8 * self.words).expect("bounded counter table"),
        );
        b.call(self.write, &[fd, table, bytes]);
    }
}

impl Pass for Count<'_> {
    fn enter(
        &mut self,
        _: &Rebuild,
        _: &mut Builder,
        function: FunctionId,
        params: &[ValueId],
    ) -> Vec<ValueId> {
        self.caller = function;
        params.to_vec()
    }

    fn region(&mut self, id: RegionId) {
        self.region = id.index();
        self.start = true;
    }

    fn op(&mut self, r: &Rebuild, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        self.record(
            r.source(),
            b,
            self.printer.instruction(op, results),
            kind(op),
        );
        match op {
            Op::If { .. } | Op::Loop { .. } => {
                let parent = self.region;
                let depth = self.depth;
                self.depth += usize::from(matches!(op, Op::Loop { .. }));
                r.copy(b, op, results, self);
                self.depth = depth;
                self.region = parent;
                self.start = true;
                return true;
            }
            Op::Call { function, .. } => {
                self.before_call(r.source(), b, function);
                self.start = true;
            }
            Op::Block { block, operands } => {
                let count = r.value(r.source().values(operands)[block.count_operand()]);
                let amount = b.convert(W, count);
                let index = self.add(b, amount);
                self.runs.last_mut().expect("open run").bytes = Some(index);
                self.start = true;
            }
            _ => {}
        }
        false
    }

    fn exit(&mut self, r: &Rebuild, b: &mut Builder, t: Terminator) -> bool {
        self.record(
            r.source(),
            b,
            self.printer.terminator(t),
            if matches!(t.exit, Exit::TailCall(_)) {
                "tail_call"
            } else {
                "exit"
            },
        );
        match t.exit {
            Exit::TailCall(f) => self.before_call(r.source(), b, f),
            Exit::Return if self.caller == r.source().entry() => self.finish(b),
            _ => {}
        }
        false
    }
}

const fn kind(op: Op) -> &'static str {
    use super::super::block::BlockKind;
    match op {
        Op::If { .. } => "branch",
        Op::Loop { .. } => "loop",
        Op::Load { .. } => "load",
        Op::Store { .. } => "store",
        Op::Call { .. } => "call",
        Op::Compare { .. } => "compare",
        Op::Select { .. } => "select",
        Op::Float { .. } | Op::Truncate { .. } => "float",
        Op::Binary {
            op: Binary::Div, ..
        } => "divide",
        Op::Binary {
            op: Binary::Mod, ..
        } => "remainder",
        Op::Binary { .. } | Op::Shift { .. } | Op::Count { .. } | Op::SwapBytes { .. } => "integer",
        Op::Block { block, .. } => match block.kind {
            BlockKind::Copy(_) => "copy",
            BlockKind::Fill => "fill",
            BlockKind::Remainder(_) => "integer",
            _ => "scan",
        },
        Op::Convert { .. } => "convert",
        Op::Constant { .. } => "constant",
        Op::AddressOf(_) | Op::Frame { .. } => "address",
        _ => "other",
    }
}
