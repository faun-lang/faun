//! Parameters nothing reads, taken out of their functions and loops.
//!
//! A walk over a record takes every field and, once what it hands back
//! unchanged is read from what was passed instead, reads few of them: the
//! rest it only passes to itself, round its loop or to its own recursive
//! calls. Each call still passes them all, and a target passing more than
//! its registers hold writes them to memory on every call and reads them
//! back.
//!
//! A parameter is read where anything but a call of its own function, or
//! the loop it belongs to going round, reads it; one passed to a call or
//! round a loop is read where the parameter it becomes is read. Every
//! parameter nobody reads so is taken out, with the arguments passed to it.
//!
//! The entry and a function without a body keep their signatures, as does
//! a function a later tier recognizes by the order of its parameters. The
//! start and length after a buffer stay too: uniqueness finds the parts of
//! a list carried round a loop by their places after its buffer.

use rustc_hash::FxHashMap as HashMap;

use barb::index::append_range;

use super::model::{Exit, Terminator};
use super::rewrite::{self, Declarations, Pass, Rebuild};
use super::{Builder, Class, FunctionId, Op, Program, RegionId, ValueId};

/// `source` without the parameters nothing reads, if it has any.
#[must_use]
pub(crate) fn unread_params(source: &Program) -> Option<Program> {
    let read = Read::of(source);
    let functions: HashMap<FunctionId, Vec<bool>> = source
        .functions
        .iter_enumerated()
        .filter_map(|(id, function)| {
            let body = function.body()?;
            let kept = read.kept(source, body);
            kept.contains(&false).then_some((id, kept))
        })
        .collect();
    let loops: HashMap<RegionId, Vec<bool>> = read
        .loops
        .iter()
        .filter_map(|&body| {
            let kept = read.kept(source, body);
            kept.contains(&false).then_some((body, kept))
        })
        .collect();
    if functions.is_empty() && loops.is_empty() {
        return None;
    }
    let declared = declarations(source, &functions);
    Some(rewrite::rebuild_declared(
        source,
        declared,
        &mut Unread {
            functions,
            loops,
            continues: Vec::new(),
        },
    ))
}

/// Which values something reads.
struct Read {
    read: Vec<bool>,
    /// The body of each loop.
    loops: Vec<RegionId>,
}

/// Where a value passed on becomes a parameter: the function called and
/// where its argument is, or the body of the loop it starts or goes round.
#[derive(Clone, Copy)]
enum Slot {
    Function(FunctionId, usize),
    Loop(RegionId, usize),
}

impl Read {
    fn of(source: &Program) -> Self {
        let mut walk = Walk {
            source,
            read: vec![false; source.values_count()],
            passed: Vec::new(),
            loops: Vec::new(),
        };
        for (id, function) in source.functions.iter_enumerated() {
            let Some(body) = function.body() else {
                continue;
            };
            if reshapable(source, id) {
                walk.list_parts(body);
            } else {
                walk.read_all(source.values(source.region(body).params));
            }
            walk.region(body, None);
        }
        let mut read = walk.read;
        // A parameter that is read makes what is passed to it read, which
        // may be a parameter in turn.
        let mut changed = true;
        while changed {
            changed = false;
            for &(value, slot) in &walk.passed {
                let param = match slot {
                    Slot::Function(function, at) => source
                        .function(function)
                        .body()
                        .map(|body| source.values(source.region(body).params)[at]),
                    Slot::Loop(body, at) => Some(source.values(source.region(body).params)[at]),
                };
                if !read[value.index()] && param.is_none_or(|param| read[param.index()]) {
                    read[value.index()] = true;
                    changed = true;
                }
            }
        }
        Self {
            read,
            loops: walk.loops,
        }
    }

    /// Which of `region`'s parameters are read.
    fn kept(&self, source: &Program, region: RegionId) -> Vec<bool> {
        source
            .values(source.region(region).params)
            .iter()
            .map(|param| self.read[param.index()])
            .collect()
    }
}

/// Whether a function's parameters may change: one with a body that no
/// later tier finds by the order of its parameters, other than the entry.
pub(super) fn reshapable(source: &Program, id: FunctionId) -> bool {
    let function = source.function(id);
    id != source.entry()
        && function.contract
            == super::Contract {
                effects: function.contract.effects,
                frequency: function.contract.frequency,
                ..super::Contract::default()
            }
}

struct Walk<'a> {
    source: &'a Program,
    read: Vec<bool>,
    /// Each value passed on, and where it is passed.
    passed: Vec<(ValueId, Slot)>,
    loops: Vec<RegionId>,
}

impl Walk<'_> {
    fn read_all(&mut self, values: &[ValueId]) {
        for value in values {
            self.read[value.index()] = true;
        }
    }

    /// Keep the start and length after each buffer in `body`'s
    /// parameters: a later tier finds a list carried whole by where they
    /// are, so taking one out would have it read another in its place.
    fn list_parts(&mut self, body: RegionId) {
        let params = self.source.values(self.source.region(body).params);
        for (at, &param) in params.iter().enumerate() {
            if matches!(self.source.class(param), Class::Buffer(_)) {
                self.read_all(params.get(at + 1..params.len().min(at + 3)).unwrap_or(&[]));
            }
        }
    }

    fn pass(&mut self, values: &[ValueId], slot: impl Fn(usize) -> Slot) {
        for (at, &value) in values.iter().enumerate() {
            self.passed.push((value, slot(at)));
        }
    }

    /// Note what `region` reads and passes on, inside the loop whose body
    /// is `looping`, if any.
    fn region(&mut self, region: RegionId, looping: Option<RegionId>) {
        let source = self.source;
        for (op, _) in source.walk(region) {
            match *op {
                Op::Call { function, args, .. } if source.function(function).body().is_some() => {
                    self.pass(source.values(args), |at| Slot::Function(function, at));
                }
                Op::Loop { initial, body } => {
                    self.loops.push(body);
                    self.list_parts(body);
                    self.pass(source.values(initial), |at| Slot::Loop(body, at));
                    self.region(body, Some(body));
                }
                Op::If {
                    condition,
                    then_region,
                    else_region,
                } => {
                    self.read[condition.index()] = true;
                    self.region(then_region, looping);
                    self.region(else_region, looping);
                }
                _ => {
                    let operands: Vec<_> = source.operands(op).collect();
                    self.read_all(&operands);
                }
            }
        }
        let Some(Terminator { exit, values, .. }) = source.region(region).terminator else {
            return;
        };
        let values = source.values(values);
        match (exit, looping) {
            (Exit::TailCall(function), _) if source.function(function).body().is_some() => {
                self.pass(values, |at| Slot::Function(function, at));
            }
            (Exit::Continue, Some(body)) => self.pass(values, |at| Slot::Loop(body, at)),
            _ => self.read_all(values),
        }
    }
}

/// The declarations, each function's parameters cut to those `kept` says.
fn declarations(source: &Program, kept: &HashMap<FunctionId, Vec<bool>>) -> Declarations {
    let mut declared = Declarations::of(source);
    for (&id, kept) in kept {
        let function = &mut declared.functions[id];
        let classes: Vec<Class> = cut(source.signature(function.params), kept);
        let names = cut(&source.parameters[function.parameters.range()], kept);
        function.params = append_range(&mut declared.signature, &classes);
        function.parameters = append_range(&mut declared.parameters, &names);
    }
    declared
}

/// What of `values` `kept` keeps.
fn cut<T: Copy>(values: &[T], kept: &[bool]) -> Vec<T> {
    values
        .iter()
        .zip(kept)
        .filter(|&(_, &kept)| kept)
        .map(|(&value, _)| value)
        .collect()
}

struct Unread {
    functions: HashMap<FunctionId, Vec<bool>>,
    loops: HashMap<RegionId, Vec<bool>>,
    /// Which parameters each loop around the region being written keeps,
    /// the innermost last.
    continues: Vec<Option<Vec<bool>>>,
}

/// The new parameters standing for the old, in their places, with a
/// constant nothing reads where one was taken out.
fn placed(b: &mut Builder, kept: &[bool], params: &[ValueId]) -> Vec<ValueId> {
    let mut params = params.iter();
    kept.iter()
        .map(|&kept| {
            if kept {
                *params.next().expect("a parameter for each one kept")
            } else {
                b.constant(Class::Word, 0)
            }
        })
        .collect()
}

impl Pass for Unread {
    fn op(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, op: Op, results: &[ValueId]) -> bool {
        match op {
            Op::Call { function, args, .. } if self.functions.contains_key(&function) => {
                let args = cut(&rebuild.args(args), &self.functions[&function]);
                let fresh = b.call(function, &args);
                rebuild.stand(results, &fresh);
                true
            }
            Op::Loop { initial, body } => {
                let fresh = self.looped(rebuild, b, initial, body, &rebuild.classes(results));
                rebuild.stand(results, &fresh);
                true
            }
            _ => false,
        }
    }

    fn enter(
        &mut self,
        _: &Rebuild<'_>,
        b: &mut Builder,
        function: FunctionId,
        params: &[ValueId],
    ) -> Vec<ValueId> {
        self.continues.clear();
        self.functions
            .get(&function)
            .map_or_else(|| params.to_vec(), |kept| placed(b, kept, params))
    }

    fn exit(&mut self, rebuild: &Rebuild<'_>, b: &mut Builder, terminator: Terminator) -> bool {
        let kept = match terminator.exit {
            Exit::TailCall(function) => self.functions.get(&function),
            Exit::Continue => self.continues.last().and_then(Option::as_ref),
            _ => None,
        };
        let Some(kept) = kept else {
            return false;
        };
        let values = cut(&rebuild.args(terminator.values), kept);
        b.leave(terminator.exit, &values);
        true
    }
}

impl Unread {
    /// The loop starting from `initial` round `body`, carrying only what
    /// it reads.
    fn looped(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        initial: super::Range,
        body: RegionId,
        classes: &[Class],
    ) -> Vec<ValueId> {
        let kept = self.loops.get(&body).cloned();
        let initial: Vec<_> = rebuild
            .args(initial)
            .into_iter()
            .zip(
                rebuild
                    .source()
                    .values(rebuild.source().region(body).params),
            )
            .map(|(value, &param)| {
                let class = rebuild.source().class(param);
                if b.class(value) == class {
                    value
                } else {
                    b.convert(class, value)
                }
            })
            .collect();
        let carried = rebuild.carried(b, body, &initial);
        let (initial, carried) = match &kept {
            Some(kept) => (cut(&initial, kept), cut(&carried, kept)),
            None => (initial, carried),
        };
        self.continues.push(kept.clone());
        let fresh = b.loop_carrying(&carried, &initial, classes, |b, params| {
            let params = kept
                .as_ref()
                .map_or_else(|| params.to_vec(), |kept| placed(b, kept, params));
            rebuild.region(b, body, &params, self);
        });
        self.continues.pop();
        fresh
    }
}
