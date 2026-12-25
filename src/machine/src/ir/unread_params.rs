//! Removes parameters that nothing reads from functions and loops.
//!
//! A function that walks a record takes all its fields. Once its callers read
//! the unchanged fields from what they passed, the function may read only a few
//! and pass the rest to its own recursive calls or next rounds. Every call
//! still passes all of them. If they don't fit in the target's registers, each
//! call writes them to memory and reads them back.
//!
//! A parameter that is only passed on, to a function or to the next round of a
//! loop, is read if the parameter it becomes is read. Any other use reads it. A
//! parameter that isn't read is removed, together with its arguments.
//!
//! The entry and functions without a body keep their signatures. So do
//! functions that a later tier recognizes by the order of their parameters. The
//! start and length after a buffer are also kept, because the uniqueness
//! analysis finds the parts of a list by their position after its buffer.

use rustc_hash::FxHashMap as HashMap;

use barb::index::append_range;

use super::model::{Exit, Terminator};
use super::rewrite::{self, Declarations, Pass, Rebuild};
use super::{Builder, Class, FunctionId, Op, Program, RegionId, ValueId};

/// Removes the unread parameters of `source`. Returns `None` if there are none.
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

/// The values that something reads.
struct Read {
    read: Vec<bool>,
    loops: Vec<RegionId>,
}

/// The parameter that a passed value becomes: the function and the position of
/// the argument, or the loop's body and the position of the parameter.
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
        // If a parameter is read, the values passed to it are read. Those may
        // be parameters too, so this repeats until nothing changes.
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

    /// Returns which parameters of `region` are read.
    fn kept(&self, source: &Program, region: RegionId) -> Vec<bool> {
        source
            .values(source.region(region).params)
            .iter()
            .map(|param| self.read[param.index()])
            .collect()
    }
}

/// Returns whether a function's parameters may be changed. The entry's may not,
/// and neither may those of a function that a later tier recognizes by the
/// order of its parameters.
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
    /// Each value that is passed on, with the parameter it becomes.
    passed: Vec<(ValueId, Slot)>,
    loops: Vec<RegionId>,
}

impl Walk<'_> {
    fn read_all(&mut self, values: &[ValueId]) {
        for value in values {
            self.read[value.index()] = true;
        }
    }

    /// Marks the start and length after each buffer parameter as read. A later
    /// tier finds them by position, so if one were removed, the parameter after
    /// it would be read in its place.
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

    /// Records the values that `region` reads and passes on. `looping` is the
    /// body of the innermost loop around it.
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

/// Returns the declarations without the parameters that `kept` leaves out.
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

/// Returns the values that `kept` marks.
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
    /// The parameters that each loop around the current region keeps, innermost
    /// last. An entry is `None` if the loop keeps all of them.
    continues: Vec<Option<Vec<bool>>>,
}

/// Returns a new value for each old parameter. A removed one gets a constant,
/// which nothing reads.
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
    /// Writes the loop without its unread parameters and returns its results.
    fn looped(
        &mut self,
        rebuild: &Rebuild<'_>,
        b: &mut Builder,
        initial: super::Range,
        body: RegionId,
        classes: &[Class],
    ) -> Vec<ValueId> {
        let kept = self.loops.get(&body).cloned();
        let (mut held, mut initial) = (rebuild.held(body), rebuild.args(initial));
        if let Some(kept) = &kept {
            held = cut(&held, kept);
            initial = cut(&initial, kept);
        }
        self.continues.push(kept.clone());
        let fresh = b.loop_at(&held, &initial, classes, |b, params| {
            let params = kept
                .as_ref()
                .map_or_else(|| params.to_vec(), |kept| placed(b, kept, params));
            rebuild.region(b, body, &params, self);
        });
        self.continues.pop();
        fresh
    }
}
