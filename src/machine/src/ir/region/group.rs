//! Finds groups of functions that build one tree together, as the functions of
//! a parser do. Enter through [`Groups::of`].
//!
//! Each member returns one node, and possibly other values. It can take the
//! tree built so far as an argument, and can read anything except cells. Every
//! cell it sees is therefore a node of the tree, or an object laid out before
//! the program runs. Every node it builds is stored in the tree, passed to a
//! member, returned or dropped.
//!
//! A dropped node keeps its memory until the whole region is freed. [`Linear`]
//! therefore only allows a node to be dropped on a path that returns no node,
//! such as the failure of a parse.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::super::packing::Packed;
use super::super::{Class, Exit, FunctionId, Op, Program, RegionId, Returns, ValueId};

/// The functions to consider, and facts about the program.
#[derive(Clone, Copy)]
pub(in crate::ir) struct Candidates<'a> {
    pub(in crate::ir) packed: &'a [Packed],
    /// For each function, whether it owns each of its parameters.
    pub(in crate::ir) owned: &'a [Vec<bool>],
    /// If an earlier plan already narrowed the choice, the only constructors
    /// that may be used.
    pub(in crate::ir) allowed: Option<&'a HashSet<FunctionId>>,
}

impl Candidates<'_> {
    pub(super) fn allows(&self, id: FunctionId) -> bool {
        self.allowed.is_none_or(|allowed| allowed.contains(&id))
    }
}

/// Maps each member to the smallest function ID in its group.
#[derive(Default)]
pub(super) struct Groups(HashMap<FunctionId, FunctionId>);

impl Groups {
    /// Finds the groups among the functions that aren't already `closed`
    /// constructors.
    pub(super) fn of(p: &Program, candidates: Candidates, closed: &HashSet<FunctionId>) -> Self {
        let mut members: HashSet<_> = p
            .functions
            .ids()
            .filter(|&id| {
                !closed.contains(&id) && candidates.allows(id) && returns_tree(p, id, candidates)
            })
            .collect();
        if members.is_empty() {
            return Self::default();
        }
        let calls = Calls::of(p);
        loop {
            let starting = calls.reaching_a_start(p, &members, closed);
            let kept: HashSet<_> = members
                .iter()
                .copied()
                .filter(|&id| builds_only_its_tree(p, id, &members, candidates.packed))
                .filter(|&id| Linear::of(p, id).is_some())
                .filter(|id| {
                    calls.from[id]
                        .iter()
                        .all(|callee| members.contains(callee) || !starting.contains(callee))
                })
                .collect();
            if kept.len() == members.len() {
                return Self::joined(&calls, &members);
            }
            members = kept;
        }
    }

    /// Puts members that call each other in the same group.
    fn joined(calls: &Calls, members: &HashSet<FunctionId>) -> Self {
        let mut groups = HashMap::default();
        let mut ordered: Vec<_> = members.iter().copied().collect();
        ordered.sort_unstable();
        for &least in &ordered {
            let mut reached = vec![least];
            while let Some(member) = reached.pop() {
                if groups.contains_key(&member) {
                    continue;
                }
                groups.insert(member, least);
                let callees = calls.from[&member].iter();
                let calling = calls.to.get(&member).into_iter().flatten();
                reached.extend(callees.chain(calling).filter(|id| members.contains(id)));
            }
        }
        Self(groups)
    }

    pub(super) fn members(&self) -> impl Iterator<Item = FunctionId> + '_ {
        self.0.keys().copied()
    }

    /// Returns the group of `member`, or `member` itself if it has none.
    pub(super) fn of_member(&self, member: FunctionId) -> FunctionId {
        self.0.get(&member).copied().unwrap_or(member)
    }

    /// Returns whether a call from `caller` to `function` continues to build
    /// the same tree.
    pub(super) fn is_within(&self, caller: FunctionId, function: FunctionId) -> bool {
        caller == function || self.0.contains_key(&caller) && self.0.contains_key(&function)
    }
}

/// Returns whether `id` returns exactly one cell and owns every cell it is
/// passed.
fn returns_tree(p: &Program, id: FunctionId, candidates: Candidates) -> bool {
    let f = p.function(id);
    let Returns::Values(results) = f.returns else {
        return false;
    };
    let cells = |classes: &[Class]| classes.iter().filter(|&&c| c.is_cell()).count();
    f.body().is_some()
        && id != p.entry()
        && cells(p.signature(results)) == 1
        && p.signature(f.params)
            .iter()
            .zip(&candidates.owned[id.index()])
            .all(|(&class, &owned)| !class.is_cell() || owned)
}

/// Returns whether a cell of `shape` can be a node: its fields are numbers or
/// cells, and it fits in a chunk.
pub(super) fn is_node(p: &Program, shape: super::super::ShapeId, packed: &[Packed]) -> bool {
    p.shaped(shape)
        .iter()
        .all(|c| matches!(c, Class::Bounded(_) | Class::Word | Class::Cell(_)))
        && super::most_node_bytes(&packed[shape.index()]) <= super::CAPACITY
}

/// Returns whether every instruction of `id` that involves a cell builds a
/// node, calls a member, or only passes cells on.
fn builds_only_its_tree(
    p: &Program,
    id: FunctionId,
    members: &HashSet<FunctionId>,
    packed: &[Packed],
) -> bool {
    let Some(body) = p.function(id).body() else {
        return false;
    };
    let is_cell = |value: &ValueId| p.class(*value).is_cell();
    p.walk_within(body).all(|(op, results)| match *op {
        Op::Cell { shape, .. } => is_node(p, shape, packed),
        Op::If { .. } | Op::Loop { .. } | Op::Known(_) | Op::Claim { .. } | Op::Release { .. } => {
            true
        }
        Op::Call { function, .. } if members.contains(&function) => true,
        _ => !results.iter().any(is_cell) && !p.operands(op).any(|value| is_cell(&value)),
    })
}

/// How a region ends. `Yields` has the cells that aren't stored yet when it
/// yields to its branch. `Leaves` means that it exits the loop or the
/// function.
enum End {
    Yields(HashSet<ValueId>),
    Leaves,
}

/// A proof that each node a function holds is stored, passed on or returned
/// exactly once on every path.
///
/// A path that returns no node of its own, only objects laid out before the
/// program runs, may drop the nodes it holds.
struct Linear<'a> {
    p: &'a Program,
    statics: HashSet<ValueId>,
}

impl<'a> Linear<'a> {
    fn of(p: &'a Program, id: FunctionId) -> Option<Self> {
        let body = p.function(id).body()?;
        let mut statics = HashSet::default();
        for (op, results) in p.walk_within(body) {
            if matches!(op, Op::Known(_))
                || matches!(op, Op::Cell { fields, .. } if fields.is_empty())
            {
                statics.extend(results);
            }
        }
        let mut linear = Self { p, statics };
        let params = p.values(p.region(body).params).iter().copied();
        let held = params.filter(|&param| linear.is_node(param)).collect();
        linear.region(body, held, Outside::Empty)?;
        Some(linear)
    }

    fn is_node(&self, value: ValueId) -> bool {
        self.p.class(value).is_cell() && !self.statics.contains(&value)
    }

    /// Removes the nodes in `taken` from `held`, or returns `None` if one of
    /// them isn't held any more.
    fn take(&self, held: &mut HashSet<ValueId>, taken: &[ValueId]) -> Option<()> {
        let mut nodes = taken.iter().filter(|&&value| self.is_node(value));
        nodes.all(|node| held.remove(node)).then_some(())
    }

    fn gives_no_node(&self, region: RegionId) -> bool {
        !self
            .p
            .outgoing(region)
            .iter()
            .any(|&value| self.is_node(value))
    }

    fn region(
        &mut self,
        region: RegionId,
        mut held: HashSet<ValueId>,
        outside: Outside,
    ) -> Option<End> {
        let p = self.p;
        for (op, results) in p.walk(region) {
            match *op {
                Op::Claim { .. } | Op::Release { .. } => {}
                Op::If {
                    then_region,
                    else_region,
                    ..
                } => held = self.branch([then_region, else_region], results, &held, outside)?,
                Op::Loop { initial, body } => {
                    self.take(&mut held, p.values(initial))?;
                    let params = p.values(p.region(body).params).iter().copied();
                    let carried = params.filter(|&param| self.is_node(param)).collect();
                    let outside = if held.is_empty() {
                        outside
                    } else {
                        Outside::Held
                    };
                    self.region(body, carried, outside)?;
                }
                _ => {
                    let taken: Vec<_> = p.operands(op).collect();
                    self.take(&mut held, &taken)?;
                }
            }
            held.extend(results.iter().filter(|&&built| self.is_node(built)));
        }
        let Some(terminator) = p.region(region).terminator else {
            return Some(End::Leaves);
        };
        self.take(&mut held, p.outgoing(region))?;
        let drops = match terminator.exit {
            Exit::Yield => return Some(End::Yields(held)),
            Exit::Return => !held.is_empty() || outside == Outside::Held,
            Exit::Continue | Exit::Break => !held.is_empty(),
            // The result of a tail call isn't seen here, so such a function is
            // never a member.
            Exit::TailCall(_) => return None,
        };
        (!drops || self.gives_no_node(region)).then_some(End::Leaves)
    }

    /// Returns the nodes that are still held after a branch, which are those
    /// that no arm stored.
    ///
    /// If an arm that yields still holds more than these, it drops them, which
    /// is only allowed if it yields no node. If neither arm yields a node for
    /// a result, the result isn't a node either.
    fn branch(
        &mut self,
        arms: [RegionId; 2],
        results: &[ValueId],
        held: &HashSet<ValueId>,
        outside: Outside,
    ) -> Option<HashSet<ValueId>> {
        let mut yielding = Vec::new();
        for arm in arms {
            if let End::Yields(left) = self.region(arm, held.clone(), outside)? {
                yielding.push((arm, left));
            }
        }
        let left = |cell: &&ValueId| yielding.iter().all(|(_, left)| left.contains(cell));
        let after: HashSet<_> = held.iter().filter(left).copied().collect();
        for (place, &result) in results.iter().enumerate() {
            let yielded = |(arm, _): &(RegionId, _)| self.p.outgoing(*arm)[place];
            if !yielding.iter().any(|arm| self.is_node(yielded(arm))) {
                self.statics.insert(result);
            }
        }
        yielding
            .iter()
            .all(|(arm, left)| left.len() == after.len() || self.gives_no_node(*arm))
            .then_some(after)
    }
}

/// Whether the loops around a region have left a node unstored.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Outside {
    Empty,
    Held,
}

/// The calls between functions with a body, in both directions.
struct Calls {
    from: HashMap<FunctionId, Vec<FunctionId>>,
    to: HashMap<FunctionId, Vec<FunctionId>>,
}

impl Calls {
    fn of(p: &Program) -> Self {
        let mut calls = Self {
            from: HashMap::default(),
            to: HashMap::default(),
        };
        for (caller, f) in p.functions.iter_enumerated() {
            let Some(body) = f.body() else { continue };
            let callees = calls.from.entry(caller).or_default();
            for op in p.every(body) {
                if let Op::Call { function, .. } = *op {
                    callees.push(function);
                    calls.to.entry(function).or_default().push(caller);
                }
            }
        }
        calls
    }

    /// Returns the functions from which a call that starts a new tree can be
    /// reached. That is a call to a member from outside its group, or to a
    /// closed constructor.
    ///
    /// A member can't call such a function, because both trees would then use
    /// the same list of chunks.
    fn reaching_a_start(
        &self,
        p: &Program,
        members: &HashSet<FunctionId>,
        closed: &HashSet<FunctionId>,
    ) -> HashSet<FunctionId> {
        let starts = |caller: &FunctionId, callee: &FunctionId| {
            members.contains(callee) && !members.contains(caller)
                || closed.contains(callee) && caller != callee
        };
        let mut reaching: Vec<_> = self
            .from
            .iter()
            .filter(|(caller, callees)| callees.iter().any(|callee| starts(caller, callee)))
            .map(|(&caller, _)| caller)
            .collect();
        let mut found = HashSet::default();
        while let Some(function) = reaching.pop() {
            if found.insert(function) && p.function(function).body().is_some() {
                reaching.extend(self.to.get(&function).into_iter().flatten());
            }
        }
        found
    }
}
