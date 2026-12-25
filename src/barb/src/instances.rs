//! Separate numeric list families so one wide list does not force all lists of
//! its type to use wide elements.
//!
//! Track the numeric fields of records the same way. Recursive fields share a
//! family, and values crossing the program boundary keep their original type.
//! Merge families whose elements have the same representation to avoid
//! redundant copies.
//!
//! A tagged number is a choice whose every constructor holds naturals alone,
//! as an integer is a sign and a magnitude. Arithmetic builds each one from
//! the fields of others, so one bound for the type covers every sum and
//! product in the program and settles on anything. Each family of a tagged
//! number is therefore a type of its own, bounded by what is built into it.
//! A definition is not copied for the tagged numbers it is passed: every call
//! of it shares one family for each, as every call's naturals join in one
//! parameter. So no two families need the same representation to share a
//! copy, and none is merged with another.

use super::program::FunctionBody;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::model::{Arm, Body, ConstId, CtorId, Expr, ExprId, FnId, TypeId};
use super::{Assumed, Bounds, Program, TypeShape, type_shape};

/// Skip specialization beyond this many additional definitions.
const COPIES: usize = 4096;

/// The trial layout solves ranges over the whole program before the final
/// solve. Bound that extra work even when it makes very few copies.
const TRIAL_EXPRESSIONS: usize = 65_536;

/// Treat types with more leaves as opaque.
const LEAVES: usize = 32;

type Node = usize;

type Leaves = Vec<Node>;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Global {
    Pinned(TypeId),
    Field(CtorId, usize, usize),
    Shared(FnId, usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Class {
    Original(TypeId),
    Global(Node),
    Fresh(Node),
    Merged(TypeId, u16),
}

#[derive(Clone, Debug)]
enum Site {
    Value(Leaves),
    /// Call leaves are ordered by argument, followed by result.
    Call(Leaves),
}

#[derive(Clone, Debug)]
struct Group {
    positions: Vec<usize>,
    globals: Vec<Node>,
    node: Node,
}

struct Layouts {
    /// Constructor leaves follow tag order. A type's direct numeric fields, if
    /// any, occupy the first leaf.
    leaves: Vec<Vec<TypeId>>,
    /// Recursive types and types with too many leaves are opaque.
    opaque: Vec<bool>,
    lists: Vec<bool>,
    /// The first leaf represents the type's direct numeric fields, if any.
    numbers: Vec<bool>,
    tagged: Vec<bool>,
    offsets: Vec<Vec<usize>>,
}

#[derive(Clone, Copy)]
enum Families {
    Sequences,
    SequencesAndProducts,
}

struct LayoutConstraints<'a> {
    stored: &'a [bool],
    cyclic: &'a [bool],
}

impl Layouts {
    fn new(program: &Program, families: Families) -> Self {
        let count = program.types().len();
        let tagged = tagged_numbers(program);
        let mut stored = tagged.clone();
        if matches!(families, Families::SequencesAndProducts) {
            for (stored, product) in stored.iter_mut().zip(has_numeric_fields(program)) {
                *stored |= product;
            }
        }
        let graph: Vec<Vec<usize>> = (0..count)
            .map(|at| {
                program
                    .ctors(TypeId::at(at))
                    .iter()
                    .flat_map(|ctor| program.types_of(ctor.fields))
                    .map(|ty| ty.index())
                    .collect()
            })
            .collect();
        let cyclic = cyclic(&graph);
        let candidates = candidates(program);
        let mut layouts = Self {
            leaves: vec![Vec::new(); count],
            opaque: vec![false; count],
            lists: candidates,
            numbers: vec![false; count],
            tagged,
            offsets: vec![Vec::new(); program.ctors.len()],
        };
        let mut done = vec![false; count];
        let constraints = LayoutConstraints {
            stored: &stored,
            cyclic: &cyclic,
        };
        for at in 0..count {
            layouts.lay(program, &constraints, &mut done, TypeId::at(at));
        }
        layouts
    }

    fn lay(
        &mut self,
        program: &Program,
        constraints: &LayoutConstraints<'_>,
        done: &mut [bool],
        ty: TypeId,
    ) {
        if done[ty.index()] {
            return;
        }
        done[ty.index()] = true;
        if self.lists[ty.index()] {
            self.leaves[ty.index()] = vec![ty];
            return;
        }
        if constraints.cyclic[ty.index()] {
            self.opaque[ty.index()] = true;
            return;
        }
        let numbers = constraints.stored[ty.index()];
        let mut leaves = if numbers { vec![ty] } else { Vec::new() };
        let mut offsets = Vec::new();
        for ctor in ctors_of(program, ty) {
            let mut at = Vec::new();
            for &field in program.fields(ctor) {
                self.lay(program, constraints, done, field);
                at.push(leaves.len());
                leaves.extend_from_slice(&self.leaves[field.index()]);
            }
            offsets.push((ctor, at));
        }
        if leaves.len() > LEAVES {
            self.opaque[ty.index()] = true;
            return;
        }
        for (ctor, at) in offsets {
            self.offsets[ctor.index()] = at;
        }
        self.leaves[ty.index()] = leaves;
        self.numbers[ty.index()] = numbers;
    }

    fn leaves(&self, ty: TypeId) -> &[TypeId] {
        &self.leaves[ty.index()]
    }

    fn followed(&self, ty: TypeId) -> bool {
        !self.leaves[ty.index()].is_empty()
    }

    fn list(&self, ty: TypeId) -> bool {
        self.lists[ty.index()]
    }

    fn field<'a>(&self, program: &Program, ctor: CtorId, at: usize, of: &'a [Node]) -> &'a [Node] {
        let start = self.offsets[ctor.index()][at];
        let ty = program.fields(ctor)[at];
        &of[start..start + self.leaves(ty).len()]
    }
}

fn ctors_of(program: &Program, ty: TypeId) -> Vec<CtorId> {
    (0..program.ctors(ty).len())
        .map(|tag| program.ctor_at(ty, u32::try_from(tag).expect("a tag fits")))
        .collect()
}

fn cyclic(graph: &[Vec<usize>]) -> Vec<bool> {
    let calls: Vec<Vec<FnId>> = graph
        .iter()
        .map(|next| next.iter().map(|&at| FnId::at(at)).collect())
        .collect();
    let mut cyclic = vec![false; graph.len()];
    for round in super::calls::rounds(&calls) {
        let looped = round.len() > 1 || graph[round[0].index()].contains(&round[0].index());
        for id in round {
            cyclic[id.index()] = looped;
        }
    }
    cyclic
}

#[derive(Clone, Default)]
struct Interface {
    leaves: Leaves,
    starts: Vec<usize>,
}

#[derive(Default)]
struct Flow {
    parent: Vec<Node>,
    types: Vec<TypeId>,
    globals: Vec<(Global, Node)>,
    global_nodes: HashMap<Global, Node>,
    /// The interface stores argument leaves in order, followed by result
    /// leaves.
    interfaces: Vec<Interface>,
    summaries: Vec<Vec<Group>>,
    sites: Vec<HashMap<ExprId, Site>>,
}

impl Flow {
    fn fresh(&mut self, ty: TypeId) -> Node {
        let node = self.parent.len();
        self.parent.push(node);
        self.types.push(ty);
        node
    }

    fn fresh_leaves(&mut self, layouts: &Layouts, ty: TypeId) -> Leaves {
        layouts
            .leaves(ty)
            .iter()
            .map(|&leaf| self.fresh(leaf))
            .collect()
    }

    fn find(&mut self, node: Node) -> Node {
        let mut root = node;
        while self.parent[root] != root {
            root = self.parent[root];
        }
        let mut at = node;
        while self.parent[at] != root {
            let next = self.parent[at];
            self.parent[at] = root;
            at = next;
        }
        root
    }

    fn root(&self, mut node: Node) -> Node {
        while self.parent[node] != node {
            node = self.parent[node];
        }
        node
    }

    fn union(&mut self, a: Node, b: Node) {
        let (a, b) = (self.find(a), self.find(b));
        if a != b {
            self.parent[a.max(b)] = a.min(b);
        }
    }

    fn unite(&mut self, a: &[Node], b: &[Node]) {
        for (&a, &b) in a.iter().zip(b) {
            self.union(a, b);
        }
    }

    /// Keep every list of one type in one family throughout a recognised
    /// operation, those it makes on the way with the one it answers: with two
    /// representations it would be written out, and copy what a target
    /// writes in place.
    fn join_lists(&mut self, layouts: &Layouts, id: FnId) {
        let mut nodes = self.interfaces[id.index()].leaves.clone();
        for site in self.sites[id.index()].values() {
            let (Site::Value(leaves) | Site::Call(leaves)) = site;
            nodes.extend(leaves);
        }
        let mut first: HashMap<TypeId, Node> = HashMap::default();
        for node in nodes {
            let ty = self.types[node];
            if layouts.list(ty) {
                let joined = *first.entry(ty).or_insert(node);
                self.union(joined, node);
            }
        }
    }

    fn global(&mut self, global: Global, ty: TypeId) -> Node {
        if let Some(&node) = self.global_nodes.get(&global) {
            return node;
        }
        let node = self.fresh(ty);
        self.global_nodes.insert(global, node);
        self.globals.push((global, node));
        node
    }

    fn field(&mut self, layouts: &Layouts, program: &Program, ctor: CtorId, at: usize) -> Leaves {
        let ty = program.fields(ctor)[at];
        layouts
            .leaves(ty)
            .iter()
            .enumerate()
            .map(|(leaf, &of)| self.global(Global::Field(ctor, at, leaf), of))
            .collect()
    }

    fn pin(&mut self, leaves: &[Node]) {
        for &node in leaves {
            let ty = self.types[node];
            let pinned = self.global(Global::Pinned(ty), ty);
            self.union(node, pinned);
        }
    }
}

pub(super) fn split(program: &Program, assumed: &Assumed) -> Option<Program> {
    let lists = found(program, Families::Sequences)?;
    // Track numeric fields only when list analysis already pays for computing
    // widths. If this exceeds the copy budget, specialize lists alone.
    let trial =
        program.exprs_count() <= TRIAL_EXPRESSIONS && several(&lists, &|ty| lists.layouts.list(ty));
    let found = trial
        .then(|| found(program, Families::SequencesAndProducts))
        .flatten()
        .unwrap_or(lists);
    let stored = trial
        .then(|| canonical_classes(program, assumed, &found))
        .flatten();
    let tagged = |ty: TypeId| found.layouts.tagged[ty.index()];
    if stored.is_none() && !several(&found, &tagged) {
        return None;
    }
    // A tagged number's family stays apart whatever holds its numbers. Any
    // other is the type it was unless the trial layout found it held apart.
    let canon = |class: Class| {
        let of = flow_type(&found.flow, class);
        match &stored {
            _ if tagged(of) => class,
            Some(stored) => stored.get(&class).copied().unwrap_or(class),
            None => Class::Original(of),
        }
    };
    let Emitted { program, .. } = emit(program, &found, &canon);
    debug_assert!(
        super::validate(&program).is_ok(),
        "a split program validates: {:?}",
        super::validate(&program)
    );
    Some(program)
}

struct Analysis {
    layouts: Layouts,
    flow: Flow,
    walks: Walks,
}

fn found(program: &Program, families: Families) -> Option<Analysis> {
    let layouts = Layouts::new(program, families);
    let followed = |at: usize| layouts.list(TypeId::at(at)) || layouts.numbers[at];
    if !(0..program.types().len()).any(followed) {
        return None;
    }
    let flow = solve(program, &layouts);
    let walks = walk(program, &flow, COPIES + program.functions().len())?;
    Some(Analysis {
        layouts,
        flow,
        walks,
    })
}

fn canonical_classes(
    program: &Program,
    assumed: &Assumed,
    found: &Analysis,
) -> Option<HashMap<Class, Class>> {
    let flow = &found.flow;
    let identity = |class: Class| class;
    let Emitted {
        program: first,
        classes,
    } = emit(program, found, &identity);
    // Width analysis only needs intervals, which are cheaper than relations.
    let recognised = first.recognition().into_owned();
    let fields = super::ranges::fields(&first, &recognised, assumed);
    let buckets = by_class(&first, &fields, &classes)
        .map(|(class, numbers)| (class, flow_type(flow, class), numbers))
        .filter(|&(_, of, _)| !found.layouts.tagged[of.index()])
        .map(|(class, of, numbers)| {
            let widths = numbers
                .into_iter()
                .map(|bounds| bucket(bounds, assumed.word));
            (class, of, widths.collect())
        });
    merged(buckets)
}

fn by_class(
    program: &Program,
    fields: &[Bounds],
    classes: &[(Class, TypeId)],
) -> impl Iterator<Item = (Class, Vec<Bounds>)> {
    let mut stored: Vec<(Class, Vec<Bounds>)> = Vec::new();
    let mut seen: HashMap<Class, usize> = HashMap::default();
    for &(class, ty) in classes {
        let numbers = numbers_of(program, fields, ty);
        if let Some(&at) = seen.get(&class) {
            for (was, now) in stored[at].1.iter_mut().zip(numbers) {
                *was = was.or(now);
            }
        } else {
            seen.insert(class, stored.len());
            stored.push((class, numbers));
        }
    }
    stored.into_iter()
}

fn merged(
    buckets: impl Iterator<Item = (Class, TypeId, Vec<u16>)>,
) -> Option<HashMap<Class, Class>> {
    let buckets: Vec<(Class, TypeId, Vec<u16>)> = buckets.collect();
    let mut home: HashMap<TypeId, &[u16]> = HashMap::default();
    for (class, of, widths) in &buckets {
        if matches!(class, Class::Original(_)) {
            home.insert(*of, widths);
        }
    }
    for (_, of, widths) in &buckets {
        home.entry(*of).or_insert(widths);
    }
    let mut interned: HashMap<&[u16], u16> = HashMap::default();
    let mut apart = false;
    let mut stored = HashMap::default();
    for (class, of, widths) in &buckets {
        let canon = if home[of] == widths.as_slice() {
            Class::Original(*of)
        } else {
            apart = true;
            let next = u16::try_from(interned.len()).unwrap_or(u16::MAX);
            Class::Merged(*of, *interned.entry(widths).or_insert(next))
        };
        stored.insert(*class, canon);
    }
    apart.then_some(stored)
}

/// Whether some type that `counts` has values of two families.
fn several(Analysis { flow, walks, .. }: &Analysis, counts: &dyn Fn(TypeId) -> bool) -> bool {
    let mut seen: HashMap<TypeId, Class> = HashMap::default();
    let mut differs = |node: Node, class: Class| {
        let ty = flow.types[node];
        counts(ty) && *seen.entry(ty).or_insert(class) != class
    };
    for walked in &walks.walked {
        for site in flow.sites[walked.id.index()].values() {
            let (Site::Value(nodes) | Site::Call(nodes)) = site;
            for &node in nodes {
                if differs(node, walks.class(flow, walked.round, node)) {
                    return true;
                }
            }
        }
    }
    flow.globals
        .iter()
        .any(|&(_, node)| differs(node, walks.class(flow, 0, node)))
}

fn numbers_of(program: &Program, fields: &[Bounds], ty: TypeId) -> Vec<Bounds> {
    let at = |ctor: CtorId, at: usize| {
        fields
            .get(super::ranges::slot(program, ctor, at))
            .copied()
            .unwrap_or(Bounds::ANY)
    };
    if let TypeShape::Sequence {
        push, recursive, ..
    } = type_shape(program, ty)
    {
        return vec![at(push, 1 - recursive)];
    }
    let mut numbers = Vec::new();
    for ctor in ctors_of(program, ty) {
        for (place, &field) in program.fields(ctor).iter().enumerate() {
            if natural(program, field) {
                numbers.push(at(ctor, place));
            }
        }
    }
    numbers
}

fn flow_type(flow: &Flow, class: Class) -> TypeId {
    match class {
        Class::Original(ty) | Class::Merged(ty, _) => ty,
        Class::Global(node) | Class::Fresh(node) => flow.types[node],
    }
}

fn bucket(bounds: Bounds, word: Option<u16>) -> u16 {
    bounds
        .width()
        .filter(|&width| word.is_none_or(|word| width <= word))
        .map_or(u16::MAX, |width| width.max(8).next_power_of_two())
}

fn candidates(program: &Program) -> Vec<bool> {
    (0..program.types().len())
        .map(|at| {
            let TypeShape::Sequence { element, push, .. } = type_shape(program, TypeId::at(at))
            else {
                return false;
            };
            program.fields(push).len() == 2 && natural(program, element)
        })
        .collect()
}

/// Following single-field wrappers, and choices other than tagged numbers,
/// has cost more than it saves.
fn has_numeric_fields(program: &Program) -> Vec<bool> {
    (0..program.types().len())
        .map(|at| {
            let TypeShape::Product { constructor } = type_shape(program, TypeId::at(at)) else {
                return false;
            };
            program
                .fields(constructor)
                .iter()
                .any(|&field| natural(program, field))
        })
        .collect()
}

fn natural(program: &Program, ty: TypeId) -> bool {
    matches!(type_shape(program, ty), TypeShape::Natural { .. })
}

/// A number in one of several forms: a choice whose every constructor holds
/// naturals and nothing else.
fn tagged_numbers(program: &Program) -> Vec<bool> {
    (0..program.types().len())
        .map(|at| {
            let ty = TypeId::at(at);
            matches!(type_shape(program, ty), TypeShape::Sum)
                && ctors_of(program, ty).into_iter().all(|ctor| {
                    let fields = program.fields(ctor);
                    !fields.is_empty() && fields.iter().all(|&field| natural(program, field))
                })
        })
        .collect()
}

fn solve(program: &Program, layouts: &Layouts) -> Flow {
    let count = program.functions().len();
    let mut flow = Flow {
        interfaces: vec![Interface::default(); count],
        summaries: vec![Vec::new(); count],
        sites: vec![HashMap::default(); count],
        ..Flow::default()
    };
    let policies = copy_policies(program);
    let recognised = program.recognition();
    let mut within = vec![false; count];
    for round in &program.graph().rounds {
        for &id in round {
            within[id.index()] = true;
            interface(program, layouts, &mut flow, id, policies[id.index()]);
        }
        for &id in round {
            followed(program, layouts, &within, &mut flow, id);
            if (recognised.sequences.get(id.index())).is_some_and(Option::is_some) {
                flow.join_lists(layouts, id);
            }
        }
        for &id in round {
            within[id.index()] = false;
            let summary = summarize(&mut flow, id);
            flow.summaries[id.index()] = summary;
        }
    }
    let entry = flow.interfaces[program.entry().index()].leaves.clone();
    flow.pin(&entry);
    flow
}

fn followed(program: &Program, layouts: &Layouts, within: &[bool], flow: &mut Flow, id: FnId) {
    let Some(body) = program.function(id).body() else {
        return;
    };
    let Interface { leaves, starts } = flow.interfaces[id.index()].clone();
    let mut locals: Vec<Leaves> = starts
        .windows(2)
        .map(|pair| leaves[pair[0]..pair[1]].to_vec())
        .collect();
    let result = leaves[starts[starts.len() - 1]..].to_vec();
    let mut walker = Walker {
        program,
        layouts,
        within,
        flow,
        sites: HashMap::default(),
    };
    let returned = walker.body(body, &mut locals);
    let sites = std::mem::take(&mut walker.sites);
    flow.unite(&returned, &result);
    flow.sites[id.index()] = sites;
}

fn interface(program: &Program, layouts: &Layouts, flow: &mut Flow, id: FnId, policy: CopyPolicy) {
    let mut leaves = Vec::new();
    let mut starts = Vec::new();
    for &ty in program.params(id) {
        starts.push(leaves.len());
        leaves.extend(flow.fresh_leaves(layouts, ty));
    }
    starts.push(leaves.len());
    leaves.extend(flow.fresh_leaves(layouts, program.function(id).result));
    if program.function(id).body().is_none() && !super::split::never_returns(program, id) {
        flow.pin(&leaves);
    } else {
        // Every call shares a tagged number's family, so that no family of
        // one asks for a copy of the definition.
        for (at, &node) in leaves.iter().enumerate() {
            let ty = flow.types[node];
            if policy == CopyPolicy::Shared || layouts.tagged[ty.index()] {
                let shared = flow.global(Global::Shared(id, at), ty);
                flow.union(node, shared);
            }
        }
    }
    flow.interfaces[id.index()] = Interface { leaves, starts };
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CopyPolicy {
    PerFamily,
    Shared,
}

const COPIED: usize = 24;

/// Analyze a large definition once to avoid spending more on its copies than
/// specialization saves.
fn copy_policies(program: &Program) -> Vec<CopyPolicy> {
    let recognised = program.recognition();
    program
        .function_ids()
        .map(|id| {
            let Some(body) = program.function(id).body() else {
                return CopyPolicy::Shared;
            };
            if recognised
                .sequences
                .get(id.index())
                .is_some_and(Option::is_some)
                || super::walk::within(program, body).take(COPIED + 1).count() <= COPIED
            {
                CopyPolicy::PerFamily
            } else {
                CopyPolicy::Shared
            }
        })
        .collect()
}

fn summarize(flow: &mut Flow, id: FnId) -> Vec<Group> {
    let mut groups: Vec<Group> = Vec::new();
    let mut by_root: HashMap<Node, usize> = HashMap::default();
    for (at, node) in flow.interfaces[id.index()]
        .leaves
        .clone()
        .into_iter()
        .enumerate()
    {
        let root = flow.find(node);
        let group = *by_root.entry(root).or_insert_with(|| {
            groups.push(Group {
                positions: Vec::new(),
                globals: Vec::new(),
                node,
            });
            groups.len() - 1
        });
        groups[group].positions.push(at);
    }
    for (_, node) in flow.globals.clone() {
        let root = flow.find(node);
        if let Some(&group) = by_root.get(&root) {
            groups[group].globals.push(node);
        }
    }
    groups
}

struct Walker<'a> {
    program: &'a Program,
    layouts: &'a Layouts,
    within: &'a [bool],
    flow: &'a mut Flow,
    sites: HashMap<ExprId, Site>,
}

impl Walker<'_> {
    /// Leaves `locals` as it found them.
    fn body(&mut self, body: Body, locals: &mut Vec<Leaves>) -> Leaves {
        let outer = locals.len();
        for &binding in self.program.bindings(body.bindings) {
            let leaves = self.expr(binding, locals);
            locals.push(leaves);
        }
        let returned = self.expr(body.tail, locals);
        locals.truncate(outer);
        returned
    }

    fn fit(&mut self, leaves: &[Node], ty: TypeId) -> Leaves {
        if leaves.len() == self.layouts.leaves(ty).len() {
            leaves.to_vec()
        } else {
            self.flow.fresh_leaves(self.layouts, ty)
        }
    }

    fn expr(&mut self, id: ExprId, locals: &mut Vec<Leaves>) -> Leaves {
        match self.program.expr(id) {
            Expr::Atom(atom) => locals[atom.0.index()].clone(),
            Expr::Static(value) => {
                let ty = self.program.constant(value).owner();
                let leaves = self.flow.fresh_leaves(self.layouts, ty);
                if !leaves.is_empty() {
                    self.sites.insert(id, Site::Value(leaves.clone()));
                }
                leaves
            }
            Expr::Con(ctor, fields) => self.con(id, ctor, self.program.atoms(fields), locals),
            Expr::Call(callee, args) => self.call(id, callee, self.program.atoms(args), locals),
            Expr::Match(on, arms) => self.matched(id, on, self.program.arms(arms), locals),
        }
    }

    fn matched(
        &mut self,
        id: ExprId,
        on: super::Atom,
        arms: &[Arm],
        locals: &mut Vec<Leaves>,
    ) -> Leaves {
        let scrutinee = locals[on.0.index()].clone();
        let scrutinee = match arms.first() {
            Some(arm) => self.fit(&scrutinee, self.program.ctor(arm.ctor).owner),
            None => scrutinee,
        };
        if !scrutinee.is_empty() {
            self.sites.insert(id, Site::Value(scrutinee.clone()));
        }
        let mut returned: Option<Leaves> = None;
        for arm in arms {
            let outer = locals.len();
            for at in 0..self.program.fields(arm.ctor).len() {
                let field = self.bound(arm.ctor, at, &scrutinee);
                locals.push(field);
            }
            let leaves = self.body(arm.body, locals);
            locals.truncate(outer);
            match &returned {
                // A diverging arm contributes no list families to the match
                // result.
                Some(first) if first.len() < leaves.len() => returned = Some(leaves),
                Some(first) => {
                    let first = first.clone();
                    self.flow.unite(&first, &leaves);
                }
                None => returned = Some(leaves),
            }
        }
        returned.unwrap_or_default()
    }

    fn bound(&mut self, ctor: CtorId, at: usize, scrutinee: &[Node]) -> Leaves {
        let (program, layouts) = (self.program, self.layouts);
        let owner = program.ctor(ctor).owner;
        let field = program.fields(ctor)[at];
        if layouts.opaque[owner.index()] {
            if layouts.followed(field) {
                self.flow.field(layouts, program, ctor, at)
            } else {
                Vec::new()
            }
        } else if layouts.list(owner) {
            if field == owner {
                scrutinee.to_vec()
            } else {
                Vec::new()
            }
        } else if layouts.followed(owner) {
            layouts.field(program, ctor, at, scrutinee).to_vec()
        } else {
            Vec::new()
        }
    }

    fn con(
        &mut self,
        id: ExprId,
        ctor: CtorId,
        fields: &[super::Atom],
        locals: &[Leaves],
    ) -> Leaves {
        let (program, layouts) = (self.program, self.layouts);
        let ty = program.ctor(ctor).owner;
        let types = program.fields(ctor);
        if layouts.opaque[ty.index()] {
            for (at, &field) in fields.iter().enumerate() {
                if layouts.followed(types[at]) {
                    let stored = self.fit(&locals[field.0.index()], types[at]);
                    let global = self.flow.field(layouts, program, ctor, at);
                    self.flow.unite(&stored, &global);
                }
            }
            return Vec::new();
        }
        if !layouts.followed(ty) {
            return Vec::new();
        }
        let leaves = self.flow.fresh_leaves(layouts, ty);
        for (at, &field) in fields.iter().enumerate() {
            let stored = self.fit(&locals[field.0.index()], types[at]);
            if layouts.list(ty) {
                if types[at] == ty {
                    self.flow.unite(&leaves, &stored);
                }
            } else {
                let into = layouts.field(program, ctor, at, &leaves).to_vec();
                self.flow.unite(&into, &stored);
            }
        }
        self.sites.insert(id, Site::Value(leaves.clone()));
        leaves
    }

    fn call(
        &mut self,
        id: ExprId,
        callee: FnId,
        args: &[super::Atom],
        locals: &[Leaves],
    ) -> Leaves {
        let function = self.program.function(callee);
        let params = self.program.params(callee);
        let mut nodes = Leaves::new();
        for (&atom, &ty) in args.iter().zip(params) {
            let stored = self.fit(&locals[atom.0.index()], ty);
            nodes.extend(stored);
        }
        let returned = self.flow.fresh_leaves(self.layouts, function.result);
        nodes.extend(returned.iter().copied());
        if super::split::never_returns(self.program, callee) {
            // A diverging call needs no result families, so it can use the
            // caller's expected families.
        } else if function.body().is_none() {
            self.flow.pin(&nodes);
        } else if self.within[callee.index()] {
            let interface = self.flow.interfaces[callee.index()].leaves.clone();
            self.flow.unite(&nodes, &interface);
        } else {
            for group in self.flow.summaries[callee.index()].clone() {
                let mut stored = group
                    .positions
                    .iter()
                    .map(|&at| nodes[at])
                    .chain(group.globals.iter().copied());
                if let Some(first) = stored.next() {
                    for other in stored {
                        self.flow.union(first, other);
                    }
                }
            }
        }
        self.sites.insert(id, Site::Call(nodes));
        returned
    }
}

struct Walked {
    id: FnId,
    context: Vec<Class>,
    round: usize,
    calls: HashMap<ExprId, usize>,
}

struct RoundWalk {
    inputs: HashMap<Node, Class>,
}

struct Walks {
    walked: Vec<Walked>,
    rounds: Vec<RoundWalk>,
    global: HashMap<Node, Class>,
}

impl Walks {
    fn class(&self, flow: &Flow, round: usize, node: Node) -> Class {
        let root = flow.root(node);
        if let Some(&class) = self.global.get(&root) {
            return class;
        }
        if let Some(&class) = self.rounds[round].inputs.get(&root) {
            return class;
        }
        Class::Fresh(root)
    }

    fn round(&mut self, inputs: HashMap<Node, Class>) -> usize {
        self.rounds.push(RoundWalk { inputs });
        self.rounds.len() - 1
    }
}

fn walk(program: &Program, flow: &Flow, most: usize) -> Option<Walks> {
    let mut copier = Copier {
        program,
        flow,
        round_of: round_of(program),
        walks: Walks {
            walked: Vec::new(),
            rounds: Vec::new(),
            global: global_classes(flow),
        },
        copies: HashMap::default(),
        entered: HashMap::default(),
    };
    // Retain definitions unreachable from the entry so they can still be
    // called.
    let mut walked = vec![false; program.functions().len()];
    let mut roots = std::iter::once(program.entry()).chain(
        program
            .function_ids()
            .filter(|&id| program.function(id).body().is_some()),
    );
    let mut next = 0;
    loop {
        if next == copier.walks.walked.len() {
            let Some(root) = roots.find(|id| !walked[id.index()]) else {
                break;
            };
            copier.root(root);
        }
        if copier.walks.walked.len() > most {
            return None;
        }
        walked[copier.walks.walked[next].id.index()] = true;
        let calls = copier.calls(next);
        copier.walks.walked[next].calls = calls;
        next += 1;
    }
    Some(copier.walks)
}

fn round_of(program: &Program) -> Vec<usize> {
    let mut round_of = vec![0; program.functions().len()];
    for (at, round) in program.graph().rounds.iter().enumerate() {
        for &id in round {
            round_of[id.index()] = at;
        }
    }
    round_of
}

fn global_classes(flow: &Flow) -> HashMap<Node, Class> {
    let mut global: HashMap<Node, Class> = HashMap::default();
    for &(key, node) in &flow.globals {
        if let Global::Pinned(ty) = key {
            global.insert(flow.root(node), Class::Original(ty));
        }
    }
    for &(key, node) in &flow.globals {
        if let Global::Field(..) | Global::Shared(..) = key {
            let root = flow.root(node);
            global.entry(root).or_insert(Class::Global(root));
        }
    }
    global
}

struct Copier<'a> {
    program: &'a Program,
    flow: &'a Flow,
    round_of: Vec<usize>,
    walks: Walks,
    copies: HashMap<(FnId, Vec<Class>), usize>,
    entered: HashMap<(usize, FnId, Vec<Class>), usize>,
}

impl Copier<'_> {
    fn enter(&mut self, id: FnId, context: Vec<Class>, round: usize) -> usize {
        let walks = &mut self.walks;
        *self.copies.entry((id, context.clone())).or_insert_with(|| {
            walks.walked.push(Walked {
                id,
                context,
                round,
                calls: HashMap::default(),
            });
            walks.walked.len() - 1
        })
    }

    fn root(&mut self, id: FnId) {
        let flow = self.flow;
        let inputs = flow.summaries[id.index()]
            .iter()
            .map(|group| {
                (
                    flow.root(group.node),
                    Class::Original(flow.types[group.node]),
                )
            })
            .collect();
        let round = self.walks.round(inputs);
        let context = flow.summaries[id.index()]
            .iter()
            .map(|group| self.walks.class(flow, round, group.node))
            .collect();
        self.enter(id, context, round);
    }

    fn calls(&mut self, at: usize) -> HashMap<ExprId, usize> {
        let (program, flow) = (self.program, self.flow);
        let (id, round) = (self.walks.walked[at].id, self.walks.walked[at].round);
        let mut calls = HashMap::default();
        let mut sites: Vec<_> = flow.sites[id.index()].iter().collect();
        sites.sort_by_key(|(expr, _)| expr.index());
        for (&expr, site) in sites {
            let Site::Call(nodes) = site else { continue };
            let Expr::Call(callee, _) = program.expr(expr) else {
                unreachable!("a call site is a call");
            };
            if program.function(callee).body().is_none() {
                continue;
            }
            let context: Vec<Class> = flow.summaries[callee.index()]
                .iter()
                .map(|group| self.walks.class(flow, round, nodes[group.positions[0]]))
                .collect();
            let into = if self.round_of[callee.index()] == self.round_of[id.index()] {
                round
            } else {
                self.entering(callee, &context)
            };
            let copy = self.enter(callee, context, into);
            calls.insert(expr, copy);
        }
        calls
    }

    fn entering(&mut self, callee: FnId, context: &[Class]) -> usize {
        let key = (self.round_of[callee.index()], callee, context.to_vec());
        if let Some(&at) = self.entered.get(&key) {
            return at;
        }
        let flow = self.flow;
        let inputs = flow.summaries[callee.index()]
            .iter()
            .zip(context)
            .map(|(group, &class)| (flow.root(group.node), class))
            .collect();
        let at = self.walks.round(inputs);
        self.entered.insert(key, at);
        at
    }
}

#[derive(Clone, Copy)]
struct FieldLayout<'a> {
    layouts: &'a Layouts,
    flow: &'a Flow,
}

struct FieldTypes {
    fields: Vec<TypeId>,
    originals: Vec<TypeId>,
}

struct Typed<'c> {
    canon: &'c dyn Fn(Class) -> Class,
    lists: HashMap<Class, TypeId>,
    specialized_types: HashMap<(TypeId, Option<Class>, Vec<TypeId>), TypeId>,
    order: Vec<(Class, TypeId)>,
    seen: HashSet<(Class, TypeId)>,
}

impl Typed<'_> {
    fn list(&mut self, program: &mut Program, flow: &Flow, class: Class) -> TypeId {
        let class = (self.canon)(class);
        if let Some(&ty) = self.lists.get(&class) {
            return ty;
        }
        let of = flow_type(flow, class);
        let ty = if let Class::Original(_) = class {
            of
        } else {
            let suffix = format!("#{}", self.order.len());
            program.copy_type(of, &suffix, &mut |_, _, field, id| {
                if field == of { id } else { field }
            })
        };
        self.lists.insert(class, ty);
        self.order.push((class, ty));
        ty
    }

    fn of(
        &mut self,
        program: &mut Program,
        layout: FieldLayout<'_>,
        ty: TypeId,
        classes: &[Class],
    ) -> TypeId {
        let FieldLayout { layouts, flow } = layout;
        if !layouts.followed(ty) {
            return ty;
        }
        if layouts.list(ty) {
            return self.list(program, flow, classes[0]);
        }
        let own = layouts.numbers[ty.index()].then(|| (self.canon)(classes[0]));
        let FieldTypes { fields, originals } = self.fields(program, layout, ty, classes);
        let kept = own.is_none_or(|class| matches!(class, Class::Original(_)));
        let stored = if kept && fields == originals {
            ty
        } else if let Some(&stored) = self.specialized_types.get(&(ty, own, fields.clone())) {
            return stored;
        } else {
            let suffix = format!("#{}", self.specialized_types.len());
            let mut next = fields.iter().copied();
            let stored = program.copy_type(ty, &suffix, &mut |_, _, _, _| {
                next.next().expect("a field's type")
            });
            self.specialized_types.insert((ty, own, fields), stored);
            stored
        };
        if let Some(class) = own
            && self.seen.insert((class, stored))
        {
            self.order.push((class, stored));
        }
        stored
    }

    /// Fields follow constructor order.
    fn fields(
        &mut self,
        program: &mut Program,
        layout: FieldLayout<'_>,
        ty: TypeId,
        classes: &[Class],
    ) -> FieldTypes {
        let layouts = layout.layouts;
        let mut fields = Vec::new();
        let mut originals = Vec::new();
        for ctor in ctors_of(program, ty) {
            let types = program.fields(ctor).to_vec();
            for (at, field) in types.into_iter().enumerate() {
                let start = layouts.offsets[ctor.index()][at];
                let count = layouts.leaves(field).len();
                let stored = self.of(program, layout, field, &classes[start..start + count]);
                fields.push(stored);
                originals.push(field);
            }
        }
        FieldTypes { fields, originals }
    }
}

struct Emitted {
    program: Program,
    classes: Vec<(Class, TypeId)>,
}

fn emit(program: &Program, found: &Analysis, canon: &dyn Fn(Class) -> Class) -> Emitted {
    let mut out = program.clone();
    let mut typed = Typed {
        canon,
        lists: HashMap::default(),
        specialized_types: HashMap::default(),
        order: Vec::new(),
        seen: HashSet::default(),
    };
    let Declarations { ids, first } = declared(program, found, &mut typed, &mut out);
    retype_fields(program, found, &mut typed, &mut out);
    let Analysis {
        layouts,
        flow,
        walks,
    } = found;
    let mut bodies = Vec::new();
    for WrittenDefinition { walk: at, id } in first {
        let walked = &walks.walked[at];
        let body = program
            .function(walked.id)
            .body()
            .expect("a walked definition has a body");
        let mut writer = Writer {
            program,
            layouts,
            flow,
            walks,
            typed: &mut typed,
            walked,
            ids: &ids,
        };
        let body = writer.body(&mut out, body);
        bodies.push(FunctionBody::new(id, body));
    }
    out.replace_bodies(bodies);
    Emitted {
        program: out,
        classes: typed.order,
    }
}

struct Declarations {
    ids: Vec<FnId>,
    first: Vec<WrittenDefinition>,
}

struct WrittenDefinition {
    walk: usize,
    id: FnId,
}

/// For each canonical context, the first walk determines the emitted
/// definition.
fn declared(
    program: &Program,
    analysis: &Analysis,
    typed: &mut Typed<'_>,
    out: &mut Program,
) -> Declarations {
    let walks = &analysis.walks;
    let mut written: HashMap<(FnId, Vec<Class>), FnId> = HashMap::default();
    let mut used = vec![false; program.functions().len()];
    let mut ids = Vec::with_capacity(walks.walked.len());
    let mut first = Vec::new();
    for (at, walked) in walks.walked.iter().enumerate() {
        let context: Vec<Class> = walked
            .context
            .iter()
            .map(|&class| (typed.canon)(class))
            .collect();
        let key = (walked.id, context);
        if let Some(&id) = written.get(&key) {
            ids.push(id);
            continue;
        }
        let signature = signature(program, analysis, walked, typed, out);
        let (params, result) = signature.split_at(signature.len() - 1);
        let id = if used[walked.id.index()] {
            out.copy_function(walked.id, &format!("#{at}"), params, result[0])
        } else {
            used[walked.id.index()] = true;
            out.retype_function(walked.id, params, result[0]);
            walked.id
        };
        written.insert(key, id);
        ids.push(id);
        first.push(WrittenDefinition { walk: at, id });
    }
    Declarations { ids, first }
}

fn signature(
    program: &Program,
    Analysis {
        layouts,
        flow,
        walks,
    }: &Analysis,
    walked: &Walked,
    typed: &mut Typed<'_>,
    out: &mut Program,
) -> Vec<TypeId> {
    let Interface { leaves, starts } = &flow.interfaces[walked.id.index()];
    let classes: Vec<Class> = leaves
        .iter()
        .map(|&node| walks.class(flow, walked.round, node))
        .collect();
    program
        .params(walked.id)
        .iter()
        .copied()
        .chain([program.function(walked.id).result])
        .enumerate()
        .map(|(place, ty)| {
            let end = starts.get(place + 1).copied().unwrap_or(leaves.len());
            typed.of(
                out,
                FieldLayout { layouts, flow },
                ty,
                &classes[starts[place]..end],
            )
        })
        .collect()
}

fn retype_fields(
    program: &Program,
    Analysis {
        layouts,
        flow,
        walks,
    }: &Analysis,
    typed: &mut Typed<'_>,
    out: &mut Program,
) {
    let mut fields: Vec<(CtorId, usize)> = flow
        .globals
        .iter()
        .filter_map(|&(key, _)| match key {
            Global::Field(ctor, at, _) => Some((ctor, at)),
            Global::Pinned(_) | Global::Shared(..) => None,
        })
        .collect();
    fields.sort_by_key(|&(ctor, at)| (ctor.index(), at));
    fields.dedup();
    for (ctor, at) in fields {
        let ty = program.fields(ctor)[at];
        let classes: Vec<Class> = (0..layouts.leaves(ty).len())
            .map(|leaf| {
                let node = flow.global_nodes[&Global::Field(ctor, at, leaf)];
                walks.class(flow, 0, node)
            })
            .collect();
        let stored = typed.of(out, FieldLayout { layouts, flow }, ty, &classes);
        if stored != ty {
            out.retype_field(ctor, at, stored);
        }
    }
}

struct Writer<'a, 'c> {
    program: &'a Program,
    layouts: &'a Layouts,
    flow: &'a Flow,
    walks: &'a Walks,
    typed: &'a mut Typed<'c>,
    walked: &'a Walked,
    ids: &'a [FnId],
}

impl Writer<'_, '_> {
    fn ty(&mut self, out: &mut Program, ty: TypeId, leaves: &[Node]) -> TypeId {
        let classes: Vec<Class> = leaves
            .iter()
            .map(|&node| self.walks.class(self.flow, self.walked.round, node))
            .collect();
        self.typed.of(
            out,
            FieldLayout {
                layouts: self.layouts,
                flow: self.flow,
            },
            ty,
            &classes,
        )
    }

    fn ctor(&mut self, out: &mut Program, ctor: CtorId, leaves: &[Node]) -> CtorId {
        let owner = self.program.ctor(ctor).owner;
        let ty = self.ty(out, owner, leaves);
        self.ctor_of(out, ctor, ty)
    }

    /// `ctor` as `ty` has it, which is its owner or a copy of that.
    fn ctor_of(&self, out: &Program, ctor: CtorId, ty: TypeId) -> CtorId {
        if ty == self.program.ctor(ctor).owner {
            return ctor;
        }
        out.ctor_at(ty, self.program.tag(ctor))
    }

    fn body(&mut self, out: &mut Program, body: Body) -> Body {
        let bindings: Vec<ExprId> = self
            .program
            .bindings(body.bindings)
            .iter()
            .map(|&binding| self.expr(out, binding))
            .collect();
        let tail = self.expr(out, body.tail);
        out.terms.store_body(&bindings, tail)
    }

    fn expr(&mut self, out: &mut Program, id: ExprId) -> ExprId {
        let site = self.flow.sites[self.walked.id.index()].get(&id).cloned();
        let expr = match (self.program.expr(id), site) {
            (Expr::Static(value), Some(Site::Value(leaves))) => {
                Expr::Static(self.constant(out, value, &leaves))
            }
            (Expr::Con(ctor, fields), Some(Site::Value(leaves))) => {
                Expr::Con(self.ctor(out, ctor, &leaves), fields)
            }
            (Expr::Call(_, args), Some(Site::Call(_))) => match self.walked.calls.get(&id) {
                Some(&at) => Expr::Call(self.ids[at], args),
                None => self.program.expr(id),
            },
            (Expr::Match(on, arms), site) => {
                let program = self.program;
                let arms = program.arms(arms);
                let matched = match (&site, arms.first()) {
                    (Some(Site::Value(leaves)), Some(arm)) => {
                        Some(self.ty(out, program.ctor(arm.ctor).owner, leaves))
                    }
                    _ => None,
                };
                let arms: Vec<Arm> = arms
                    .iter()
                    .map(|arm| Arm {
                        ctor: matched.map_or(arm.ctor, |ty| self.ctor_of(out, arm.ctor, ty)),
                        body: self.body(out, arm.body),
                    })
                    .collect();
                Expr::Match(on, out.terms.store_arms(&arms))
            }
            (expr, _) => expr,
        };
        out.terms.push_at(expr, self.program.terms.place(id))
    }

    fn constant(&mut self, out: &mut Program, value: ConstId, leaves: &[Node]) -> ConstId {
        let owner = self.program.constant(value).owner();
        let ty = self.ty(out, owner, leaves);
        if ty == owner {
            value
        } else {
            out.retype_constant(value, ty)
        }
    }
}
