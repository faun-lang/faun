//! A type of its own for each list of numbers that never meets another.
//!
//! What a target holds a list's elements in is worked out of what every
//! value built into its type's elements can be, which is all a reader of
//! one can know: so one list of large numbers anywhere in a program had
//! every list of numbers held as naturals, however small the numbers of
//! the others. A list is a value of its type, though, and only meets
//! another where one is built onto, handed or answered as, or stored and
//! read back as, the other.
//!
//! So each list is followed from where it is made to everywhere it goes:
//! the lists that meet are one family, and each family is given a type of
//! its own, built as the one it had is. A definition one family is handed
//! to is copied for it, so that two lists walked by one definition still
//! do not meet; what a definition does with what it is handed is worked
//! out once, as which of its lists are one family and which are those of
//! a field, and what it is called with says which families those are.
//!
//! A pair, a record or a choice holding lists is followed as the lists it
//! holds, each one its own: two pairs of lists are two pairs of families,
//! and a pair is given a type of its own wherever a list in it is. A list
//! in a field of a type that holds itself, as a list of lists does, is
//! one family wherever that field is read; and one handed out of the
//! program, or into it, is of the type it had.
//!
//! A pair or a record holding numbers is held as wide as any value of its
//! type holds them, too, for the same reason: deflate's best match was two
//! naturals because some other pair of naturals was. So such a value is
//! followed as a list is, its own numbers one more family beside those of
//! the lists it holds: each pair built is its own until it meets another,
//! and a pair taken apart and built again is a new one, met only where the
//! two are handed, answered or stored as one.
//!
//! A family a type of its own would hold no narrower than another is not
//! worth a copy of everything it is walked by: each family's numbers are
//! worked out as their own once, and families held alike are one again.
//! Those held as what the program is handed or hands out are of the type
//! they had; where nothing out there holds a value of a type, so are those
//! held as its first family is.

use super::program::FunctionBody;
use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::model::{Arm, Body, ConstId, CtorId, Expr, ExprId, FnId, TypeId};
use super::{Assumed, Bounds, Program, TypeShape, type_shape};

/// Most definitions a split may make, beyond the program's own, before it
/// is given up: past that, copying costs more than the lists save.
const COPIES: usize = 4096;

/// Most lists a value of one type is followed as: a type holding more is
/// followed as one holding itself is.
const LEAVES: usize = 32;

/// A list's place in the flow of lists: a node of the union of families.
type Node = usize;

/// The lists a value holds, in order: see [`Layouts`].
type Leaves = Vec<Node>;

/// Where a family is known outside any one definition.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Global {
    /// Handed out of the program or into it: the type it had.
    Pinned(TypeId),
    /// The `leaf`th list held in a field of a type that holds itself.
    Field(CtorId, usize, usize),
    /// The `leaf`th list among a definition's parameters and answer, of a
    /// definition too large to copy for each family it is handed.
    Shared(FnId, usize),
}

/// What a list in one copy of a definition is a list of.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum Class {
    /// The type the program gave it.
    Original(TypeId),
    /// The family of a field, by its node.
    Global(Node),
    /// A family made within the program, by its node.
    Fresh(Node),
    /// Families whose elements are held alike.
    Merged(TypeId, u16),
}

/// What a site in a body says of lists.
#[derive(Clone, Debug)]
enum Site {
    /// A value made, or taken apart, holding these lists.
    Value(Leaves),
    /// A call, by the lists of each argument and then of its answer, end
    /// to end.
    Call(Leaves),
}

/// Lists among a definition's parameters and answer, by place end to end,
/// that are one family, and the fields that family is held in.
#[derive(Clone, Debug)]
struct Group {
    positions: Vec<usize>,
    globals: Vec<Node>,
    node: Node,
}

/// Which lists each type's values hold.
struct Layouts {
    /// The type of each list a value of each type holds, in order: a list
    /// of numbers holds itself, a type holding itself or too many holds
    /// none, and any other holds those its constructors' fields hold, end
    /// to end, after itself where it holds numbers of its own.
    leaves: Vec<Vec<TypeId>>,
    /// Whether a type holds itself, or too many lists: its fields' lists
    /// are each one family wherever they are read.
    opaque: Vec<bool>,
    /// Whether a type is a list of numbers.
    lists: Vec<bool>,
    /// Whether a type holds numbers in fields of its own: its first leaf
    /// is then itself, the family its numbers are.
    numbers: Vec<bool>,
    /// Where each field's lists start among its type's.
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
        let stored = if matches!(families, Families::SequencesAndProducts) {
            has_numeric_fields(program)
        } else {
            vec![false; count]
        };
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

    /// Whether a value of `ty` is followed as the lists it holds.
    fn followed(&self, ty: TypeId) -> bool {
        !self.leaves[ty.index()].is_empty()
    }

    /// Whether `ty` is a list of numbers itself.
    fn list(&self, ty: TypeId) -> bool {
        self.lists[ty.index()]
    }

    /// The lists of field `at` of `ctor`, among those of `of`.
    fn field<'a>(&self, program: &Program, ctor: CtorId, at: usize, of: &'a [Node]) -> &'a [Node] {
        let start = self.offsets[ctor.index()][at];
        let ty = program.fields(ctor)[at];
        &of[start..start + self.leaves(ty).len()]
    }
}

/// Each constructor of `ty`, in tag order.
fn ctors_of(program: &Program, ty: TypeId) -> Vec<CtorId> {
    (0..program.ctors(ty).len())
        .map(|tag| program.ctor_at(ty, u32::try_from(tag).expect("a tag fits")))
        .collect()
}

/// Which types lie on a cycle of the types their fields are.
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
    /// The type of the list at each node.
    types: Vec<TypeId>,
    globals: Vec<(Global, Node)>,
    global_nodes: HashMap<Global, Node>,
    /// Each definition's parameters' and answer's lists, end to end, and
    /// where each parameter's start.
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

    fn global(&mut self, global: Global, ty: TypeId) -> Node {
        if let Some(&node) = self.global_nodes.get(&global) {
            return node;
        }
        let node = self.fresh(ty);
        self.global_nodes.insert(global, node);
        self.globals.push((global, node));
        node
    }

    /// The lists of field `at` of `ctor`, a field of a type holding itself.
    fn field(&mut self, layouts: &Layouts, program: &Program, ctor: CtorId, at: usize) -> Leaves {
        let ty = program.fields(ctor)[at];
        layouts
            .leaves(ty)
            .iter()
            .enumerate()
            .map(|(leaf, &of)| self.global(Global::Field(ctor, at, leaf), of))
            .collect()
    }

    /// Every list handed to or answered by something out there is of the
    /// type it had.
    fn pin(&mut self, leaves: &[Node]) {
        for &node in leaves {
            let ty = self.types[node];
            let pinned = self.global(Global::Pinned(ty), ty);
            self.union(node, pinned);
        }
    }
}

/// `program` with each family of lists of numbers given a type of its own,
/// where any family is held more narrowly so, and the constructors of each
/// new type beside those of the one it was built as.
pub(super) fn split(program: &Program, assumed: &Assumed) -> Option<Program> {
    // Pairs and records are followed only where lists already are: how
    // wide each family's numbers are is then worked out once for both,
    // and where no two lists of a type are apart, working it out costs a
    // small program more than its pairs have been seen to save. Where
    // following them too would copy more than is worth it, lists alone
    // are still followed.
    let lists = found(program, Families::Sequences)?;
    if !several(&lists.flow, &lists.walks) {
        return None;
    }
    let found = found(program, Families::SequencesAndProducts).unwrap_or(lists);
    let stored = canonical_classes(program, assumed, &found)?;
    let canon = |class: Class| stored.get(&class).copied().unwrap_or(class);
    let Emitted { program, .. } = emit(program, &found, &canon);
    debug_assert!(
        super::validate(&program).is_ok(),
        "a split program validates: {:?}",
        super::validate(&program)
    );
    Some(program)
}

/// The lists, and the values holding numbers of their own, of `program`
/// followed to their families, and every copy of a definition those make:
/// nothing where there are too many copies.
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

/// Each family as one of those held alike: the type it had where its
/// numbers are held as that type's are, and otherwise one for all those
/// held as it is. Nothing, where every family is held as its type's.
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
        ..
    } = emit(program, found, &identity);
    // Only how wide each family's numbers are is wanted of it, which
    // intervals answer sooner than relations do.
    let recognised = first.recognition().into_owned();
    let fields = super::ranges::fields(&first, &recognised, assumed);
    let buckets = by_class(&first, &fields, &classes).map(|(class, numbers)| {
        let widths = numbers
            .into_iter()
            .map(|bounds| bucket(bounds, assumed.word));
        (class, flow_type(flow, class), widths.collect())
    });
    merged(buckets)
}

/// What each class's numbers can be, as `fields` says, joined over every
/// type it was given, in the order the classes were first given one.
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

/// Each class as the one its numbers are held as: the type it had for
/// those held as the type's own values are, or as the first of a type
/// whose own values are none of them, and otherwise one for all of that
/// type held alike. Nothing, where no type's are held two ways.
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

/// Whether any type's lists are of more than one family: otherwise there
/// is nothing to hold apart, and nothing to work out of what is.
fn several(flow: &Flow, walks: &Walks) -> bool {
    let mut seen: HashMap<TypeId, Class> = HashMap::default();
    let mut differs =
        |node: Node, class: Class| *seen.entry(flow.types[node]).or_insert(class) != class;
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

/// What the numbers a value of `ty` holds of its own can be, as `fields`
/// says: a list's elements, or each field of a number in each of its
/// constructors.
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
            if matches!(type_shape(program, field), TypeShape::Natural { .. }) {
                numbers.push(at(ctor, place));
            }
        }
    }
    numbers
}

/// The type a class's lists had in the program.
fn flow_type(flow: &Flow, class: Class) -> TypeId {
    match class {
        Class::Original(ty) | Class::Merged(ty, _) => ty,
        Class::Global(node) | Class::Fresh(node) => flow.types[node],
    }
}

/// How a family's elements are held, as wide as a target would hold them.
/// A number wider than a word is held as a natural is.
fn bucket(bounds: Bounds, word: Option<u16>) -> u16 {
    bounds
        .width()
        .filter(|&width| word.is_none_or(|word| width <= word))
        .map_or(u16::MAX, |width| width.max(8).next_power_of_two())
}

/// Which types are lists of numbers: lists whose elements' holding is
/// worked out of what they are.
fn candidates(program: &Program) -> Vec<bool> {
    (0..program.types().len())
        .map(|at| {
            let TypeShape::Sequence { element, push, .. } = type_shape(program, TypeId::at(at))
            else {
                return false;
            };
            program.fields(push).len() == 2
                && matches!(type_shape(program, element), TypeShape::Natural { .. })
        })
        .collect()
}

/// Which types are pairs or records holding a number in a field of their
/// own: what one such field can be is worked out of every value of its
/// constructor, as a list's elements are. A choice, or a type wrapping one
/// value, is not followed, which costs more than it has been seen to save.
fn has_numeric_fields(program: &Program) -> Vec<bool> {
    (0..program.types().len())
        .map(|at| {
            let TypeShape::Product { constructor } = type_shape(program, TypeId::at(at)) else {
                return false;
            };
            program
                .fields(constructor)
                .iter()
                .any(|&field| matches!(type_shape(program, field), TypeShape::Natural { .. }))
        })
        .collect()
}

/// Every definition's families, its callees' before its own.
fn solve(program: &Program, layouts: &Layouts) -> Flow {
    let count = program.functions().len();
    let mut flow = Flow {
        interfaces: vec![Interface::default(); count],
        summaries: vec![Vec::new(); count],
        sites: vec![HashMap::default(); count],
        ..Flow::default()
    };
    let rounds = super::calls::rounds(&super::calls::graph(program));
    let copied = copied_per_family(program);
    let mut within = vec![false; count];
    for round in &rounds {
        for &id in round {
            within[id.index()] = true;
            interface(program, layouts, &mut flow, (id, copied[id.index()]));
        }
        for &id in round {
            followed(program, layouts, (&within, &mut flow), id);
        }
        for &id in round {
            within[id.index()] = false;
            let summary = summarize(&mut flow, id);
            flow.summaries[id.index()] = summary;
        }
    }
    // What the entry is handed and answers is the program's own.
    let entry = flow.interfaces[program.entry().index()].leaves.clone();
    flow.pin(&entry);
    flow
}

/// The families `id`'s body makes and meets.
fn followed(program: &Program, layouts: &Layouts, (within, flow): (&[bool], &mut Flow), id: FnId) {
    let Some(body) = program.function(id).body() else {
        return;
    };
    let Interface { leaves, starts } = flow.interfaces[id.index()].clone();
    let locals: Vec<Leaves> = starts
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
    let returned = walker.body(body, locals);
    let sites = std::mem::take(&mut walker.sites);
    flow.unite(&returned, &result);
    flow.sites[id.index()] = sites;
}

/// The lists `id` is handed and answers, each of the type it had where
/// something out there answers it, and each one family wherever it is
/// called where it is not `copied` for each family.
fn interface(program: &Program, layouts: &Layouts, flow: &mut Flow, (id, copied): (FnId, bool)) {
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
    } else if !copied {
        for (at, &node) in leaves.iter().enumerate() {
            let ty = flow.types[node];
            let shared = flow.global(Global::Shared(id, at), ty);
            flow.union(node, shared);
        }
    }
    flow.interfaces[id.index()] = Interface { leaves, starts };
}

/// Most terms a definition may hold and still be copied for each family
/// it is handed, rather than handed all of them as one.
const COPIED: usize = 24;

/// Which definitions are copied for each family they are handed: those a
/// rule answers, whose copies are not walked, and the small. A larger one
/// is walked once whatever it is handed, and working out a copy for each
/// family costs what it saves.
fn copied_per_family(program: &Program) -> Vec<bool> {
    let recognised = program.recognition();
    program
        .function_ids()
        .map(|id| {
            let Some(body) = program.function(id).body() else {
                return false;
            };
            recognised
                .sequences
                .get(id.index())
                .is_some_and(Option::is_some)
                || super::walk::within(program, body).take(COPIED + 1).count() <= COPIED
        })
        .collect()
}

/// Which of `id`'s lists are one family, and the fields each family is
/// held in.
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
    /// Which definitions are in the round being walked.
    within: &'a [bool],
    flow: &'a mut Flow,
    sites: HashMap<ExprId, Site>,
}

impl Walker<'_> {
    fn body(&mut self, body: Body, mut locals: Vec<Leaves>) -> Leaves {
        for &binding in self.program.bindings(body.bindings) {
            let leaves = self.expr(binding, &locals);
            locals.push(leaves);
        }
        self.expr(body.tail, &locals)
    }

    /// `leaves`, as many as a value of `ty` holds: fresh where a value
    /// that never comes holds none.
    fn fit(&mut self, leaves: &[Node], ty: TypeId) -> Leaves {
        if leaves.len() == self.layouts.leaves(ty).len() {
            leaves.to_vec()
        } else {
            self.flow.fresh_leaves(self.layouts, ty)
        }
    }

    fn expr(&mut self, id: ExprId, locals: &[Leaves]) -> Leaves {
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

    /// The lists a match answers, taking apart what `on` holds.
    fn matched(&mut self, id: ExprId, on: super::Atom, arms: &[Arm], locals: &[Leaves]) -> Leaves {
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
            let mut inner = locals.to_vec();
            for at in 0..self.program.fields(arm.ctor).len() {
                inner.push(self.bound(arm.ctor, at, &scrutinee));
            }
            let leaves = self.body(arm.body, inner);
            match &returned {
                // An arm that never comes back, as one calling what never
                // returns, answers no lists, whatever the others answer:
                // theirs are the match's.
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

    /// The lists an arm binds as field `at` of `ctor`, taking apart a
    /// value holding `scrutinee`.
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
            // What never comes back answers no list: what it is said to
            // answer is whatever its caller wants.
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

/// One copy of a definition: its families, as one walk through its round
/// found them.
struct Walked {
    id: FnId,
    context: Vec<Class>,
    /// The walk through a round it was found in.
    round: usize,
    /// The copy each call in its body calls, by the call.
    calls: HashMap<ExprId, usize>,
}

/// One walk through a round of definitions, entered at one of them with
/// its families known: each family the round makes within is that walk's.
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

/// Every copy of every definition, by the families each is handed, or
/// nothing where there are more than `most`.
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
    // The entry is walked first; then each definition it does not reach,
    // handed what it was, so that what calls it still can.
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

/// Each definition's round of the call graph.
fn round_of(program: &Program) -> Vec<usize> {
    let mut round_of = vec![0; program.functions().len()];
    for (at, round) in super::calls::rounds(&super::calls::graph(program))
        .iter()
        .enumerate()
    {
        for &id in round {
            round_of[id.index()] = at;
        }
    }
    round_of
}

/// Each family known outside any one definition: of the type it had where
/// handed out or in, and otherwise its own.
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

/// Finds each copy of each definition.
struct Copier<'a> {
    program: &'a Program,
    flow: &'a Flow,
    /// Each definition's round of the call graph.
    round_of: Vec<usize>,
    walks: Walks,
    /// Each copy, by its definition and the families it is handed.
    copies: HashMap<(FnId, Vec<Class>), usize>,
    /// Each walk through a round, by the round, where it is entered and
    /// the families it is handed there.
    entered: HashMap<(usize, FnId, Vec<Class>), usize>,
}

impl Copier<'_> {
    /// The copy of `id` handed `context`, found in walk `round`.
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

    /// `id`, nothing calling it, handed lists of the types it had.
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

    /// The copy each call in copy `at` calls.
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

    /// The walk through `callee`'s round entered at it, handed `context`.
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

/// The types each class's lists are given, and each value holding them.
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
    /// Each type given a value of a type holding numbers of its own or
    /// lists, by that type, its own numbers' class and its fields' types.
    specialized_types: HashMap<(TypeId, Option<Class>, Vec<TypeId>), TypeId>,
    /// Each class of numbers held of their own, and each type it is given.
    order: Vec<(Class, TypeId)>,
    seen: HashSet<(Class, TypeId)>,
}

impl Typed<'_> {
    /// The type of a list of `class`.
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

    /// The type of a value of `ty` holding lists of `classes`.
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

    /// The types of the fields of a value of `ty` holding `classes`, and
    /// the types they had, each constructor's end to end.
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

/// What one emission wrote: the program, the constructors of its new types
/// beside those they were copied from, and each list class's type.
struct Emitted {
    program: Program,
    classes: Vec<(Class, TypeId)>,
}

/// The program with each copy written, each list's type as `canon` says
/// its class is held.
fn emit(program: &Program, found: &Analysis, canon: &dyn Fn(Class) -> Class) -> Emitted {
    let mut out = program.clone();
    let mut typed = Typed {
        canon,
        lists: HashMap::default(),
        specialized_types: HashMap::default(),
        order: Vec::new(),
        seen: HashSet::default(),
    };
    let (ids, first) = declared(program, found, &mut typed, &mut out);
    retype_fields(program, found, &mut typed, &mut out);
    let Analysis {
        layouts,
        flow,
        walks,
    } = found;
    let mut bodies = Vec::new();
    for (at, id) in first {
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

/// Each copy declared, once for each context it is handed as `canon`
/// says, by the first walk that found it: the definition each walk is
/// written as, and each written one beside the walk writing it.
fn declared(
    program: &Program,
    analysis: &Analysis,
    typed: &mut Typed<'_>,
    out: &mut Program,
) -> (Vec<FnId>, Vec<(usize, FnId)>) {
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
        let signature = signature(program, analysis, walked, (typed, out));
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
        first.push((at, id));
    }
    (ids, first)
}

/// The types copy `walked` is handed and, last, answers.
fn signature(
    program: &Program,
    Analysis {
        layouts,
        flow,
        walks,
    }: &Analysis,
    walked: &Walked,
    (typed, out): (&mut Typed<'_>, &mut Program),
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

/// Each field of a type holding itself, of the type of what it holds
/// wherever it is read.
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

/// Writes one copy's body, each value holding lists made or taken apart in
/// it of the type its lists' families say, and each call to the copy it
/// calls.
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
    /// The type of a value of `ty` holding `leaves`.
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

    /// `ctor`, of the type a value holding `leaves` is given.
    fn ctor(&mut self, out: &mut Program, ctor: CtorId, leaves: &[Node]) -> CtorId {
        let owner = self.program.ctor(ctor).owner;
        let ty = self.ty(out, owner, leaves);
        if ty == owner {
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
                let arms: Vec<Arm> = self.program.arms(arms).to_vec();
                let arms: Vec<Arm> = arms
                    .into_iter()
                    .map(|arm| {
                        let ctor = match &site {
                            Some(Site::Value(leaves)) => self.ctor(out, arm.ctor, leaves),
                            _ => arm.ctor,
                        };
                        Arm {
                            ctor,
                            body: self.body(out, arm.body),
                        }
                    })
                    .collect();
                Expr::Match(on, out.terms.store_arms(&arms))
            }
            (expr, _) => expr,
        };
        out.terms.push(expr)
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
