use barb::{Bounds, CtorId, ExprId, FnId, TypeId};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Node(usize);

impl Node {
    pub(super) const fn index(self) -> usize {
        self.0
    }
}

#[derive(Clone, Copy)]
pub(super) struct Site {
    pub function: FnId,
    pub expression: Option<ExprId>,
}

impl Site {
    pub(super) const fn definition(function: FnId) -> Self {
        Self {
            function,
            expression: None,
        }
    }

    pub(super) const fn expression(function: FnId, expression: ExprId) -> Self {
        Self {
            function,
            expression: Some(expression),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Place {
    pub ctor: CtorId,
    pub at: usize,
    pub ty: TypeId,
}

#[derive(Clone, Copy)]
pub(super) enum Evidence {
    Stored(Bounds),
    Constant(usize),
    Computed,
    Opaque,
    Slice(Node),
    Peeled,
    Indexed,
    Grown,
}

pub(super) struct Event {
    pub node: Node,
    pub evidence: Evidence,
    pub site: Site,
}

struct Set {
    parent: Node,
    size: usize,
    places: usize,
    joined: Option<Site>,
    ty: TypeId,
}

#[derive(Default)]
pub(super) struct Graph {
    sets: Vec<Set>,
    pub events: Vec<Event>,
    pub places: Vec<(Node, Place)>,
}

impl Graph {
    pub(super) fn node(&mut self, ty: TypeId) -> Node {
        let node = Node(self.sets.len());
        self.sets.push(Set {
            parent: node,
            size: 1,
            places: 0,
            joined: None,
            ty,
        });
        node
    }

    pub(super) fn place(&mut self, place: Place) -> Node {
        let node = self.node(place.ty);
        self.sets[node.index()].places = 1;
        self.places.push((node, place));
        node
    }

    pub(super) fn note(&mut self, node: Node, evidence: Evidence, site: Site) {
        self.events.push(Event {
            node,
            evidence,
            site,
        });
    }

    pub(super) fn join(&mut self, a: Node, b: Node, site: Site) {
        let (mut a, mut b) = (self.root(a), self.root(b));
        if a == b {
            return;
        }
        if self.sets[a.index()].size < self.sets[b.index()].size {
            std::mem::swap(&mut a, &mut b);
        }
        let small = &mut self.sets[b.index()];
        small.parent = a;
        let (count, places, joined) = (small.size, small.places, small.joined);
        let large = &mut self.sets[a.index()];
        let connects_places = places > 0 && large.places > 0;
        large.joined = large
            .joined
            .or(joined)
            .or_else(|| connects_places.then_some(site));
        large.size += count;
        large.places += places;
    }

    pub(super) fn root(&mut self, mut node: Node) -> Node {
        while self.sets[node.index()].parent != node {
            let parent = self.sets[node.index()].parent;
            self.sets[node.index()].parent = self.sets[parent.index()].parent;
            node = parent;
        }
        node
    }

    pub(super) fn members(&mut self) -> impl Iterator<Item = (Node, TypeId)> + '_ {
        (0..self.sets.len()).map(|at| (self.root(Node(at)), self.sets[at].ty))
    }

    pub(super) fn joined(&self, root: Node) -> Option<Site> {
        self.sets[root.index()].joined
    }
}
