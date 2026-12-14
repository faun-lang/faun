use crate::{Bounds, CtorId, ExprId, FnId, TypeId};
use std::collections::BTreeMap;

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
    Stored { value: Node, bounds: Bounds },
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

struct Owner {
    parent: Node,
    size: usize,
    fields: BTreeMap<(CtorId, usize), Node>,
}

#[derive(Default)]
pub(super) struct Graph {
    sets: Vec<Set>,
    owners: Vec<Owner>,
    pub events: Vec<Event>,
    pub places: Vec<(Node, Place)>,
    pub inputs: Vec<Vec<(Node, Site)>>,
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
        self.owners.push(Owner {
            parent: node,
            size: 1,
            fields: BTreeMap::new(),
        });
        self.inputs.push(Vec::new());
        node
    }

    pub(super) fn field(&mut self, owner: Node, place: Place, stored: bool) -> Node {
        let owner = self.owner(owner);
        let key = (place.ctor, place.at);
        if let Some(&node) = self.owners[owner.index()].fields.get(&key) {
            return node;
        }
        let node = self.node(place.ty);
        self.owners[owner.index()].fields.insert(key, node);
        if stored {
            self.sets[node.index()].places = 1;
            self.places.push((node, place));
        }
        node
    }

    pub(super) fn flow(&mut self, from: Node, into: Node, site: Site) {
        if from != into {
            self.inputs[into.index()].push((from, site));
            self.join(from, into, site);
        }
    }

    pub(super) fn note(&mut self, node: Node, evidence: Evidence, site: Site) {
        self.events.push(Event {
            node,
            evidence,
            site,
        });
    }

    pub(super) fn join(&mut self, a: Node, b: Node, site: Site) {
        self.join_paired(vec![(a, b)], site);
    }

    /// A view or a sequence operation can preserve element positions
    /// while computing a different list value.
    pub(super) fn share_fields(&mut self, a: Node, b: Node, site: Site) {
        let mut pairs = Vec::new();
        self.merge_fields(a, b, site, &mut pairs);
        self.join_paired(pairs, site);
    }

    fn join_paired(&mut self, mut pairs: Vec<(Node, Node)>, site: Site) {
        while let Some((a, b)) = pairs.pop() {
            self.join_values(a, b, site);
            self.merge_fields(a, b, site, &mut pairs);
        }
    }

    fn join_values(&mut self, a: Node, b: Node, site: Site) {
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

    fn merge_fields(&mut self, a: Node, b: Node, site: Site, pending: &mut Vec<(Node, Node)>) {
        let (mut a, mut b) = (self.owner(a), self.owner(b));
        if a == b {
            return;
        }
        if self.owners[a.index()].size < self.owners[b.index()].size {
            std::mem::swap(&mut a, &mut b);
        }
        let small = &mut self.owners[b.index()];
        small.parent = a;
        let members = small.size;
        let fields = std::mem::take(&mut small.fields);
        let large = &mut self.owners[a.index()];
        large.size += members;
        for (key, field) in fields {
            if let Some(&other) = large.fields.get(&key) {
                self.inputs[field.index()].push((other, site));
                self.inputs[other.index()].push((field, site));
                pending.push((other, field));
            } else {
                large.fields.insert(key, field);
            }
        }
    }

    fn owner(&mut self, mut node: Node) -> Node {
        while self.owners[node.index()].parent != node {
            let parent = self.owners[node.index()].parent;
            self.owners[node.index()].parent = self.owners[parent.index()].parent;
            node = parent;
        }
        node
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn joins_fields_when_their_containers_join() {
        let site = Site::definition(FnId::at(0));
        let ty = TypeId::at(0);
        let field = Place {
            ctor: CtorId::at(0),
            at: 0,
            ty,
        };
        let mut graph = Graph::default();
        let first = graph.node(ty);
        let second = graph.node(ty);
        let left = graph.field(first, field, true);
        let right = graph.field(second, field, true);
        assert_ne!(graph.root(left), graph.root(right));
        graph.flow(first, second, site);
        assert_eq!(graph.root(left), graph.root(right));
    }
}
