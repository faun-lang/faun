use std::collections::{BTreeMap, BTreeSet};

use barb::{Bounds, Program, TypeId, TypeShape};

use super::graph::{Evidence, Graph, Node, Place, Site};

#[derive(Debug)]
pub(in crate::ir::data_layout) struct Family {
    pub(super) places: Vec<String>,
    pub(super) types: BTreeSet<TypeId>,
    pub(super) stored_types: BTreeSet<TypeId>,
    pub(super) bounds: Result<Length, SiteLabel>,
    pub(super) fixed: Result<u64, SiteLabel>,
    pub(super) constants: Result<usize, SiteLabel>,
    pub(super) same_source: Result<(), SiteLabel>,
    pub(super) peeled: Option<SiteLabel>,
    pub(super) indexed: Option<SiteLabel>,
    pub(super) grown: Option<SiteLabel>,
    pub(super) joined: Option<SiteLabel>,
    pub(super) element_places: bool,
    pub(super) one_element_place: bool,
    pub(super) opaque: Option<SiteLabel>,
    pub(super) first_store: Option<SiteLabel>,
}

#[derive(Debug)]
pub(in crate::ir::data_layout) struct Length {
    pub max: u64,
    pub at: SiteLabel,
}

#[derive(Clone, Debug)]
pub(in crate::ir::data_layout) struct SiteLabel {
    pub function: String,
    pub location: Option<String>,
    pub expression: bool,
}

impl SiteLabel {
    pub(super) fn from_barb(program: &Program, site: Site) -> Self {
        let function = program.function(site.function);
        let name = program.name(function.name);
        let expression = site
            .expression
            .and_then(|expr| program.expression_location(site.function, expr));
        let location = expression
            .or_else(|| program.source_location(site.function))
            .map(|(file, line)| format!("{file}:{line}"));
        Self {
            function: name.to_owned(),
            location,
            expression: expression.is_some(),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(in crate::ir::data_layout) enum Form {
    Unique,
    Slices,
    Bounded,
    Fixed,
    Interned,
}

impl Form {
    pub(in crate::ir::data_layout) const ALL: [Self; 5] = [
        Self::Unique,
        Self::Slices,
        Self::Bounded,
        Self::Fixed,
        Self::Interned,
    ];

    pub(in crate::ir::data_layout) const fn name(self) -> &'static str {
        match self {
            Self::Unique => "Unique",
            Self::Slices => "Slices of one source",
            Self::Bounded => "Bounded",
            Self::Fixed => "Fixed",
            Self::Interned => "Interned",
        }
    }
}

#[derive(Debug)]
pub(in crate::ir::data_layout) struct Outcome {
    pub form: Form,
    pub rejected: Option<Rejection>,
}

#[derive(Debug)]
pub(in crate::ir::data_layout) struct Rejection {
    pub reason: &'static str,
    pub site: Option<SiteLabel>,
}

#[derive(Default)]
struct State {
    places: Vec<Place>,
    types: BTreeSet<TypeId>,
    stores: Vec<(Bounds, Site)>,
    origins: Vec<Origin>,
    peeled: Option<Site>,
    indexed: Option<Site>,
    grown: Option<Site>,
    first: Option<Site>,
}

struct Origin {
    kind: OriginKind,
    site: Site,
}

enum OriginKind {
    Constant(usize),
    Slice(Node),
    Computed,
    Opaque,
}

pub(super) fn summarize(
    program: &Program,
    mut graph: Graph,
    length_limit: Option<u64>,
) -> Vec<Family> {
    let mut states: BTreeMap<_, State> = BTreeMap::new();
    for (root, ty) in graph.members() {
        states.entry(root).or_default().types.insert(ty);
    }
    for (node, place) in std::mem::take(&mut graph.places) {
        states
            .entry(graph.root(node))
            .or_default()
            .places
            .push(place);
    }
    for event in std::mem::take(&mut graph.events) {
        let root = graph.root(event.node);
        let state = states.entry(root).or_default();
        let evidence = match event.evidence {
            Evidence::Slice(source) => Evidence::Slice(graph.root(source)),
            other => other,
        };
        state.observe(evidence, event.site);
    }
    let mut families: Vec<_> = states
        .iter()
        .filter_map(|(&root, state)| {
            if state.places.is_empty() {
                return None;
            }
            Some(state.describe(program, &states, graph.joined(root), length_limit))
        })
        .collect();
    families.sort_by(|a, b| a.places.cmp(&b.places));
    families
}

impl State {
    fn observe(&mut self, evidence: Evidence, site: Site) {
        self.first.get_or_insert(site);
        let kind = match evidence {
            Evidence::Constant(id) => OriginKind::Constant(id),
            Evidence::Slice(root) => OriginKind::Slice(root),
            Evidence::Computed => OriginKind::Computed,
            Evidence::Opaque => OriginKind::Opaque,
            Evidence::Stored(bounds) => {
                self.stores.push((bounds, site));
                return;
            }
            Evidence::Peeled => {
                self.peeled.get_or_insert(site);
                return;
            }
            Evidence::Indexed => {
                self.indexed.get_or_insert(site);
                return;
            }
            Evidence::Grown => {
                self.grown.get_or_insert(site);
                return;
            }
        };
        self.origins.push(Origin { kind, site });
    }

    fn describe(
        &self,
        program: &Program,
        states: &BTreeMap<Node, Self>,
        joined: Option<Site>,
        length_limit: Option<u64>,
    ) -> Family {
        let at = |site| SiteLabel::from_barb(program, site);
        let unknown = || {
            self.first.map_or_else(
                || SiteLabel {
                    function: "unseen write".to_owned(),
                    location: None,
                    expression: false,
                },
                at,
            )
        };
        Family {
            places: self.place_names(program),
            types: self.types.clone(),
            stored_types: self.places.iter().map(|place| place.ty).collect(),
            bounds: self
                .lengths(length_limit)
                .map(|(max, site)| Length { max, at: at(site) })
                .map_err(|site| site.map_or_else(unknown, at)),
            fixed: self.fixed().map_err(|site| site.map_or_else(unknown, at)),
            constants: self
                .constants()
                .map(|values| values.len())
                .map_err(|site| site.map_or_else(unknown, at)),
            same_source: self
                .same_source(states)
                .map_err(|site| site.map_or_else(unknown, at)),
            peeled: self.peeled.map(at),
            indexed: self.indexed.map(at),
            grown: self.grown.map(at),
            joined: joined.map(at),
            element_places: self.places.iter().any(|p| is_element(program, *p)),
            first_store: self.stores.first().map(|&(_, site)| at(site)),
            one_element_place: matches!(self.places.as_slice(), [p] if is_element(program, *p)),
            opaque: self
                .opaque()
                .map(at)
                .or_else(|| self.origins.is_empty().then(unknown)),
        }
    }

    fn place_names(&self, program: &Program) -> Vec<String> {
        let mut places: Vec<_> = self
            .places
            .iter()
            .map(|&place| place_name(program, place))
            .collect();
        places.sort();
        places.dedup();
        places
    }

    fn opaque(&self) -> Option<Site> {
        self.origins
            .iter()
            .find(|origin| matches!(origin.kind, OriginKind::Opaque | OriginKind::Slice(_)))
            .map(|origin| origin.site)
    }

    fn lengths(&self, length_limit: Option<u64>) -> Result<(u64, Site), Option<Site>> {
        let mut longest = None;
        for &(bounds, site) in &self.stores {
            let high = bounds.high.ok_or(Some(site))?;
            if Some(high) == length_limit && bounds.low != high {
                return Err(Some(site));
            }
            if longest.is_none_or(|(old, _)| old < high) {
                longest = Some((high, site));
            }
        }
        longest.ok_or(None)
    }

    fn fixed(&self) -> Result<u64, Option<Site>> {
        let mut length = None;
        for &(bounds, site) in &self.stores {
            if bounds.high != Some(bounds.low) || length.is_some_and(|other| other != bounds.low) {
                return Err(Some(site));
            }
            length = Some(bounds.low);
        }
        length.ok_or(None)
    }

    fn constants(&self) -> Result<BTreeSet<usize>, Option<Site>> {
        let mut found = BTreeSet::new();
        for origin in &self.origins {
            let OriginKind::Constant(id) = origin.kind else {
                return Err(Some(origin.site));
            };
            found.insert(id);
        }
        if found.is_empty() {
            return Err(None);
        }
        Ok(found)
    }

    fn same_source(&self, states: &BTreeMap<Node, Self>) -> Result<(), Option<Site>> {
        let mut source = None;
        for origin in &self.origins {
            let OriginKind::Slice(root) = origin.kind else {
                return Err(Some(origin.site));
            };
            let literals = states[&root].constants().map_err(|_| Some(origin.site))?;
            let value = literals.first().copied().ok_or(Some(origin.site))?;
            if literals.len() != 1 || source.is_some_and(|other| other != value) {
                return Err(Some(origin.site));
            }
            source = Some(value);
        }
        source.map(|_| ()).ok_or(None)
    }
}

fn is_element(program: &Program, place: Place) -> bool {
    matches!(
        barb::type_shape(program, program.ctor(place.ctor).owner),
        TypeShape::Sequence { .. }
    )
}

fn place_name(program: &Program, place: Place) -> String {
    let ctor = program.ctor(place.ctor);
    let name = program.name(program.type_(ctor.owner).name);
    if is_element(program, place) {
        format!("{name} elements")
    } else if let Some(field) = program.field_name(place.ctor, place.at) {
        format!("{name}.{field}")
    } else {
        let constructor = program.name(ctor.name);
        format!("{name}.{constructor} field {}", place.at + 1)
    }
}
