//! Groups mutually recursive definitions, and orders the groups so that each is
//! inferred after its dependencies. The groups are strongly connected
//! components, found with Kosaraju's algorithm.

use rustc_hash::{FxHashMap as HashMap, FxHashSet as HashSet};

use super::{Bound, MethodImpl, UnsignedMethod};
use crate::declarations as n;
use crate::hir as h;
use crate::later::Table;
use crate::{Symbol, Symbols};

fn graph_visit(node: usize, edges: &[Vec<usize>], seen: &mut [bool], order: &mut Vec<usize>) {
    if std::mem::replace(&mut seen[node], true) {
        return;
    }
    for &next in &edges[node] {
        graph_visit(next, edges, seen, order);
    }
    order.push(node);
}

fn graph_gather(node: usize, edges: &[Vec<usize>], seen: &mut [bool], output: &mut Vec<usize>) {
    if std::mem::replace(&mut seen[node], true) {
        return;
    }
    output.push(node);
    for &next in &edges[node] {
        graph_gather(next, edges, seen, output);
    }
}

/// The unsigned definitions, grouped and ordered for inference.
///
/// If the dependencies allow several orders, source order decides. A mistake is
/// then reported at the same place, whatever other names the program has.
pub(super) fn components(
    definitions: &HashMap<Symbol, &n::Function>,
    unsigned: &HashSet<Symbol>,
    methods: &HashMap<Symbol, Vec<UnsignedMethod>>,
    required: RequiredMembers<'_>,
    symbols: &Symbols,
) -> Vec<Vec<Symbol>> {
    let mut names: Vec<_> = unsigned.iter().copied().collect();
    names.sort_unstable_by_key(|name| {
        let function = definitions[name];
        let start = function.clauses.first().map(|clause| clause.span.start);
        (function.module, start, *name)
    });
    let index: HashMap<_, _> = names
        .iter()
        .enumerate()
        .map(|(index, name)| (*name, index))
        .collect();
    let mut called = vec![Vec::new(); names.len()];
    let mut needed = vec![Vec::new(); names.len()];
    for (from, name) in names.iter().enumerate() {
        let used: Vec<_> = names_used(definitions[name], methods, symbols).collect();
        called[from].extend(used.iter().filter_map(|name| index.get(name).copied()));
        needed[from].extend(
            required
                .from(&used)
                .iter()
                .filter_map(|member| methods.get(member))
                .flatten()
                .map(|method| index[&method.name]),
        );
        called[from].sort_unstable();
        needed[from].sort_unstable();
    }
    order(connected(&called), &called, &needed)
        .into_iter()
        .map(|component| component.into_iter().map(|index| names[index]).collect())
        .collect()
}

/// Puts each component after the methods that it may need through a bound.
///
/// If such a method also uses the component, only the calls decide the order.
/// Joining the two components would reject valid programs, because a definition
/// has only one type within its component.
fn order(
    mut components: Vec<Vec<usize>>,
    called: &[Vec<usize>],
    needed: &[Vec<usize>],
) -> Vec<Vec<usize>> {
    if needed.iter().all(Vec::is_empty) {
        return components;
    }
    let mut component_of = vec![0; called.len()];
    for (at, component) in components.iter().enumerate() {
        for &node in component {
            component_of[node] = at;
        }
    }
    let edges: Vec<Vec<usize>> = components
        .iter()
        .map(|component| {
            component
                .iter()
                .flat_map(|&node| called[node].iter().chain(&needed[node]))
                .map(|&target| component_of[target])
                .collect()
        })
        .collect();
    connected(&edges)
        .into_iter()
        .flat_map(|mut group| {
            group.sort_unstable();
            group
        })
        .map(|at| std::mem::take(&mut components[at]))
        .collect()
}

/// The strongly connected components. Each comes after those it has edges to.
fn connected(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut reverse = vec![Vec::new(); edges.len()];
    for (from, targets) in edges.iter().enumerate() {
        for target in targets {
            reverse[*target].push(from);
        }
    }
    let mut order = Vec::new();
    let mut seen = vec![false; edges.len()];
    for node in 0..edges.len() {
        graph_visit(node, edges, &mut seen, &mut order);
    }
    seen.fill(false);
    let mut result = Vec::new();
    while let Some(node) = order.pop() {
        if seen[node] {
            continue;
        }
        let mut component = Vec::new();
        graph_gather(node, &reverse, &mut seen, &mut component);
        component.sort_unstable();
        result.push(component);
    }
    result.reverse();
    result
}

/// The members that each checked definition requires of its type variables.
#[derive(Clone, Copy, Default)]
pub(super) struct RequiredMembers<'a> {
    /// The bounds of each definition. `None` if nothing is required.
    bounds: Option<&'a Table<Vec<Bound>>>,
    /// The methods with each spelling.
    methods: Option<&'a Table<Vec<MethodImpl>>>,
}

impl<'a> RequiredMembers<'a> {
    pub(super) const fn new(
        bounds: &'a Table<Vec<Bound>>,
        methods: &'a Table<Vec<MethodImpl>>,
    ) -> Self {
        Self {
            bounds: Some(bounds),
            methods: Some(methods),
        }
    }

    /// The members that a definition, or a method with this spelling, requires.
    fn of(self, name: Symbol) -> impl Iterator<Item = Symbol> {
        let Self { bounds, methods } = self;
        let targets = methods.and_then(|methods| methods.get(&name)).into_iter();
        let targets = targets.flatten().map(|method| method.target);
        std::iter::once(name)
            .chain(targets)
            .filter_map(move |definition| bounds?.get(&definition))
            .flatten()
            .map(|bound| bound.member)
    }

    /// The members that the definitions in `used` require. A method that meets
    /// a bound has bounds of its own, whose members are included.
    fn from(self, used: &[Symbol]) -> HashSet<Symbol> {
        let mut reached = HashSet::default();
        let mut waiting = used.to_vec();
        while let Some(name) = waiting.pop() {
            waiting.extend(self.of(name).filter(|member| reached.insert(*member)));
        }
        reached
    }
}

/// The names that a definition uses, and the unsigned methods whose spelling is
/// one of those names.
pub(super) fn names_used(
    function: &n::Function,
    methods: &HashMap<Symbol, Vec<UnsignedMethod>>,
    symbols: &Symbols,
) -> impl Iterator<Item = Symbol> {
    let mut names = HashSet::default();
    for clause in &function.clauses {
        clause_globals(clause, symbols, &mut names);
    }
    let called: Vec<Symbol> = names
        .iter()
        .filter_map(|name| methods.get(name))
        .flatten()
        .map(|method| method.name)
        .collect();
    names.into_iter().chain(called)
}

pub(super) const fn binary_member(operator: crate::ast::BinaryOp) -> &'static str {
    match operator {
        crate::ast::BinaryOp::Or => "or",
        crate::ast::BinaryOp::Xor => "xor",
        crate::ast::BinaryOp::And => "and",
        crate::ast::BinaryOp::Equal | crate::ast::BinaryOp::NotEqual => "equals",
        crate::ast::BinaryOp::Less
        | crate::ast::BinaryOp::LessEqual
        | crate::ast::BinaryOp::Greater
        | crate::ast::BinaryOp::GreaterEqual => "compare",
        crate::ast::BinaryOp::ShiftLeft => "shift_left",
        crate::ast::BinaryOp::ShiftRight => "shift_right",
        crate::ast::BinaryOp::Add => "add",
        crate::ast::BinaryOp::Subtract => "sub",
        crate::ast::BinaryOp::Multiply => "mul",
        crate::ast::BinaryOp::Divide => "div",
        crate::ast::BinaryOp::Remainder => "mod",
    }
}

pub(super) const fn unary_member(operator: crate::ast::UnaryOp) -> &'static str {
    match operator {
        crate::ast::UnaryOp::Negate => "neg",
        crate::ast::UnaryOp::Not => "not",
    }
}

fn clause_globals(clause: &h::Clause, symbols: &Symbols, output: &mut HashSet<Symbol>) {
    if let Some(guard) = &clause.guard {
        expr_globals(guard, symbols, output);
    }
    for binding in &clause.body.bindings {
        expr_globals(&binding.value, symbols, output);
    }
    expr_globals(&clause.body.result, symbols, output);
}

fn expr_globals(expression: &h::Expr, symbols: &Symbols, output: &mut HashSet<Symbol>) {
    match &expression.kind {
        h::ExprKind::Global(global) => {
            output.insert(*global);
        }
        h::ExprKind::Unary(operator, _) => output.extend(symbols.find(unary_member(*operator))),
        h::ExprKind::Binary(operator, ..) => {
            output.extend(symbols.find(binary_member(*operator)));
        }
        // Any unsigned method with this spelling may be the one that is used.
        h::ExprKind::Method(_, member, _, _) | h::ExprKind::Member(_, member) => {
            output.insert(*member);
        }
        _ => {}
    }
    expression.for_each_child(|inner| expr_globals(inner, symbols, output));
}
