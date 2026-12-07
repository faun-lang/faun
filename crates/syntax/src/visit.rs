//! Walking a module's tree.
//!
//! A [`Visit`] is called on each item, clause, expression and pattern a
//! module contains, in the order they are written, and by default walks into
//! each. An implementation overrides the methods it needs and calls the
//! `walk_` function of the same name to continue inside. Only what the items
//! contain is walked: the tree may contain nodes no item does, such as an
//! expression that was parsed before its line showed it was a pattern.

use super::ast::{Clause, ExprId, ExprKind, Item, MethodItem, Module, PatternId, Statement, Tree};

/// See the [module](self) for the order and the defaults.
pub trait Visit {
    fn item(&mut self, tree: &Tree, item: &Item) {
        walk_item(self, tree, item);
    }

    /// Also called on a method's clause and on an `expect`'s clause.
    fn clause(&mut self, tree: &Tree, clause: &Clause) {
        walk_clause(self, tree, clause);
    }

    fn expr(&mut self, tree: &Tree, expr: ExprId) {
        walk_expr(self, tree, expr);
    }

    fn pattern(&mut self, tree: &Tree, pattern: PatternId) {
        walk_pattern(self, tree, pattern);
    }
}

pub fn walk_module<V: Visit + ?Sized>(visitor: &mut V, module: &Module) {
    for item in &module.items {
        visitor.item(&module.tree, item);
    }
}

pub fn walk_item<V: Visit + ?Sized>(visitor: &mut V, tree: &Tree, item: &Item) {
    match item {
        Item::Clause(clause) => visitor.clause(tree, clause),
        Item::Expect(expect) => visitor.clause(tree, &expect.clause),
        Item::Data(data) => {
            for method in &tree[data.methods] {
                match method {
                    MethodItem::Clause(clause) => visitor.clause(tree, clause),
                    MethodItem::Expect(expect) => visitor.clause(tree, &expect.clause),
                    MethodItem::Signature(_) | MethodItem::Error(_) => {}
                }
            }
        }
        Item::Header(_)
        | Item::Import(_)
        | Item::Exports(_)
        | Item::Alias(_)
        | Item::Constraints(_)
        | Item::Signature(_)
        | Item::Error(_) => {}
    }
}

pub fn walk_clause<V: Visit + ?Sized>(visitor: &mut V, tree: &Tree, clause: &Clause) {
    for &pattern in &tree[clause.patterns] {
        visitor.pattern(tree, pattern);
    }
    walk_results(visitor, tree, clause.results);
}

pub fn walk_expr<V: Visit + ?Sized>(visitor: &mut V, tree: &Tree, expr: ExprId) {
    match tree[expr].kind {
        ExprKind::Lambda(parameters, body) => {
            for &parameter in &tree[parameters] {
                visitor.pattern(tree, parameter);
            }
            visitor.expr(tree, body);
        }
        ExprKind::Is(value, pattern) => {
            visitor.expr(tree, value);
            visitor.pattern(tree, pattern);
        }
        ExprKind::Match(value, arms) => {
            visitor.expr(tree, value);
            walk_arms(visitor, tree, arms);
        }
        ExprKind::Arms(arms) => walk_arms(visitor, tree, arms),
        ExprKind::Block(lines) => {
            for &line in &tree[lines] {
                if let Statement::Binding { pattern, .. } = line {
                    visitor.pattern(tree, pattern);
                }
                for expr in line.exprs() {
                    visitor.expr(tree, expr);
                }
            }
        }
        _ => tree.for_each_child(expr, |child| visitor.expr(tree, child)),
    }
}

fn walk_arms<V: Visit + ?Sized>(
    visitor: &mut V,
    tree: &Tree,
    arms: super::ast::Run<super::ast::Arm>,
) {
    for arm in &tree[arms] {
        visitor.pattern(tree, arm.pattern);
        walk_results(visitor, tree, arm.results);
    }
}

fn walk_results<V: Visit + ?Sized>(visitor: &mut V, tree: &Tree, results: super::ast::Results) {
    for expr in tree.branches(results).flat_map(super::ast::Branch::exprs) {
        visitor.expr(tree, expr);
    }
}

/// Visits only the patterns directly inside `pattern`.
pub fn walk_pattern<V: Visit + ?Sized>(visitor: &mut V, tree: &Tree, pattern: PatternId) {
    tree.for_each_subpattern(pattern, |part| visitor.pattern(tree, part));
}
