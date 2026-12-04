//! Walking a module's tree.
//!
//! A [`Visit`] is told of each item, clause, expression and pattern a
//! module holds, in the order they are written, and by default walks into
//! each: an implementation overrides what it has something to say of, and
//! calls the `walk_` function of the same name to go on inside it. Only
//! what the items hold is walked; the tree may hold nodes no item does,
//! such as an expression that was read before its line said it was a
//! pattern.

use super::ast::{Clause, ExprId, ExprKind, Item, MethodItem, Module, PatternId, Statement, Tree};

/// What is told of each node a module holds. See the [module](self).
pub trait Visit {
    fn item(&mut self, tree: &Tree, item: &Item) {
        walk_item(self, tree, item);
    }

    /// A clause, a method's, or an `expect`'s.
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

/// Visit each of `module`'s items, in order.
pub fn walk_module<V: Visit + ?Sized>(visitor: &mut V, module: &Module) {
    for item in &module.items {
        visitor.item(&module.tree, item);
    }
}

/// Visit the clauses `item` holds: its own, or a type's methods' and
/// examples'.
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

/// Visit a clause's patterns, then its guard, then its body.
pub fn walk_clause<V: Visit + ?Sized>(visitor: &mut V, tree: &Tree, clause: &Clause) {
    for &pattern in &tree[clause.patterns] {
        visitor.pattern(tree, pattern);
    }
    if let Some(guard) = clause.guard {
        visitor.expr(tree, guard);
    }
    visitor.expr(tree, clause.body);
}

/// Visit what `expr` holds, patterns and expressions, in the order written.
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

/// Visit each arm's pattern, guard and body.
fn walk_arms<V: Visit + ?Sized>(
    visitor: &mut V,
    tree: &Tree,
    arms: super::ast::Run<super::ast::Arm>,
) {
    for arm in &tree[arms] {
        visitor.pattern(tree, arm.pattern);
        if let Some(guard) = arm.guard {
            visitor.expr(tree, guard);
        }
        visitor.expr(tree, arm.body);
    }
}

/// Visit the patterns directly inside `pattern`, in the order written.
pub fn walk_pattern<V: Visit + ?Sized>(visitor: &mut V, tree: &Tree, pattern: PatternId) {
    tree.for_each_subpattern(pattern, |part| visitor.pattern(tree, part));
}
