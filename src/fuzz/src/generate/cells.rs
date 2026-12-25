//! Generates scenes, which are groups of bindings in `main!`. They share heap
//! cells and drop them in a random order. For example:
//!
//! - Two parents hold the same tree, or one parent holds it twice.
//! - A child is still used after its parent is dropped.
//! - A walk down a tree drops each node as it goes.
//! - A tree is so deep that a recursive release would run out of stack.
//! - An element is still used after its list is dropped.

use super::{Generator, Scope};
use crate::program::{Arm, Expr, Kind, Pattern, SIZE, Ty, constructor_name};

/// The depth of a deep tree for each unit of the program's size. The 6502's
/// stack has room for a recursion a hundred deep, and wasm32's for some
/// thousands.
const DEPTHS: [u128; 3] = [5, 40, 300];

/// The bindings of a scene, in order, and the names that the rest of the
/// program can use.
#[derive(Default)]
pub(super) struct Scene {
    pub(super) bindings: Vec<(String, Expr)>,
    pub(super) shown: Vec<(String, Ty)>,
}

impl Scene {
    pub(super) fn shown(name: String, value: Expr) -> Self {
        let mut scene = Self::default();
        scene.bind(name, value, Shown::Yes);
        scene
    }

    pub(super) fn bind(&mut self, name: String, value: Expr, shown: Shown) {
        if shown == Shown::Yes {
            self.shown.push((name.clone(), value.ty.clone()));
        }
        self.bindings.push((name, value));
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Shown {
    Yes,
    No,
}

/// A variant with a field of its own type.
#[derive(Clone)]
struct Holder {
    declared: usize,
    variant: usize,
    /// The positions of the fields that have the type itself.
    at: Vec<usize>,
}

impl Generator {
    /// Builds a tree, stores it in one or two parents, and then uses them in a
    /// random order. Returns `None` if the program declares no recursive type.
    pub(super) fn shared_trees(&mut self, scope: &Scope) -> Option<Scene> {
        let holders = self.holders();
        if holders.is_empty() {
            return None;
        }
        let holder = self.rng.pick(&holders).clone();
        let holders: Vec<Holder> = holders
            .into_iter()
            .filter(|other| other.declared == holder.declared)
            .collect();
        let tree = Ty::Named(holder.declared);
        let deep = self.rng.chance(30);
        let shown = if deep { Shown::No } else { Shown::Yes };
        let (length, walked) = self.tree_lengths(deep);
        let start = (!deep).then(|| self.variable(&tree, scope)).flatten();
        let start = start.unwrap_or_else(|| Expr::least(&tree, &self.types));
        let mut scene = Scene::default();
        let root = self.name("s");
        let built = self.built_tree(&holder, start, length, scope, deep);
        scene.bind(root.clone(), built, shown);
        let root = Expr::var(&root, tree.clone());
        let mut parents = vec![root.clone()];
        for _ in 0..=self.rng.below(2) {
            let parent = self.rng.pick(&holders).clone();
            let twice = self.rng.chance(50);
            let made = self.wrapped_in(&parent, &root, twice, scope, 1);
            let name = self.name("s");
            scene.bind(name.clone(), made, shown);
            parents.push(Expr::var(&name, tree.clone()));
        }
        let mut uses: Vec<Vec<(String, Expr, Shown)>> = parents
            .iter()
            .skip(usize::from(self.rng.chance(50)))
            .map(|parent| self.taken_apart(&holders, parent, &walked, deep))
            .collect();
        self.rng.shuffle(&mut uses);
        for (name, value, shown) in uses.into_iter().flatten() {
            scene.bind(name, value, shown);
        }
        Some(scene)
    }

    /// Returns the length of a tree's spine, and the number of steps to walk
    /// down it.
    fn tree_lengths(&mut self, deep: bool) -> (Expr, Expr) {
        if !deep {
            return (self.short_length(), self.short_length());
        }
        let depth = Expr::number(Ty::Nat, *self.rng.pick(&DEPTHS));
        let length = Expr::apply(Ty::Nat, "({0} * {1})", vec![size(), depth]);
        let half = Expr::apply(Ty::Nat, "({0} / 2)", vec![length.clone()]);
        (length, half)
    }

    /// The program's size, or a small number. A tree of this length is printed
    /// whole, so at size 0 it must be shallow enough for the 6502's stack.
    fn short_length(&mut self) -> Expr {
        let few = Expr::number(Ty::Nat, *self.rng.pick(&[0, 1, 2, 3, 5, 8]));
        if self.rng.chance(50) { size() } else { few }
    }

    fn holders(&self) -> Vec<Holder> {
        let mut holders = Vec::new();
        for (declared, ty) in self.types.iter().enumerate() {
            let itself = Ty::Named(declared);
            for (variant, fields) in ty.variants.iter().enumerate() {
                let at: Vec<usize> = (0..fields.len())
                    .filter(|&field| fields[field] == itself)
                    .collect();
                if !at.is_empty() {
                    holders.push(Holder {
                        declared,
                        variant,
                        at,
                    });
                }
            }
        }
        holders
    }

    /// Wraps `start` in `holder`'s variant `length` times.
    fn built_tree(
        &mut self,
        holder: &Holder,
        start: Expr,
        length: Expr,
        scope: &Scope,
        deep: bool,
    ) -> Expr {
        let tree = start.ty.clone();
        let (carried, each) = (self.name("a"), self.name("x"));
        let inner = self.enter_loop(scope).with(&each, &Ty::Nat);
        let depth = usize::from(!deep);
        let wrapped = self.wrapped_in(
            holder,
            &Expr::var(&carried, tree.clone()),
            false,
            &inner,
            depth,
        );
        let parameters = vec![Pattern::Bind(carried), Pattern::Bind(each)];
        let step = Expr::new(tree.clone(), Kind::Lambda(parameters, Box::new(wrapped)));
        let range = Expr::apply(Ty::list(Ty::Nat), "List.range({0})", vec![length]);
        Expr::apply(tree, "{0}.fold({1}, {2})", vec![range, start, step])
    }

    /// A node of `holder`'s variant. Its first field of its own type is
    /// `inner`. If `twice` is set, so are its other fields of that type.
    fn wrapped_in(
        &mut self,
        holder: &Holder,
        inner: &Expr,
        twice: bool,
        scope: &Scope,
        depth: usize,
    ) -> Expr {
        let fields = self.types[holder.declared].variants[holder.variant].clone();
        let fields = fields
            .iter()
            .enumerate()
            .map(
                |(at, field)| match holder.at.iter().position(|&held| held == at) {
                    Some(0) => inner.clone(),
                    Some(_) if twice => inner.clone(),
                    Some(_) => Expr::least(field, &self.types),
                    None => self.expr(field, scope, depth).bare(),
                },
            )
            .collect();
        let name = constructor_name(holder.declared, holder.variant);
        Expr::new(inner.ty.clone(), Kind::Construct(name, fields))
    }

    /// Bindings that use `parent`: one of its children, the tree at the end of
    /// a walk down it, or a summary of its top node. For a deep tree, only the
    /// summary is shown.
    fn taken_apart(
        &mut self,
        holders: &[Holder],
        parent: &Expr,
        walked: &Expr,
        deep: bool,
    ) -> Vec<(String, Expr, Shown)> {
        let shown = if deep { Shown::No } else { Shown::Yes };
        let mut uses = Vec::new();
        let top = match self.rng.below(3) {
            0 => parent.clone(),
            1 => {
                let child = self.child(holders, parent);
                let name = self.name("s");
                uses.push((name.clone(), child, shown));
                Expr::var(&name, parent.ty.clone())
            }
            _ => {
                let walk = self.walk(holders, parent, walked);
                let name = self.name("s");
                uses.push((name.clone(), walk, shown));
                Expr::var(&name, parent.ty.clone())
            }
        };
        if deep || self.rng.chance(30) {
            let summary = self.top(&top);
            uses.push((self.name("s"), summary, Shown::Yes));
        }
        uses
    }

    /// Returns a child of `tree` that has the same type, or `tree` itself if it
    /// has none.
    fn child(&mut self, holders: &[Holder], tree: &Expr) -> Expr {
        let mut arms: Vec<Arm> = holders
            .iter()
            .map(|holder| {
                let kept = *self.rng.pick(&holder.at);
                let name = self.name("c");
                let fields = (0..self.types[holder.declared].variants[holder.variant].len())
                    .map(|at| {
                        if at == kept {
                            Pattern::Bind(name.clone())
                        } else {
                            Pattern::Wildcard
                        }
                    })
                    .collect();
                Arm {
                    pattern: Pattern::Construct(
                        constructor_name(holder.declared, holder.variant),
                        fields,
                    ),
                    guard: None,
                    body: Expr::var(&name, tree.ty.clone()),
                }
            })
            .collect();
        let other = self.name("o");
        arms.push(Arm {
            pattern: Pattern::Bind(other.clone()),
            guard: None,
            body: Expr::var(&other, tree.ty.clone()),
        });
        Expr::new(tree.ty.clone(), Kind::Match(Box::new(tree.clone()), arms))
    }

    /// Walks `steps` levels down `tree` and returns the tree there.
    fn walk(&mut self, holders: &[Holder], tree: &Expr, steps: &Expr) -> Expr {
        let (carried, each) = (self.name("a"), self.name("x"));
        let child = self.child(holders, &Expr::var(&carried, tree.ty.clone()));
        let parameters = vec![Pattern::Bind(carried), Pattern::Bind(each)];
        let step = Expr::new(tree.ty.clone(), Kind::Lambda(parameters, Box::new(child)));
        let range = Expr::apply(Ty::list(Ty::Nat), "List.range({0})", vec![steps.clone()]);
        Expr::apply(
            tree.ty.clone(),
            "{0}.fold({1}, {2})",
            vec![range, tree.clone(), step],
        )
    }

    /// A number that shows the variant of `tree` and the value of its first
    /// number field.
    fn top(&mut self, tree: &Expr) -> Expr {
        let Ty::Named(declared) = tree.ty else {
            unreachable!("only a declared type has variants")
        };
        let variants = self.types[declared].variants.clone();
        let arms = variants
            .iter()
            .enumerate()
            .map(|(variant, fields)| self.top_arm(declared, variant, fields))
            .collect();
        Expr::new(Ty::Nat, Kind::Match(Box::new(tree.clone()), arms))
    }

    fn top_arm(&mut self, declared: usize, variant: usize, fields: &[Ty]) -> Arm {
        let tag = Expr::number(Ty::Nat, 1000 * u128::try_from(variant).expect("a few"));
        let number = fields.iter().position(Ty::is_number);
        let name = self.name("f");
        let patterns = (0..fields.len())
            .map(|at| {
                if Some(at) == number {
                    Pattern::Bind(name.clone())
                } else {
                    Pattern::Wildcard
                }
            })
            .collect();
        let body = match number {
            None => tag,
            Some(at) => {
                let low = if fields[at] == Ty::Nat {
                    "({0} % 1000)"
                } else {
                    "({0}.to_nat() % 1000)"
                };
                let field = Expr::var(&name, fields[at].clone());
                let low = Expr::apply(Ty::Nat, low, vec![field]);
                Expr::apply(Ty::Nat, "({0} + {1})", vec![tag, low])
            }
        };
        Arm {
            pattern: Pattern::Construct(constructor_name(declared, variant), patterns),
            guard: None,
            body,
        }
    }

    /// Builds a list, keeps one of its elements and drops the list. About half
    /// the time the element is a string, which may then be extended.
    pub(super) fn kept_element(&mut self, scope: &Scope) -> Scene {
        let element = if self.rng.chance(55) {
            Ty::Str
        } else {
            self.types().element()
        };
        let list = Ty::list(element.clone());
        let built = self.list_to_keep(&element, scope);
        let held = self.name("l");
        let mut scene = Scene::default();
        scene.bind(held.clone(), built, Shown::No);
        let kept = self.element_of(&Expr::var(&held, list), scope);
        let name = self.name("l");
        scene.bind(name.clone(), kept, Shown::Yes);
        if element == Ty::Str && self.rng.chance(60) {
            let added = Expr::new(Ty::Str, Kind::Text(self.text()));
            let longer = Expr::apply(
                Ty::Str,
                "{0}.concat({1})",
                vec![Expr::var(&name, Ty::Str), added],
            );
            scene.bind(self.name("l"), longer, Shown::Yes);
        }
        scene
    }

    /// An element of `list`, or another value if the list has none at the
    /// chosen position.
    pub(super) fn element_of(&mut self, list: &Expr, scope: &Scope) -> Expr {
        let Ty::List(element) = &list.ty else {
            unreachable!("only a list has elements")
        };
        let element = (**element).clone();
        let other = self.expr(&element, scope, 1);
        let (template, operands) = match self.rng.below(4) {
            0 => ("{0}.get({1}).ok_or({2})", vec![self.index(scope, 1), other]),
            1 => ("{0}.last().ok_or({1})", vec![other]),
            2 => ("{0}.first().ok_or({1})", vec![other]),
            _ => (
                "{0}.drop({1}).first().ok_or({2})",
                vec![self.index(scope, 1), other],
            ),
        };
        let operands = std::iter::once(list.clone()).chain(operands).collect();
        Expr::apply(element, template, operands)
    }

    /// A list of `element`s, often as long as a buffer grows at.
    fn list_to_keep(&mut self, element: &Ty, scope: &Scope) -> Expr {
        let list = Ty::list(element.clone());
        let length = if self.rng.chance(60) {
            self.grown_length()
        } else {
            self.count(scope, 1)
        };
        let range = Expr::apply(Ty::list(Ty::Nat), "List.range({0})", vec![length.clone()]);
        match (element, self.rng.below(4)) {
            (Ty::Str, 0) => {
                let text = self.expr(&Ty::Str, scope, 2);
                let between = Expr::new(Ty::Str, Kind::Text(self.text()));
                Expr::apply(list, "{0}.split({1})", vec![text, between])
            }
            (Ty::Str, 1) => {
                let each = self.name("x");
                let text = self.expr(&Ty::Str, scope, 1);
                let shown = Expr::apply(
                    Ty::Str,
                    "{0}.inspect().concat({1})",
                    vec![Expr::var(&each, Ty::Nat), text],
                );
                let change = Expr::new(
                    Ty::Str,
                    Kind::Lambda(vec![Pattern::Bind(each)], Box::new(shown)),
                );
                Expr::apply(list, "{0}.map({1})", vec![range, change])
            }
            (_, 0 | 1) => {
                let repeated = self.expr(element, scope, 2);
                Expr::apply(list, "List.repeat({0}, {1})", vec![repeated, length])
            }
            (_, 2) => {
                let empty = Expr::least(&list, &self.types);
                self.appended(empty, range, scope)
            }
            _ => self.expr(&list, scope, 3),
        }
    }

    /// Grows `start`, a list, by one element for each element of `range`. The
    /// new elements go at the end or at the front.
    fn appended(&mut self, start: Expr, range: Expr, scope: &Scope) -> Expr {
        let list = start.ty.clone();
        let Ty::List(element) = &list else {
            unreachable!("only a list has elements")
        };
        let (carried, each) = (self.name("a"), self.name("x"));
        let inner = self.enter_loop(scope).with(&each, &Ty::Nat);
        let added = self.expr(element, &inner, 1);
        let template = *self.rng.pick(&[
            "{0}.append({1})",
            "{0}.append({1})",
            "{0}.prepend({1})",
            "[{1}, *{0}]",
            "{0}.concat([{1}])",
        ]);
        let grown = Expr::apply(
            list.clone(),
            template,
            vec![Expr::var(&carried, list.clone()), added],
        );
        let parameters = vec![Pattern::Bind(carried), Pattern::Bind(each)];
        let step = Expr::new(list.clone(), Kind::Lambda(parameters, Box::new(grown)));
        Expr::apply(list, "{0}.fold({1}, {2})", vec![range, start, step])
    }

    /// Grows a list in a loop while something else still holds it. The list is
    /// always shown after the loop. A tuple may also hold it, or a second loop
    /// may grow it too.
    pub(super) fn appended_while_held(&mut self, scope: &Scope) -> Scene {
        let element = if self.rng.chance(30) {
            Ty::Str
        } else {
            self.types().element()
        };
        let list = Ty::list(element);
        let mut scene = Scene::default();
        let held = self.name("l");
        let built = self.expr(&list, scope, 2);
        scene.bind(held.clone(), built, Shown::No);
        let held = Expr::var(&held, list);
        if self.rng.chance(30) {
            let pair = Expr::new(
                Ty::Tuple(vec![held.ty.clone(), Ty::Nat]),
                Kind::Tuple(vec![held.clone(), size()]),
            );
            scene.bind(self.name("l"), pair, Shown::Yes);
        }
        for _ in 0..=usize::from(self.rng.chance(30)) {
            // A length at which a buffer grows, but at most nine for each unit
            // of size, so that the 6502 has room for the copies at size 0.
            let most = Expr::apply(Ty::Nat, "({0} * 9)", vec![size()]);
            let length = Expr::apply(Ty::Nat, "{0}.min({1})", vec![self.grown_length(), most]);
            let range = Expr::apply(Ty::list(Ty::Nat), "List.range({0})", vec![length]);
            let grown = self.appended(held.clone(), range, scope);
            scene.bind(self.name("l"), grown, Shown::Yes);
        }
        scene.bind(self.name("l"), held, Shown::Yes);
        scene
    }
}

fn size() -> Expr {
    Expr::var(SIZE, Ty::Nat)
}
