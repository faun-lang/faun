//! Generates strings near the length that a list can store inline, which is 16
//! bytes on a 64-bit machine and 8 on a 32-bit one. Some are still used in
//! other values after the string or list they came from is gone.

use super::cells::{Scene, Shown};
use super::{Generator, Scope};
use crate::program::{
    Binding, Declared, Expr, Kind, Line, Pattern, SIZE, Ty, constructor_name, render,
};

/// UTF-8 text immediately below, at, and above the inline limits.
pub(super) const NEAR_INLINE: [&str; 12] = [
    "abcdefg",
    "abcdefghi",
    "abcdef\u{e9}",
    "abcdefg\u{e9}",
    "abcdefgh",
    "abcdefghijklmno",
    "abcdefghijklmnop",
    "abcdefghijklmnopq",
    "abcdefghijklm\u{e9}",
    "abcdefghijklmn\u{e9}",
    "abcdefghijklmno\u{e9}",
    "abcdefghijklmnopqrstuvwx",
];

/// Widths to pad to, in characters, on either side of each limit.
const WIDTHS: [u128; 8] = [7, 8, 9, 14, 15, 16, 17, 18];

/// Pieces to split a string at, remove from its ends or test it for.
const PIECES: [&str; 6] = ["e", "k", "w", " ", "\u{e9}", "abc"];

/// How many strings a list starts with.
const COUNTS: [u128; 6] = [1, 2, 3, 5, 9, 17];

impl Generator {
    /// A list of strings near the inline limit, changed once or twice. The
    /// scene then shows the list, or drops it and keeps one element.
    pub(super) fn inline_texts(&mut self, scope: &Scope) -> Scene {
        if self.rng.chance(25) {
            return self.crosses_inline_limit();
        }
        let mut scene = Scene::default();
        let built = self.near_inline_list();
        let mut list = self.named(&mut scene, built, Shown::No);
        let rounds = 1 + self.rng.below(2);
        let keeps = self.rng.chance(60);
        for round in 1..=rounds {
            let changed = self.changed_texts(list);
            let shown = if round == rounds && !keeps {
                Shown::Yes
            } else {
                Shown::No
            };
            list = self.named(&mut scene, changed, shown);
        }
        if !keeps {
            return scene;
        }
        let kept = self.element_of(&list, scope);
        let kept = self.named(&mut scene, kept, Shown::Yes);
        if self.rng.chance(50) {
            let added = self.near_inline_text();
            let longer = Expr::apply(Ty::Str, "{0}.concat({1})", vec![kept, added]);
            self.named(&mut scene, longer, Shown::Yes);
        }
        scene
    }

    /// A string with a few values in it, each bound on a line above where
    /// what computes it cannot stand in a string.
    pub(super) fn template(&mut self, scope: &Scope, depth: usize) -> Expr {
        const BETWEEN: [&str; 9] = ["", "", " ", ", ", ": ", "\u{e9}", "\\n", "a", "abcdefgh"];
        let count = 1 + self.rng.below(3);
        let texts = (0..=count).map(|_| *self.rng.pick(&BETWEEN)).collect();
        let mut lines = Vec::new();
        let values = (0..count)
            .map(|_| {
                let ty = self.types().any(1);
                let value = self.expr(&ty, scope, depth - 1).typed(&self.types);
                if !render(&value, 0).contains(['"', '{', '\n']) {
                    return value;
                }
                let name = self.name("i");
                let bound = Expr::var(&name, ty);
                let pattern = Pattern::Bind(name);
                lines.push(Line::Bind(Binding { pattern, value }));
                bound
            })
            .collect();
        let template = Expr::new(Ty::Str, Kind::Template(texts, values));
        if lines.is_empty() {
            return template;
        }
        Expr::new(Ty::Str, Kind::Block(lines, Box::new(template)))
    }

    fn crosses_inline_limit(&mut self) -> Scene {
        let mut scene = Scene::default();
        let base = Expr::number(Ty::Nat, *self.rng.pick(&[7, 15]));
        let width = Expr::apply(Ty::Nat, "({0} % 3 + {1})", vec![size(), base]);
        let built = Expr::apply(
            Ty::Str,
            r#"({0} % 10).inspect().concat("abcdefghijklmnopqrstuv")"#,
            vec![size()],
        );
        let piece = Expr::apply(
            Ty::Str,
            r#"Str.from_utf8({0}.to_utf8().keep({1})).ok_or("")"#,
            vec![built, width],
        );
        let kept = self.named(&mut scene, piece, Shown::No);
        let record = Expr::new(
            Ty::Record(vec![Ty::Str, Ty::Nat]),
            Kind::Record(vec![kept.clone(), size()]),
        );
        let tree = self.text_node(kept.clone());
        let list = Expr::new(Ty::list(Ty::Str), Kind::List(vec![kept.clone()]));
        for stored in [record, tree, list] {
            self.named(&mut scene, stored, Shown::Yes);
        }
        let grown = Expr::apply(
            Ty::Str,
            r#"Str.from_utf8({0}.to_utf8().append('!')).ok_or("")"#,
            vec![kept],
        );
        self.named(&mut scene, grown, Shown::Yes);
        scene
    }

    fn text_node(&mut self, text: Expr) -> Expr {
        let id = self.types.len();
        let tree = Ty::Named(id);
        self.types.push(Declared {
            variants: vec![Vec::new(), vec![Ty::Str, tree.clone(), tree.clone()]],
        });
        let empty = Expr::least(&tree, &self.types);
        Expr::new(
            tree,
            Kind::Construct(constructor_name(id, 1), vec![text, empty.clone(), empty]),
        )
    }

    /// Binds `value` to a new name in `scene`, and returns a variable of that
    /// name.
    fn named(&mut self, scene: &mut Scene, value: Expr, shown: Shown) -> Expr {
        let name = self.name("q");
        let ty = value.ty.clone();
        scene.bind(name.clone(), value, shown);
        Expr::var(&name, ty)
    }

    fn near_inline_text(&mut self) -> Expr {
        Expr::new(Ty::Str, Kind::Text(self.any_text(&NEAR_INLINE)))
    }

    fn any_text(&mut self, texts: &[&'static str]) -> &'static str {
        texts[self.rng.below(texts.len())]
    }

    fn piece(&mut self) -> Expr {
        Expr::new(Ty::Str, Kind::Text(self.any_text(&PIECES)))
    }

    fn near_inline_list(&mut self) -> Expr {
        let texts = Ty::list(Ty::Str);
        match self.rng.below(4) {
            0 => {
                let parts = (0..2 + self.rng.below(5))
                    .map(|_| self.near_inline_text())
                    .collect();
                Expr::new(texts, Kind::List(parts))
            }
            1 => {
                let parts = [(); 3].map(|()| self.near_inline_text()).to_vec();
                let joined = Expr::apply(
                    Ty::Str,
                    "{0}.concat(\" \").concat({1}).concat(\" \").concat({2})",
                    parts,
                );
                let piece = self.piece();
                Expr::apply(texts, "{0}.split({1})", vec![joined, piece])
            }
            _ => {
                let count = Expr::number(Ty::Nat, *self.rng.pick(&COUNTS));
                let count = if self.rng.chance(30) {
                    Expr::apply(Ty::Nat, "{0}.min({1})", vec![size(), count])
                } else {
                    count
                };
                let range = Expr::apply(Ty::list(Ty::Nat), "List.range({0})", vec![count]);
                let each = self.name("x");
                let made = self.near_inline_at(Expr::var(&each, Ty::Nat));
                let change = Expr::new(
                    Ty::Str,
                    Kind::Lambda(vec![Pattern::Bind(each)], Box::new(made)),
                );
                Expr::apply(texts, "{0}.map({1})", vec![range, change])
            }
        }
    }

    /// A string near the inline limit that depends on `at`, a `Nat`.
    fn near_inline_at(&mut self, at: Expr) -> Expr {
        if self.rng.chance(50) {
            return Expr::apply(
                Ty::Str,
                "{0}.inspect().concat({1})",
                vec![at, self.near_inline_text()],
            );
        }
        let width = Expr::number(Ty::Nat, *self.rng.pick(&WIDTHS));
        let text = Expr::new(
            Ty::Str,
            Kind::Text(self.any_text(&["", "a", "\u{e9}t\u{e9}"])),
        );
        Expr::apply(
            Ty::Str,
            "{0}.pad_end(({1} % 4) + {2})",
            vec![text, at, width],
        )
    }

    /// Sorts or filters `list`, shortens each element, or makes some or all
    /// elements shorter or longer.
    fn changed_texts(&mut self, list: Expr) -> Expr {
        let texts = list.ty.clone();
        let each = self.name("s");
        let element = Expr::var(&each, Ty::Str);
        let (template, body) = match self.rng.below(5) {
            0 => return Expr::apply(texts, "{0}.sort()", vec![list]),
            1 => ("{0}.keep_if({1})", self.tested(element)),
            2 => ("{0}.map({1})", self.cut(element)),
            3 if self.may_overwrite(&texts) => return self.replaced_in(list, &each),
            _ => ("{0}.map({1})", self.resized(element)),
        };
        Expr::apply(texts, template, vec![list, lambda(&each, body)])
    }

    /// A test of the size of `text`, or of the piece it starts or ends with.
    fn tested(&mut self, text: Expr) -> Expr {
        let piece = self.piece();
        match self.rng.below(5) {
            0 => Expr::apply(Ty::Bool, "({0}.size() > 8)", vec![text]),
            1 => Expr::apply(Ty::Bool, "({0}.size() < 16)", vec![text]),
            2 => Expr::apply(Ty::Bool, "({0}.size() % 2 == 0)", vec![text]),
            3 => Expr::apply(Ty::Bool, "{0}.ends_with({1})", vec![text, piece]),
            _ => Expr::apply(Ty::Bool, "{0}.starts_with({1})", vec![text, piece]),
        }
    }

    /// A part of `text`: one side of a split, or the text without a prefix, a
    /// suffix or surrounding space.
    fn cut(&mut self, text: Expr) -> Expr {
        if self.rng.chance(15) {
            return Expr::apply(Ty::Str, "{0}.trim()", vec![text]);
        }
        let template = *self.rng.pick(&[
            "{0}.split({1}).first().ok_or({0})",
            "{0}.split({1}).last().ok_or({0})",
            "{0}.drop_prefix({1})",
            "{0}.drop_suffix({1})",
        ]);
        Expr::apply(Ty::Str, template, vec![text, self.piece()])
    }

    /// Replaces one element of `list` with a new string, or changes it with a
    /// function.
    fn replaced_in(&mut self, list: Expr, each: &str) -> Expr {
        let texts = list.ty.clone();
        let at = Expr::number(Ty::Nat, *self.rng.pick(&[0, 1, 2, 4, 16]));
        if self.rng.chance(50) {
            let other = self.near_inline_text();
            return Expr::apply(texts, "{0}.set({1}, {2})", vec![list, at, other]);
        }
        let changed = self.resized(Expr::var(each, Ty::Str));
        let change = lambda(each, changed);
        Expr::apply(texts, "{0}.update({1}, {2})", vec![list, at, change])
    }

    /// `text` made a few bytes shorter or longer.
    fn resized(&mut self, text: Expr) -> Expr {
        match self.rng.below(3) {
            0 => Expr::apply(Ty::Str, "{0}.concat(\"xy\")", vec![text]),
            1 => Expr::apply(Ty::Str, "{0}.drop_prefix(\"ab\")", vec![text]),
            _ => Expr::apply(
                Ty::Str,
                "{0}.concat({1})",
                vec![text, self.near_inline_text()],
            ),
        }
    }
}

fn lambda(parameter: &str, body: Expr) -> Expr {
    let ty = body.ty.clone();
    Expr::new(
        ty,
        Kind::Lambda(vec![Pattern::Bind(parameter.to_owned())], Box::new(body)),
    )
}

fn size() -> Expr {
    Expr::var(SIZE, Ty::Nat)
}
