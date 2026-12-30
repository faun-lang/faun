//! Find the library definitions that a program can reach. A name in the program
//! reaches the types and methods with that name, and what their code names.
use crate::{
    hash::hash,
    standard::{Library, Module},
    wide,
};
use faun_syntax::lex::{Kind, Token};
use std::ops::Range;

/// A function with its signature, or a type without its methods, which follow it.
pub(crate) struct Part {
    pub(crate) name: u16,
    /// The part after the last method of a type, or after this one.
    pub(crate) next: u16,
    /// What it names, in `Library::uses`: the numbers of names, or after
    /// those, of parts.
    pub(crate) uses: Range<u16>,
    /// Its tokens in the outline of the module.
    pub(crate) outline: Range<u16>,
    /// Its lambdas among those of the module.
    pub(crate) lambdas: Range<u16>,
}

pub(crate) struct Name {
    pub(crate) text: &'static str,
    /// The types and methods that have the name, in `Library::named`, and the
    /// type of each.
    pub(crate) parts: Range<u16>,
    /// What a constraint or a field of `Host` adds, in `Library::uses`.
    pub(crate) uses: Range<u16>,
}

pub(crate) struct Reach {
    library: &'static Library,
    names: Vec<bool>,
    parts: Vec<bool>,
    /// Names whose parts and uses are still to be reached.
    waiting: Vec<u16>,
}

fn at(range: &Range<u16>) -> Range<usize> {
    range.start.into()..range.end.into()
}

impl Reach {
    fn find(&self, name: &str) -> Option<u16> {
        let last = self.library.slots.len() - 1;
        let mut slot = wide(hash("", name) >> 16) & last;
        loop {
            let id = self.library.slots[slot];
            if id == 0 {
                return None;
            }
            if self.library.names[usize::from(id)].text == name {
                return Some(id);
            }
            slot = (slot + 1) & last;
        }
    }

    /// Start with nothing in these modules of the library.
    pub(crate) fn new(library: &'static Library, modules: u64) -> Self {
        // The parts of a module that isn't loaded count as reached already.
        let mut parts = vec![true; library.parts.len()];
        let mut remaining = modules;
        while remaining != 0 {
            parts[library.modules[wide(remaining.trailing_zeros())]
                .parts
                .clone()]
            .fill(false);
            remaining &= remaining - 1;
        }
        let mut reach = Self {
            library,
            names: vec![false; library.names.len()],
            parts,
            waiting: vec![],
        };
        // What always comes with a type or a module has no name.
        reach.name(0);
        reach.finish();
        reach
    }

    /// Reach the types and the methods in the tokens of a program.
    pub(crate) fn names(&mut self, source: &str, tokens: &[Token]) {
        let mut dotted = false;
        for t in tokens {
            let named = matches!(t.kind, Kind::Ident | Kind::EffectIdent) && dotted;
            if (named || t.kind == Kind::TypeIdent)
                && let Some(id) = self.find(t.text(source))
            {
                self.name(id);
            }
            dotted = t.kind == Kind::Dot;
        }
        self.finish();
    }

    /// Reach a function that a program imports, from a module if it is packed.
    pub(crate) fn import(&mut self, module: Option<usize>, name: &str) {
        let Some(id) = self.find(name) else { return };
        self.name(id);
        if let Some(module) = module {
            let mut part = self.library.modules[module].parts.start;
            while part < self.library.modules[module].parts.end {
                if self.library.parts[part].name == id {
                    self.part(part);
                }
                part = self.library.parts[part].next.into();
            }
        }
        self.finish();
    }

    fn name(&mut self, id: u16) {
        if !std::mem::replace(&mut self.names[usize::from(id)], true) {
            self.waiting.push(id);
        }
    }

    fn uses(&mut self, uses: &Range<u16>) {
        for &id in &self.library.uses[at(uses)] {
            match usize::from(id).checked_sub(self.library.names.len()) {
                Some(part) => self.part(part),
                None => self.name(id),
            }
        }
    }

    fn finish(&mut self) {
        while let Some(id) = self.waiting.pop() {
            let name = &self.library.names[usize::from(id)];
            self.uses(&name.uses);
            for &(id, owner) in &self.library.named[at(&name.parts)] {
                if owner == id || self.parts[usize::from(owner)] {
                    self.part(id.into());
                }
            }
        }
    }

    fn part(&mut self, id: usize) {
        if std::mem::replace(&mut self.parts[id], true) {
            return;
        }
        let part = &self.library.parts[id];
        self.uses(&part.uses);
        let end = usize::from(part.next);
        for (method, part) in self.library.parts[..end].iter().enumerate().skip(id + 1) {
            if self.names[usize::from(part.name)] {
                self.part(method);
            }
        }
    }

    /// The part of a loaded module's outline that the program reaches, and its lambdas.
    pub(crate) fn definitions(
        &self,
        module: &'static Module,
    ) -> (
        Vec<Token>,
        impl Iterator<Item = &'static (u32, u32, u16)> + use<'_>,
    ) {
        let mut outline = Vec::new();
        let mut id = module.parts.start;
        while id < module.parts.end {
            let part = &self.library.parts[id];
            let next = part.next.into();
            if self.parts[id] {
                outline.extend_from_slice(&module.outline[at(&part.outline)]);
                let mut end = usize::from(part.outline.end);
                let opening = end..end + 2;
                for method in (id + 1..next).filter(|&m| self.parts[m]) {
                    let method = at(&self.library.parts[method].outline);
                    if end == opening.start {
                        outline.extend_from_slice(&module.outline[opening.clone()]);
                    }
                    end = method.end;
                    outline.extend_from_slice(&module.outline[method]);
                }
                if end != opening.start {
                    // The parenthesis after the last method.
                    let last = usize::from(self.library.parts[next - 1].outline.end);
                    outline.push(module.outline[last]);
                }
            }
            id = next;
        }
        outline.extend(module.outline.last());
        let parts = module.parts.clone().filter(|&id| self.parts[id]);
        (
            outline,
            parts.flat_map(|id| &module.lambdas[at(&self.library.parts[id].lambdas)]),
        )
    }
}

#[test]
fn the_parts_of_a_module_are_its_whole_outline() {
    for library in crate::standard::LIBRARIES {
        let mut reach = Reach::new(library, 0);
        reach.parts.fill(true);
        for module in library.modules {
            let (outline, lambdas) = reach.definitions(module);
            let starts = |tokens: &[Token]| tokens.iter().map(|t| t.start).collect::<Vec<_>>();
            assert_eq!(starts(&outline), starts(module.outline), "{}", module.name);
            assert!(lambdas.eq(module.lambdas), "{}", module.name);
        }
    }
}

#[test]
fn an_import_reaches_every_exported_function() {
    let library = Library::of("x86_64-linux");
    for &(_, name, module) in crate::standard::EXPORTS {
        let Some(module) = module.filter(|_| name.starts_with(char::is_lowercase)) else {
            continue;
        };
        let mut reach = Reach::new(library, library.modules[module].needs);
        let count = |reach: &Reach| reach.definitions(&library.modules[module]).0.len();
        let before = count(&reach);
        reach.import(Some(module), name);
        assert!(count(&reach) > before, "{name}");
    }
}
