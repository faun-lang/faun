//! How values of each type travel: as a few words. Small records and variants
//! spread over registers. Larger and recursive ones live in cells.
use crate::ssa::{Elem, Kind, ix};
use barb::{CtorId, Program, TypeId, TypeShape, type_shape};

/// The most words that a value can have outside a cell.
const WIDEST: usize = 6;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Form {
    /// One natural of any size.
    Nat,
    /// One number up to a bound.
    Bounded(u64),
    /// A buffer and a view.
    List {
        empty: CtorId,
        push: CtorId,
        recursive: usize,
        element: TypeId,
    },
    /// The words of every field, in order.
    Product(CtorId),
    /// The same as another type.
    Same(CtorId, TypeId),
    /// A tag, and then slots that the constructors share.
    Sum,
    /// A pointer to a cell with a tag.
    Cell,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct Layout {
    pub(crate) form: Form,
    start: u32,
    len: u32,
}

#[derive(Clone, Copy)]
enum State {
    New,
    /// Its layout is being computed. A use inside itself needs a cell.
    Open {
        recursive: bool,
    },
    Done(Layout),
}

pub(crate) struct Types<'a> {
    p: &'a Program,
    states: Vec<State>,
    kinds: Vec<Kind>,
    /// For each constructor, whether application code uses it directly.
    exposed: Vec<bool>,
}

impl<'a> Types<'a> {
    pub(crate) fn new(p: &'a Program, exposed: Vec<bool>) -> Self {
        Self {
            p,
            states: vec![State::New; p.types().len()],
            kinds: vec![],
            exposed,
        }
    }

    pub(crate) fn kinds(&self, layout: Layout) -> &[Kind] {
        &self.kinds[ix(layout.start)..ix(layout.start + layout.len)]
    }

    pub(crate) fn layout(&mut self, ty: TypeId) -> Layout {
        match self.states[ty.index()] {
            State::Done(layout) => return layout,
            State::Open { .. } => {
                self.states[ty.index()] = State::Open { recursive: true };
                return self.add(Form::Cell, &[Kind::Ptr]);
            }
            State::New => {}
        }
        let layout = match type_shape(self.p, ty) {
            TypeShape::Natural { .. } => self.add(Form::Nat, &[Kind::Nat]),
            TypeShape::Sequence {
                empty,
                push,
                recursive,
                element,
            } => {
                let form = Form::List {
                    empty,
                    push,
                    recursive,
                    element,
                };
                self.add(form, &[Kind::Ptr, Kind::Raw])
            }
            TypeShape::Wrapper { constructor, field } => self.wrapper(constructor, field),
            TypeShape::Unit { constructor } => self.add(Form::Product(constructor), &[]),
            TypeShape::Product { constructor } => self.composite(ty, Some(constructor)),
            _ => self.composite(ty, None),
        };
        self.states[ty.index()] = State::Done(layout);
        layout
    }

    fn add(&mut self, form: Form, kinds: &[Kind]) -> Layout {
        let start = self.kinds.len();
        self.kinds.extend(kinds);
        Layout {
            form,
            start: crate::ssa::id(start),
            len: crate::ssa::id(kinds.len()),
        }
    }

    // The library's word types only hold numbers that fit. It alone can build
    // them, since it doesn't export their constructors.
    fn wrapper(&mut self, ctor: CtorId, field: TypeId) -> Layout {
        let bound = crate::info::library_word(self.p, ctor);
        let natural = matches!(type_shape(self.p, field), TypeShape::Natural { .. });
        if bound != 0 && natural && !self.exposed[ctor.index()] {
            return self.add(Form::Bounded(bound), &[Kind::Raw]);
        }
        let inner = self.layout(field);
        Layout {
            form: match inner.form {
                Form::Bounded(_) => inner.form,
                _ => Form::Same(ctor, field),
            },
            ..inner
        }
    }

    fn composite(&mut self, ty: TypeId, product: Option<CtorId>) -> Layout {
        self.states[ty.index()] = State::Open { recursive: false };
        let mut words = Vec::new();
        if product.is_none() {
            words.push(Kind::Raw);
        }
        for tag in 0..self.p.ctors(ty).len() {
            let ctor = self.p.ctor_at(ty, crate::ssa::id(tag));
            let mut used = [0; 3];
            for &field in self.p.fields(ctor) {
                let layout = self.layout(field);
                for i in 0..ix(layout.len) {
                    let kind = self.kinds[ix(layout.start) + i];
                    if product.is_some() {
                        words.push(kind);
                        continue;
                    }
                    let n = &mut used[kind as usize];
                    if slot(&words, kind, *n).is_none() {
                        words.push(kind);
                    }
                    *n += 1;
                }
            }
        }
        let recursive = matches!(self.states[ty.index()], State::Open { recursive: true });
        if recursive || words.len() > WIDEST {
            return self.add(Form::Cell, &[Kind::Ptr]);
        }
        self.add(product.map_or(Form::Sum, Form::Product), &words)
    }

    /// The layout of a wrapper's contents, through any number of wrappers.
    pub(crate) fn form(&mut self, ty: TypeId) -> Form {
        let mut form = self.layout(ty).form;
        while let Form::Same(_, field) = form {
            form = self.layout(field).form;
        }
        form
    }

    pub(crate) fn element(&mut self, ty: TypeId) -> Elem {
        let layout = self.layout(ty);
        let most = match self.form(ty) {
            Form::Bounded(most) => most,
            Form::Sum if layout.len == 1 => 0xff.max(self.p.ctors(ty).len() as u64),
            _ => u64::MAX,
        };
        let width = match most {
            0..=0xff => 1,
            0x100..=0xffff => 2,
            0x1_0000..=0xffff_ffff => 4,
            _ => 8,
        };
        let kinds = self.kinds(layout).iter().rev();
        let desc = kinds.fold(0, |desc, &kind| desc << 2 | kind as u64);
        Elem(desc | u64::from(layout.len) << 32 | width << 40)
    }
}

/// The position of the `n`th slot of a kind after a sum's tag.
pub(crate) fn slot(words: &[Kind], kind: Kind, n: usize) -> Option<usize> {
    let slots = words.iter().enumerate().skip(1);
    slots.filter(|w| *w.1 == kind).nth(n).map(|w| w.0)
}
