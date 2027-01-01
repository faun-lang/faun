//! Functions that walk a list from a place that they're given. They can take the list
//! that a part is from and a later place, and nothing more.
use super::super::Body;
use crate::ssa::{Bin, End, Host, Inst, Repr, Val};

impl Body<'_> {
    /// The list that a function walks and the parameter that says where it starts. It
    /// can only compare places with each other and with the end.
    pub(super) fn walk(self, id: usize) -> Option<[usize; 2]> {
        let params = || self.blocks[0].params();
        let list = params().find(|&p| self.repr[p.index()].pointer())?;
        let mut starts = params().filter(|&p| self.repr[p.index()] == Repr::WORD);
        let start = starts.find(|&start| self.walks(id, [list, start]))?;
        Some([list, start].map(Val::index))
    }

    fn walks(self, id: usize, [list, start]: [Val; 2]) -> bool {
        let mut walk = Walk {
            list,
            places: vec![start],
            sizes: vec![],
        };
        self.run().all(|&(v, inst)| match inst {
            Inst::Call(to, args) => {
                let itself = (to.index() == id).then_some([list, start].map(Val::index));
                walk.passes(self.args(args), itself)
            }
            _ => walk.allows(self, v, inst),
        }) && self.blocks.iter().all(|b| match b.end {
            End::Jump(_, args) | End::Return(args) => walk.passes(self.args(args), None),
            End::Branch(..) => true,
        })
    }
}

/// The values of a function that depend on where the list starts.
struct Walk {
    list: Val,
    places: Vec<Val>,
    /// Each is the size of the list.
    sizes: Vec<Val>,
}

impl Walk {
    /// Whether an instruction gives the same for the rest of the list, or another place.
    fn allows(&mut self, f: Body<'_>, v: Val, inst: Inst) -> bool {
        let place = |x: Val| self.places.contains(&x);
        let size = |x: Val| self.sizes.contains(&x);
        match inst {
            Inst::Length(x) if x == self.list => self.sizes.push(v),
            Inst::Read(x, at, _) if x == self.list => return place(at),
            Inst::Host(Host::Suffix | Host::Sublist | Host::EqualPart, args)
                if let [x, at, ref rest @ ..] = *f.args(args)
                    && x == self.list =>
            {
                return place(at) && rest.iter().all(|&x| self.other(x));
            }
            Inst::Binary(Bin::Add, a, b) if place(a) && !place(b) && !size(b) => {
                self.places.push(v);
            }
            Inst::Binary(Bin::Sub | Bin::Lt | Bin::Ge | Bin::Eq | Bin::Ne, a, b)
                if (size(a) || place(a)) && place(b) || place(a) && size(b) => {}
            _ => {
                let mut other = true;
                inst.inputs(f.operands, |x| other &= self.other(x));
                return other;
            }
        }
        true
    }

    fn other(&self, x: Val) -> bool {
        x != self.list && !self.places.contains(&x) && !self.sizes.contains(&x)
    }

    /// Whether these arguments have the list and a place only where the function that
    /// takes them walks a list, and then both.
    fn passes(&self, args: &[Val], to: Option<[usize; 2]>) -> bool {
        let Some([list, start]) = to else {
            return args.iter().all(|&x| self.other(x));
        };
        let place = self.places.contains(&args[start]);
        let mut others = (0..).zip(args).filter(|&(i, _)| i != list && i != start);
        others.all(|(_, &x)| self.other(x))
            && (args[list] == self.list) == place
            && (place || self.other(args[list]) && self.other(args[start]))
    }
}
