//! `text.split(separator)` where the program only measures and reads the list. The list
//! then has the place where each part starts, and reading it gives a part of the text.
use super::super::Body;
use super::rewrite::{Rewriter, Slice, whole};
use super::{SIZE, START};
use crate::check::{LONGS, TEXT};
use crate::ssa::{Bin, End, Host, Inst, Repr, Val};

#[derive(Clone, Copy)]
pub(super) struct Split {
    pub list: Val,
    pub text: Val,
    pub separator: Val,
}

impl Body<'_> {
    /// The splits whose lists it only measures and reads.
    pub(super) fn splits(self) -> Vec<Split> {
        let split = |&(list, inst): &(Val, Inst)| match inst {
            Inst::Host(Host::SplitText, args) => Some(Split {
                list,
                text: self.args(args)[0],
                separator: self.args(args)[1],
            }),
            _ => None,
        };
        let mut splits: Vec<_> = self.run().filter_map(split).collect();
        if splits.is_empty() {
            return splits;
        }
        let mut escapes = |x: Val| splits.retain(|s| s.list != x);
        for &(_, inst) in self.run() {
            if !matches!(inst, Inst::Length(_) | Inst::Read(..)) {
                inst.inputs(self.operands, &mut escapes);
            }
        }
        for block in self.blocks {
            if let End::Jump(_, args) | End::Return(args) = block.end {
                self.args(args).iter().copied().for_each(&mut escapes);
            }
        }
        splits
    }
}

impl Rewriter<'_> {
    /// Write a split that only gives places, or a use of its list.
    pub(super) fn split(&mut self, v: Val, inst: Inst) -> Option<Slice> {
        let list = match inst {
            Inst::Host(Host::SplitText, _) => v,
            Inst::Length(list) | Inst::Read(list, ..) => list,
            _ => return None,
        };
        let split = *self.splits.iter().find(|s| s.list == list)?;
        Some(match inst {
            Inst::Length(_) => {
                let places = self.push(Inst::Length(self.name(list)), Repr::WORD);
                let one = self.push(Inst::Num(1), Repr::WORD);
                whole(self.word(Bin::Sub, places, one))
            }
            Inst::Read(_, i, _) => self.split_part(v, split, i),
            _ => {
                let [text, start, size] = self.take(split.text, START | SIZE);
                let args = [text, start, size, self.name(split.separator)];
                let args = self.ssa.arguments(args);
                whole(self.push(Inst::Host(Host::SplitPlaces, args), Repr::of(LONGS)))
            }
        })
    }

    /// Item `i` ends where the separator before the next one starts.
    fn split_part(&mut self, v: Val, split: Split, i: Val) -> Slice {
        let (places, i) = (self.name(split.list), self.name(i));
        let start = self.push(Inst::Read(places, i, 0), Repr::WORD);
        let next = if let Some(Inst::Num(i)) = self.ssa.earlier(i) {
            self.push(Inst::Num(i + 1), Repr::NUMERAL)
        } else {
            let one = self.push(Inst::Num(1), Repr::WORD);
            self.word(Bin::Add, i, one)
        };
        let next = self.push(Inst::Read(places, next, 0), Repr::WORD);
        let separator = self.name(split.separator);
        let between = match self.ssa.earlier(separator) {
            Some(Inst::Literal(from, to)) => Inst::Num((to - from).into()),
            _ => Inst::Length(separator),
        };
        let between = self.push(between, Repr::WORD);
        let size = self.word(Bin::Sub, next, start);
        let size = self.word(Bin::Sub, size, between);
        let part = [self.name(split.text), start, size];
        if self.part(v) {
            return part;
        }
        let args = self.ssa.arguments(part);
        whole(self.push(Inst::Host(Host::CopyPart, args), Repr::of(TEXT)))
    }
}
