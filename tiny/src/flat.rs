//! Give every record its layout once the whole program is known. A record that
//! can't contain itself becomes its fields: separate values in a function,
//! arguments of a call, and words side by side in a list or in another record.
//! The others stay behind a pointer.
mod few;
mod layout;
mod rewrite;

use crate::Ssa;
use crate::check::{END_RECORD, FAILED, RECORD, TRY, Types, payload};
use crate::ssa::{End, Repr};

pub(crate) fn flatten(program: &mut [(usize, Ssa)], types: &mut Types) {
    for (_, f) in &mut *program {
        errors(f);
    }
    let layouts = layout::Layouts::find(program, types);
    let functions = rewrite::signatures(program);
    let mut writer = rewrite::Writer::new(&layouts, &functions, program);
    for (id, f) in program {
        if writer.changes(f) {
            *f = writer.function(*id, f);
        }
    }
}

/// Give each block parameter that can get an error the type of a result. A loop
/// can start with a record and stop at an error.
fn errors(f: &mut Ssa) {
    let mut types = std::mem::take(&mut f.repr);
    let mut changed = true;
    while changed {
        changed = false;
        for block in &f.blocks {
            let End::Jump(to, args) = block.end else {
                continue;
            };
            for (p, &x) in f.blocks[to.index()].params().zip(f.args(args)) {
                let t = types[p.index()].ty();
                let from = types[x.index()].ty();
                let fails = from == FAILED || payload(from).is_some();
                if fails && matches!(t, RECORD..=END_RECORD) {
                    types[p.index()] = Repr::of(t + TRY);
                    changed = true;
                }
            }
        }
    }
    f.repr = types;
}
