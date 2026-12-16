//! Pass the changing state to each child in the order the fold reads them.
//! The original recursive calls become dead when their constructor disappears.

use super::{Atom, Children, Expr, ExprId, FnId, HashMap, Local, Program, Range, Read, copy};

fn local(i: usize) -> Atom {
    Atom(Local::at(i))
}

pub(super) struct Fold {
    pub id: FnId,
    pub state: Vec<Atom>,
    pub children: HashMap<usize, Range>,
}

pub(super) fn worker(
    p: &mut Program,
    build: FnId,
    read: &Read,
    arms: Range,
    tails: &[ExprId],
) -> Option<FnId> {
    if shares_child(p, build, tails) {
        return None;
    }
    let mut params = p.params(build).to_vec();
    let base = params.len();
    params.extend_from_slice(&p.params(read.id)[1..]);
    let name = format!(
        "{}+{}",
        p.name(p.function(build).name),
        p.name(p.function(read.id).name)
    );
    let result = p.function(read.id).result;
    let id = p.declare(&name, &params, result);
    let mut fold = Fold {
        id,
        state: (base..params.len()).map(local).collect(),
        children: HashMap::default(),
    };
    let body = copy::body(
        p,
        p.function(build).body()?,
        (0..base).map(local).collect(),
        params.len(),
        Some(&mut |p, s, at, e| {
            if let Expr::Call(f, args) = e
                && f == build
            {
                fold.children.insert(s.level, args);
            }
            if tails.contains(&at) {
                Expr::Atom(read.step(p, s, e, arms, &Children::Deferred(&fold)))
            } else {
                e
            }
        }),
    );
    p.replace_body(id, body);
    let entry = p.declare(&format!("{name}.start"), &params[..base], result);
    seed(p, entry, id, read);
    Some(entry)
}

fn seed(p: &mut Program, entry: FnId, id: FnId, read: &Read) {
    let base = p.params(entry).len();
    let mut s = copy::Scope::at(base);
    let mut args = Vec::with_capacity(base + read.args.len());
    args.extend((0..base).map(local));
    for &seed in &read.args {
        args.push(copy::push(p, &mut s, Expr::Static(seed)));
    }
    let call = Expr::Call(id, p.terms.store_atoms(args.into_iter()));
    let value = copy::push(p, &mut s, call);
    let body = copy::close(p, s, value);
    p.replace_body(entry, body);
}

// Rebuilding a shared subtree per read could multiply work at every depth.
fn shares_child(p: &Program, build: FnId, tails: &[ExprId]) -> bool {
    tails.iter().any(|&tail| {
        let Expr::Con(c, fields) = p.expr(tail) else {
            return false;
        };
        let values = p.atoms(fields);
        p.fields(c)
            .iter()
            .enumerate()
            .any(|(i, &ty)| ty == p.function(build).result && values[..i].contains(&values[i]))
    })
}
