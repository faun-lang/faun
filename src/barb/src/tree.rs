//! Recognize recursive functions that build or read trees.
use super::partial::{self, Branch, Call, Domain};
use super::{Arm, ConstId, CtorId, FnId, Program, TypeId, TypeShape, type_shape};

/// What a definition does with a recursive tree whose other fields are scalars.
///
/// [`Facts::tree_role`](super::Facts::tree_role) returns this for each
/// definition. Lowering stores it on the machine function, where the proofs
/// about storage use it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum TreeRole {
    /// Neither a builder nor a reader.
    #[default]
    Other,
    /// Builds a tree and takes only scalars.
    Builder,
    /// Takes one tree, and possibly scalars, and returns a scalar.
    Reader,
}

pub(super) fn analyze(
    program: &Program,
    recognized: &super::recognised::Recognised,
) -> Vec<TreeRole> {
    (0..program.functions().len())
        .map(|at| role(program, recognized, FnId::at(at)))
        .collect()
}

fn scalar(program: &Program, ty: TypeId, remaining: usize) -> bool {
    if remaining == 0 {
        return false;
    }
    match type_shape(program, ty) {
        TypeShape::Natural { .. } | TypeShape::Enumeration | TypeShape::Unit { .. } => true,
        TypeShape::Wrapper { field, .. } => scalar(program, field, remaining - 1),
        TypeShape::Product { constructor } => program
            .fields(constructor)
            .iter()
            .all(|&field| scalar(program, field, remaining - 1)),
        _ => false,
    }
}

/// Returns whether a reader may return `ty`. It can be a scalar, or a sum of
/// scalars, which a reader that can fail returns.
pub(super) fn scalar_result(program: &Program, ty: TypeId) -> bool {
    let limit = program.types().len();
    scalar(program, ty, limit)
        || matches!(type_shape(program, ty), TypeShape::Sum)
            && program.ctors(ty).iter().all(|ctor| {
                let fields = program.types_of(ctor.fields).iter();
                fields
                    .into_iter()
                    .all(|&field| scalar(program, field, limit))
            })
}

fn tree(program: &Program, ty: TypeId) -> bool {
    let mut recursive = false;
    let valid = program.ctors(ty).iter().all(|ctor| {
        program.types_of(ctor.fields).iter().all(|&field| {
            if field == ty {
                recursive = true;
                true
            } else {
                scalar(program, field, program.types().len())
            }
        })
    });
    valid && recursive && matches!(type_shape(program, ty), TypeShape::Sum)
}

fn candidate(program: &Program, id: FnId) -> Option<(TreeRole, TypeId)> {
    let result = program.function(id).result;
    let params = program.params(id);
    if tree(program, result)
        && params
            .iter()
            .all(|&ty| scalar(program, ty, program.types().len()))
    {
        Some((TreeRole::Builder, result))
    } else if scalar_result(program, result) {
        let trees: Vec<_> = params
            .iter()
            .copied()
            .filter(|&ty| tree(program, ty))
            .collect();
        (trees.len() == 1
            && params
                .iter()
                .all(|&ty| ty == trees[0] || scalar(program, ty, program.types().len())))
        .then(|| (TreeRole::Reader, trees[0]))
    } else {
        None
    }
}

pub(super) fn role(
    program: &Program,
    recognized: &super::recognised::Recognised,
    id: FnId,
) -> TreeRole {
    let Some(body) = program.function(id).body() else {
        return TreeRole::Other;
    };
    let params = program.params(id);
    let candidate = candidate(program, id);
    let Some((role, tree)) = candidate else {
        return TreeRole::Other;
    };
    let mut scan = Scan {
        program,
        recognized,
        id,
        tree,
        role,
        recurses: false,
        constructs: false,
    };
    if partial::inspect(program, &mut scan, body, params.iter().copied()).is_some()
        && (role == TreeRole::Reader || scan.recurses && scan.constructs)
    {
        role
    } else {
        TreeRole::Other
    }
}

struct Scan<'a> {
    program: &'a Program,
    recognized: &'a super::recognised::Recognised,
    id: FnId,
    tree: TypeId,
    role: TreeRole,
    recurses: bool,
    constructs: bool,
}

impl Domain for Scan<'_> {
    type Value = TypeId;

    fn constant(&mut self, value: ConstId) -> Option<TypeId> {
        let value = self.program.constant(value);
        let owner = value.owner();
        // A builder may store a constant tree. A reader must only read
        // descendants of its argument.
        (owner != self.tree
            || self.role == TreeRole::Builder
            || self.program.fields(value.constructor()).is_empty())
        .then_some(owner)
    }

    fn construct(&mut self, ctor: CtorId, fields: Vec<TypeId>) -> Option<TypeId> {
        let owner = self.program.ctor(ctor).owner;
        if owner == self.tree {
            if self.role != TreeRole::Builder {
                return None;
            }
            self.constructs = true;
        } else if fields.contains(&self.tree) {
            return None;
        }
        Some(owner)
    }

    fn call(&mut self, callee: FnId, args: Vec<TypeId>, _: usize) -> Option<Call<TypeId>> {
        if callee == self.id {
            self.recurses = true;
        } else if !self.recognized.is_recognised(callee) || args.contains(&self.tree) {
            return None;
        }
        Some(Call::Return(self.program.function(callee).result))
    }

    fn branch(&mut self, &ty: &TypeId, _: &[Arm]) -> Option<Branch<TypeId>> {
        (ty != self.tree || self.role == TreeRole::Reader).then(|| Branch::agree(|ty| ty))
    }
}
