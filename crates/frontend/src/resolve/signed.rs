//! The type variables a definition's written signature names, which its
//! clauses cannot also bind as locals: in a body, `a.zero` reads the member
//! of type variable `a` only where no local is named `a`.

use super::{HashSet, s};

/// The spellings of the type variables in the signature of the definition
/// that `clause` belongs to, in `block`'s methods or at the top level.
pub(super) fn signature_variables(
    items: &[s::Item],
    tree: &s::Tree,
    source: &str,
    block: Option<&str>,
    clause: s::Name,
) -> HashSet<String> {
    let named = clause.text(source);
    let is_named = |signature: &&s::SignatureDecl| signature.name.text(source) == named;
    let signature = block.map_or_else(
        || {
            items
                .iter()
                .filter_map(|item| match item {
                    s::Item::Signature(signature) => Some(signature),
                    _ => None,
                })
                .find(is_named)
        },
        |owner| {
            items
                .iter()
                .filter_map(|item| match item {
                    s::Item::Data(data) if data.name.text(source) == owner => Some(data),
                    _ => None,
                })
                .flat_map(|data| tree[data.methods].iter())
                .filter_map(|method| match method {
                    s::MethodItem::Signature(signature) => Some(signature),
                    _ => None,
                })
                .find(is_named)
        },
    );
    let mut walk = Walk {
        tree,
        source,
        variables: HashSet::default(),
    };
    if let Some(signature) = signature {
        walk.signature(signature);
    }
    walk.variables
}

struct Walk<'a> {
    tree: &'a s::Tree,
    source: &'a str,
    variables: HashSet<String>,
}

impl Walk<'_> {
    fn signature(&mut self, signature: &s::SignatureDecl) {
        let tree = self.tree;
        for &parameter in &tree[signature.parameters] {
            self.ty(parameter);
        }
        self.ty(signature.result);
        for constraint in &tree[signature.constraints] {
            match constraint {
                s::Constraint::Member {
                    variable,
                    parameters,
                    result,
                    ..
                } => {
                    self.variables.insert(variable.text(self.source).to_owned());
                    for &parameter in &tree[*parameters] {
                        self.ty(parameter);
                    }
                    self.ty(*result);
                }
                s::Constraint::Alias { arguments, .. } => {
                    for &argument in &tree[*arguments] {
                        self.ty(argument);
                    }
                }
            }
        }
    }

    fn ty(&mut self, ty: s::TypeId) {
        let tree = self.tree;
        match &tree[ty] {
            s::Type::Named {
                name, arguments, ..
            } => {
                let text = name.text(self.source);
                if text.starts_with(|character: char| character.is_ascii_lowercase()) {
                    self.variables.insert(text.to_owned());
                }
                for &argument in &tree[*arguments] {
                    self.ty(argument);
                }
            }
            s::Type::Function {
                parameters, result, ..
            } => {
                for &parameter in &tree[*parameters] {
                    self.ty(parameter);
                }
                self.ty(*result);
            }
            s::Type::Variants { constructors, .. } => {
                for constructor in &tree[*constructors] {
                    for &field in &tree[constructor.fields] {
                        self.ty(field);
                    }
                }
            }
            s::Type::Record { fields, .. } => {
                for field in &tree[*fields] {
                    self.ty(field.ty);
                }
            }
            s::Type::Tuple { members, .. } => {
                for &member in &tree[*members] {
                    self.ty(member);
                }
            }
            s::Type::Hole { .. } => {}
        }
    }
}
