//! Compile short, total library expressions while the syntax tree is available.
use crate::facts::{MAX_STEPS, Step};
use faun_syntax::ast::{self, BinaryOp as B, ExprKind as E, Pattern, Type};

pub(crate) fn compile(
    owner: &str,
    text: &str,
    tree: &ast::Tree,
    clauses: &[ast::Clause],
    signature: Option<ast::SignatureDecl>,
    rules: &crate::intrinsics::Rules,
) -> Vec<Step> {
    let named = |id, ty| matches!(tree[id], Type::Named{name,arguments,..} if arguments.is_empty() && name.text(text)==rules.types[ty]);
    let Some(sig) = signature else { return vec![] };
    let params = &tree[sig.ty.parameters];
    if !matches!(owner, "Nat" | "Int" | "U64" | "F64" | "Bool")
        || sig.ty.arrow() != ast::Arrow::Pure
        || !sig.constraints.is_empty()
        || !(1..=2).contains(&params.len())
        || !params.iter().all(|&t| named(t, owner))
        || clauses
            .iter()
            .any(|c| c.patterns.len() != params.len() || !c.results.guarded.is_empty())
    {
        return vec![];
    }
    let result = sig.ty.result;
    let ret = if named(result, owner) {
        owner
    } else if named(result, "Bool") {
        "Bool"
    } else if owner == "Bool" && named(result, "Nat") {
        if params.len() == 1 && clauses.len() == 2 {
            return bool_cases(text, tree, clauses, rules).unwrap_or_default();
        }
        "Nat"
    } else {
        return vec![];
    };
    let [c] = clauses else { return vec![] };
    let params = &tree[c.patterns];
    if !params
        .iter()
        .all(|&p| matches!(tree[p], Pattern::Bind(_) | Pattern::Wild(_)))
    {
        return vec![];
    }
    if let [a, b] = params
        && let (Pattern::Bind(x), Pattern::Bind(y)) = (tree[*a], tree[*b])
        && x.text(text) == y.text(text)
    {
        return vec![];
    }
    let mut recipe = Recipe {
        text,
        tree,
        owner,
        params,
        rules,
        code: vec![],
    };
    if c.results
        .otherwise
        .and_then(|id| recipe.emit(id, ret))
        .is_none()
    {
        return vec![];
    }
    if ret != owner {
        recipe.code.push(if ret == "Bool" {
            Step::AsBool
        } else {
            Step::AsNat
        });
    }
    recipe.code
}

fn bool_cases(
    text: &str,
    tree: &ast::Tree,
    clauses: &[ast::Clause],
    rules: &crate::intrinsics::Rules,
) -> Option<Vec<Step>> {
    let mut values = [None; 2];
    for c in clauses {
        let Pattern::Constructor {
            qualifier: None,
            name,
            fields,
            ..
        } = tree[tree[c.patterns][0]]
        else {
            return None;
        };
        let index = match rules.role(name.text(text)) {
            "False" => 0,
            "True" => 1,
            _ => return None,
        };
        let E::Number(n) = tree[tree.bare(c.results.otherwise?)].kind else {
            return None;
        };
        fields.is_empty().then_some(())?;
        values[index] = Some(n.text(text).parse().ok()?);
    }
    let [Some(no), Some(yes)] = values else {
        return None;
    };
    let mut code = vec![Step::Param(0)];
    if (no, yes) != (0, 1) {
        code.extend([Step::Num(yes), Step::Num(no), Step::Choose]);
    }
    code.push(Step::AsNat);
    Some(code)
}

struct Recipe<'a> {
    text: &'a str,
    tree: &'a ast::Tree,
    owner: &'a str,
    params: &'a [ast::PatternId],
    rules: &'a crate::intrinsics::Rules<'a>,
    code: Vec<Step>,
}

impl Recipe<'_> {
    fn emit(&mut self, id: ast::ExprId, expected: &str) -> Option<()> {
        let (text, tree, owner) = (self.text, self.tree, self.owner);
        let step = match tree[tree.bare(id)].kind {
            E::Name(n)
                if expected == "Bool"
                    && matches!(self.rules.role(n.text(text)), "True" | "False") =>
            {
                Step::Num(i64::from(n.text(text) == self.rules.types["True"]))
            }
            E::Name(n) if expected == owner => {
                let i = self.params.iter().position(
                    |&p| matches!(tree[p],Pattern::Bind(x) if x.text(text)==n.text(text)),
                )?;
                Step::Param(u8::try_from(i).ok()?)
            }
            E::Number(n) => Step::Num(match expected {
                "U64" => u64::from_str_radix(n.digits(text), n.radix(text))
                    .ok()?
                    .cast_signed(),
                "Nat" | "Int" => i64::from_str_radix(n.digits(text), n.radix(text)).ok()?,
                "F64" => n.text(text).parse::<f64>().ok()?.to_bits().cast_signed(),
                _ => return None,
            }),
            E::Binary { op, left, right } => {
                let step = match (expected, op) {
                    ("Bool", B::Equal) => Step::Equal,
                    ("Bool", B::Less) if owner != "Bool" => Step::Less,
                    ("Bool", B::LessEqual) if owner != "Bool" => Step::LessEqual,
                    ("Bool", _) => return None,
                    _ if expected != owner => return None,
                    (_, B::Add) => Step::Add,
                    ("Nat", B::Subtract) => Step::NaturalSubtract,
                    (_, B::Subtract) => Step::Subtract,
                    (_, B::Multiply) => Step::Multiply,
                    _ => return None,
                };
                self.emit(left, owner)?;
                self.emit(right, owner)?;
                step
            }
            E::If { condition, yes, no } => {
                self.emit(condition, "Bool")?;
                self.emit(yes, expected)?;
                self.emit(no, expected)?;
                Step::Choose
            }
            E::Method {
                receiver,
                name,
                arguments,
            } if self.rules.knows("choose", name.text(text)) && arguments.len() == 2 => {
                self.emit(receiver, "Bool")?;
                for &a in &tree[arguments] {
                    self.emit(a, expected)?;
                }
                Step::Choose
            }
            _ => return None,
        };
        self.code.push(step);
        (self.code.len() <= MAX_STEPS).then_some(())
    }
}
