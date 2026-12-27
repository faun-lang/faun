//! Recognize complete clause groups in the parsed package. Each rule uses
//! f for the definition, single letters for local bindings, and r_* for a
//! callee proved by an earlier rule. Other tokens must match literally.
use crate::facts::Op::{self, *};
use faun_syntax::lex::{Kind, lex};
use std::collections::BTreeMap;

type Words<'a> = Vec<(Kind, &'a str)>;
fn words(source: &str) -> Words<'_> {
    let mut tokens = lex(source).unwrap();
    tokens.pop();
    tokens.iter().map(|t| (t.kind, t.text(source))).collect()
}

#[derive(Default)]
pub(super) struct Rules<'a> {
    pub(super) types: BTreeMap<&'static str, &'a str>,
    bodies: BTreeMap<(&'a str, &'a str), Vec<Words<'a>>>,
    pub(super) ops: BTreeMap<(&'a str, &'a str), Op>,
    names: BTreeMap<&'static str, Vec<&'a str>>,
}

impl<'a> Rules<'a> {
    // Only the module and representation determine a built-in type's role.
    pub(super) fn role(&self, name: &'a str) -> &'a str {
        self.types
            .iter()
            .find_map(|(&role, &actual)| (actual == name).then_some(role))
            .unwrap_or(name)
    }

    pub(super) fn add(
        &mut self,
        owner: &'a str,
        name: &'a str,
        clauses: impl Iterator<Item = &'a str>,
        op: Option<Op>,
    ) {
        self.bodies
            .insert((owner, name), clauses.map(words).collect());
        if let Some(op) = op {
            self.ops.insert((owner, name), op);
            let role = match op {
                Fold => "fold",
                Size => "size",
                _ => return,
            };
            self.names.entry(role).or_default().push(name);
        }
    }

    pub(super) fn knows(&self, role: &str, name: &str) -> bool {
        self.names.get(role).is_some_and(|ns| ns.contains(&name))
    }

    fn matches(&self, pat: &Words, body: &Words) -> bool {
        let mut locals = Vec::new();
        pat.len() == body.len()
            && pat.iter().zip(body).all(|(&(kind, p), &(k, word))| {
                if k != kind {
                    return false;
                }
                if let Some(role) = p.strip_prefix("r_") {
                    return self.knows(role, word);
                }
                if matches!(k, Kind::Ident | Kind::EffectIdent)
                    && p.trim_end_matches('!').len() == 1
                {
                    if let Some(&(_, bound)) = locals.iter().find(|&&(var, _)| var == p) {
                        return bound == word;
                    }
                    if locals.iter().any(|&(_, bound)| bound == word) {
                        return false;
                    }
                    locals.push((p, word));
                    return true;
                }
                if k == Kind::TypeIdent {
                    return self.types.get(p).copied().unwrap_or(p) == word;
                }
                p == word
            })
    }

    fn rule(&mut self, owner: &str, label: &'static str, pattern: &str, op: Option<Op>) {
        let pat: Vec<_> = pattern.split(';').map(words).collect();
        for (&key, body) in &self.bodies {
            if key.0 == owner
                && body.len() == pat.len()
                && pat.iter().zip(body).all(|(p, b)| self.matches(p, b))
            {
                if !label.is_empty() {
                    self.names.entry(label).or_default().push(key.1);
                }
                if let Some(op) = op {
                    self.ops.insert(key, op);
                }
            }
        }
    }

    pub(super) fn analyze(&mut self) {
        self.rule(
            "list",
            "grow",
            "f(_,0)->[];f(x,Succ(n))->[x,*f(x+1,n)]",
            None,
        );
        self.rule(
            "list",
            "fill",
            "f(_,0,b)->b;f(x,Succ(n),b)->f(x,n,[x,*b])",
            None,
        );
        self.rule(
            "list",
            "head",
            "f([])->Error(OutOfBounds);f([x,*])->Ok(x)",
            None,
        );
        self.rule(
            "List",
            "skip",
            "f(x,0)->x;f([],_)->[];f([_,*t],Succ(n))->f(t,n)",
            None,
        );
        self.rule(
            "list",
            "reverse",
            "f([],b)->b;f([x,*t],b)->f(t,[x,*b])",
            None,
        );
        self.rule(
            "List",
            "append",
            "f(a,b)->r_reverse(r_reverse(a,[]),b)",
            None,
        );
        self.rule(
            "list",
            "flat",
            "f([],_,b)->b;f([x,*t],g,b)->f(t,g,b.r_append(g(x)))",
            None,
        );
        self.rule(
            "list",
            "enumerate",
            "f([],_) -> [];f([x,*t],i)->[(i,x),*f(t,i+1)]",
            None,
        );
        self.rule(
            "list",
            "tally",
            "f([],_,n)->n;f([x,*t],p,n) if p(x) then f(t,p,n+1) else f(t,p,n)",
            None,
        );
        for (op, pat) in [
            (Range, "f(n)->r_grow(0,n)"),
            (Repeat, "f(x,n)->r_fill(x,n,[])"),
            (Get, "f(x,i)->r_head(r_skip(x,i))"),
            (First, "f([])->Error(Empty);f([x,*])->Ok(x)"),
            (Last, "f([])->Error(Empty);f([*,x])->Ok(x)"),
            (
                Set,
                "f([],_,_)->[];f([_,*t],0,x)->[x,*t];f([x,*t],Succ(i),y)->[x,*f(t,i,y)]",
            ),
            (Count, "f(x,p)->r_tally(x,p,0)"),
            (WithIndex, "f(x)->r_enumerate(x,0)"),
            (FlatMap, "f(x,g)->r_flat(x,g,[])"),
            (Sum, "f(x)->x.r_fold(a.zero,|s,y|s+y)"),
            (TryEach, "f!([],_)->Ok({});f!([x,*t],g!)->(g!(x)? f!(t,g!))"),
            (
                All,
                "f([],_)->True;f([x,*t],p) if p(x) then f(t,p);f(_,_)->False",
            ),
        ] {
            self.rule("List", "", pat, Some(op));
        }
        self.rule(
            "Result",
            "",
            "f(Ok(x),g)->g(x);f(Error(e),_)->Error(e)",
            Some(TryMap),
        );
        self.rule(
            "Result",
            "default",
            "f(Ok(x),_)->x;f(Error(_),y)->y",
            Some(OkOr),
        );
        self.rule(
            "Bool",
            "choose",
            "f(True,x,_)->x;f(False,_,y)->y",
            Some(Select),
        );
        self.rule("Int", "positive", "f(x)->Pos(x)", Some(OfNat));
        self.rule("Nat", "", "f(x)->Int.r_positive(x)", Some(OfNat));
        self.rule("Nat", "low", "f(x,y)->(x<=y).r_choose(x,y)", None);
        self.rule("Nat", "high", "f(x,y)->(x<=y).r_choose(y,x)", None);
        self.rule("U64", "", "f(U64(x),U64(y))->U64(x.r_low(y))", Some(Min));
        self.rule("U64", "", "f(U64(x),U64(y))->U64(x.r_high(y))", Some(Max));
        self.rule(
            "u8",
            "mod8",
            "f(Pos(n))->n%256;f(NegSucc(n))->255-n%256",
            None,
        );
        self.rule("u64","mod64","f(Pos(n))->n%18446744073709551616;f(NegSucc(n))->18446744073709551615-n%18446744073709551616",None);
        self.rule("U8", "", "f(x)->U8(r_mod8(x.to_int()))", Some(Wrap));
        self.rule("U64", "", "f(x)->U64(r_mod64(x.to_int()))", Some(Wrap));
        self.rule("U8", "byte", "f(U8(x))->x", Some(ToNat));
        self.rule("U64", "", "f(U64(x))->x", Some(ToNat));
        self.rule("U8", "digit", "f(U8('0'..'9'))->True;f(_)->False", None);
        self.rule("nat","decimal","f([],n)->Ok(n);f([x,*t],n) if x.r_digit() then f(t,n*10+(x.r_byte()-'0'));f(_,_)->Error(Malformed)",None);
        self.rule(
            "nat",
            "unsigned",
            "f([])->Error(Malformed);f(x)->r_decimal(x,0)",
            None,
        );
        self.rule(
            "Nat",
            "",
            "f(['+',*t])->r_unsigned(t);f(x)->r_unsigned(x)",
            Some(FromUtf8),
        );
        self.rule(
            "F64",
            "",
            "f(x)->wrap64(sqrt_unpacked(binary64,unpack64(x)))",
            Some(Sqrt),
        );
        self.rule(
            "F64",
            "",
            r#"f(x,n)->Str.from_ascii(fixed(binary64,unpack64(x),n)).r_default("")"#,
            Some(Fixed),
        );
        self.rule(
            "F64",
            "float",
            "f(n)
            if n < 0x10000000000000 then sub(wrap64(n + 0x4330000000000000), two_to_52)
            if n < 0x20000000000000 then wrap64(n + 0x4320000000000000)
            if n < 0x10000000000000000 then add(
              sub(wrap64(n / 0x100000000 + 0x4530000000000000), two_to_84),
              sub(wrap64(n % 0x100000000 + 0x4330000000000000), two_to_52),
            )
            else wrap64(round_pack(binary64, False, n, 3225))",
            Some(Round),
        );
        self.rule(
            "F64",
            "",
            "f(Pos(n))->r_float(n);f(NegSucc(n))->neg(r_float(n+1))",
            Some(Round),
        );
        self.rule("Host", "exit!", "f!(_,s)->system_exit!(s)", Some(Exit));
        self.rule(
            "Host",
            "args!",
            "f!(_)->arguments!(argument_count!({}),argument_byte!)",
            Some(Args),
        );
        self.rule("Host", "", "f!(_,s)->print_from!(s,U64.zero)", Some(Print));
        self.rule(
            "Host",
            "",
            "f!(h,g)->(args=h.r_args!() h.r_exit!(finish!(h.stdout,g({args}))))",
            Some(Run),
        );
        self.rule(
            "Stdout",
            "",
            "f!(_,x)->write_rest!(output,x,x.r_size())",
            Some(Write),
        );
    }
}
