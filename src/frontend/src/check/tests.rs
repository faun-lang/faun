use super::*;
use crate::modules;
use std::path::PathBuf;

use crate::scratch::Scratch as Fixture;

impl Fixture {
    fn load(&self, entry_source: &str) -> crate::ResolvedProgram {
        let standard = self.standard();
        let entry = self.write("main.fn", entry_source);
        let host = self.write("host.fn", "export {Host}\nHost : {argc: Nat}\n");
        let loaded = modules::load_program(&entry, &standard, &host).unwrap();
        crate::resolve(loaded).unwrap()
    }
}

fn expressions(checked: &crate::typed::Program) -> Vec<&crate::typed::Expr> {
    let mut expressions = Vec::new();
    for function in &checked.functions {
        if let crate::typed::Definition::Body(clauses) = &function.definition {
            for expression in clauses.iter().flat_map(crate::typed::Clause::exprs) {
                expression.for_each_within(&mut |inner| expressions.push(inner));
            }
        }
    }
    expressions
}

fn methods(checked: &crate::typed::Program) -> Vec<Symbol> {
    expressions(checked)
        .into_iter()
        .filter_map(|expr| match expr.kind {
            crate::typed::ExprKind::Method(crate::typed::Target::Direct(target), _) => Some(target),
            _ => None,
        })
        .collect()
}

#[test]
fn groups_clauses_and_lifts_methods() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram {
        program,
        context: cx,
    } = fixture.load(
        "pick : Nat -> Nat\npick(0) -> 1\npick(_) -> 2\n\
         external : Nat -> Nat\n\
         Switch : [Off, On].(flip(Off) -> On\nflip(On) -> Off)\n",
    );
    let declared = n::normalize(program);
    let named = |suffix| {
        declared
            .functions
            .iter()
            .find(|function| cx.symbols.text(function.name).ends_with(suffix))
            .unwrap()
    };
    let pick = named("$$pick");
    assert!(pick.signature.is_some());
    assert_eq!(pick.clauses.len(), 2);
    for (clause, expected) in pick.clauses.iter().zip([1u32, 2]) {
        assert_eq!(
            clause.body.result.kind,
            h::ExprKind::Number(expected.into())
        );
    }
    assert!(named("$$external").clauses.is_empty());
    assert!(named("$$external").signature.is_some());
    let method = named("Switch.flip");
    assert!(method.signature.is_none());
    assert_eq!(method.clauses.len(), 2);
    assert!(declared.data.contains_key(&method.owner.unwrap()));
}

#[test]
fn elaborates_literals_by_type() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture.load(
        "natural : Nat\nnatural = 42\ninteger : Int\ninteger = -42\ntext : Str\ntext = \"é\"\n",
    );
    let checked = crate::checked(program, &mut cx).unwrap();
    let entry = *cx.package.last().unwrap();
    let expressions: Vec<_> = checked
        .functions
        .iter()
        .filter(|function| function.module == entry)
        .flat_map(|function| match &function.definition {
            crate::typed::Definition::Body(clauses) => clauses.as_slice(),
            crate::typed::Definition::External(_) => &[],
        })
        .map(|clause| &clause.body.result)
        .collect();
    assert_eq!(expressions.len(), 3);
    for ty in [cx.prelude.str_, cx.prelude.nat, cx.prelude.int] {
        assert!(
            expressions
                .iter()
                .any(|expr| expr.ty == Ty::named(ty, Vec::new())
                    && matches!(expr.kind, crate::typed::ExprKind::Literal(_)))
        );
    }
}

#[test]
fn preserves_unwrapped_expression_sites() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture.load(
        "Label : [Label].(inspect : Label -> Str\ninspect(_) -> \"label\")\n\
         text : Label -> Str\ntext(value) -> \"${value}\"\n\
         rest : List(Nat) -> List(Nat)\nrest(values) -> [*values]\n",
    );
    let declared = n::normalize(program);
    let expected: Vec<_> = declared
        .functions
        .iter()
        .filter_map(|function| {
            let expression = &function.clauses.first()?.body.result;
            let inner = match &expression.kind {
                h::ExprKind::String(parts) => match parts.as_slice() {
                    [h::StringPart::Interpolation(interpolation)] => interpolation,
                    _ => return None,
                },
                h::ExprKind::List(elements, Some(rest)) if elements.is_empty() => rest,
                _ => return None,
            };
            Some((function.name, inner.site, inner.span))
        })
        .collect();
    assert_eq!(expected.len(), 2);
    let checked = type_check(declared, &mut cx).unwrap();
    for (name, site, span) in expected {
        let function = checked
            .functions
            .iter()
            .find(|function| function.name == name)
            .unwrap();
        let crate::typed::Definition::Body(clauses) = &function.definition else {
            panic!("a written body")
        };
        let expression = &clauses[0].body.result;
        assert_eq!(expression.site, site);
        assert_eq!(expression.span, span);
    }
}

#[test]
fn retains_inferred_operations() {
    use crate::typed::{ExprKind, Target};
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture.load(
        "field : {value: Nat} -> Nat\nfield(record) -> record.value\n\
         Flip : [Off, On].(not : Flip -> Flip\nnot(Off) -> On\nnot(On) -> Off)\n\
         flip(x) -> x.not()\n",
    );
    let checked = crate::checked(program, &mut cx).unwrap();
    let expressions = expressions(&checked);
    assert!(
        expressions
            .iter()
            .any(|expr| matches!(expr.kind, ExprKind::Project(..)))
    );
    assert!(
        expressions
            .iter()
            .any(|expr| matches!(expr.kind, ExprKind::Method(Target::Bound { .. }, _)))
    );
}

#[test]
fn accepts_never_constructor() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture.load("Outcome : [Never]\nvalue : Outcome\nvalue = Never\n");
    crate::checked(program, &mut cx).unwrap();
}

#[test]
fn instantiates_each_call() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram { program, context: mut cx } = fixture.load(
        "id : a -> a\nid(x) -> x\nnatural : Nat\nnatural = id(1)\ninteger : Int\ninteger = id(-1)\n",
    );
    let id = program
        .modules
        .last()
        .unwrap()
        .items
        .iter()
        .find_map(|item| {
            if let h::Item::Signature(signature) = item {
                Some(signature.name)
            } else {
                None
            }
        })
        .unwrap();
    let checked = crate::checked(program, &mut cx).unwrap();
    let scheme = &checked
        .functions
        .iter()
        .find(|function| function.name == id)
        .unwrap()
        .scheme;
    assert_eq!(scheme.variables.len(), 1);
    let View::Function(parameters, result) = scheme.ty.view() else {
        panic!("id function type")
    };
    assert_eq!(parameters, [result]);
}

#[test]
fn rejects_concrete_polymorphic_body() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture.load("constant : a -> a\nconstant(_) -> 1\n");
    let failure = crate::checked(program, &mut cx).unwrap_err();
    assert!(failure.message.contains("number") || failure.message.contains("mismatch"));
}

#[test]
fn generalizes_between_components() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture
        .load("id(x) -> x\nnatural : Nat\nnatural = id(1)\ninteger : Int\ninteger = id(-1)\n");
    crate::checked(program, &mut cx).unwrap();
}

/// A function is passed into a call; bound to a name, it would be a
/// value a program holds.
#[test]
fn rejects_function_binding() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture.load("id : a -> a\nid(x) -> x\nlocal : Int\nlocal = (\n  f = id\n  f(-1)\n)\n");
    let failure = crate::checked(program, &mut cx).unwrap_err();
    assert!(
        failure.message.contains("cannot name a function"),
        "{}",
        failure.message
    );
}

/// Data a generic definition builds from a function it is passed holds
/// that function, though nothing it writes says so: rejected at the
/// call, whether a record, a tuple, a list or a tag holds it.
#[test]
fn rejects_functions_in_generic_data() {
    let builders = [
        "keep(f) -> {call: f}",
        "keep(f) -> (f, True)",
        "keep(f) -> [f]",
        "keep(f) -> Some(f)",
    ];
    for builder in builders {
        let fixture = Fixture::new("check");
        let source = format!(
            "increment : Nat -> Nat\nincrement(n) -> n + 1\n{builder}\nkept : Bool\nkept = (\n  patterns = keep(increment)\n  True\n)\n"
        );
        let crate::ResolvedProgram {
            program,
            context: mut cx,
        } = fixture.load(&source);
        let failure = crate::checked(program, &mut cx).unwrap_err();
        assert!(
            failure.message.contains("cannot contain a function"),
            "{builder}: {}",
            failure.message
        );
    }
}

#[test]
fn selects_method_by_receiver() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram { program, context: mut cx } = fixture.load(
        "increment : Nat -> Nat\nincrement(n) -> n.add(1)\ntruth : Bool -> Bool\ntruth(b) -> b.not()\n",
    );
    let checked = crate::checked(program, &mut cx).unwrap();
    let targets = methods(&checked);
    assert!(targets.contains(&cx.prelude.bool_not));
    assert!(
        targets
            .iter()
            .any(|target| cx.symbols.text(*target).ends_with("Nat.add"))
    );
}

/// A method several types have, called on a value nothing else says the
/// type of, is a bound the definition carries: `flip` is generic over
/// every type with a `not`.
#[test]
fn infers_bound_for_shared_method() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram { program, context: mut cx } = fixture.load(
        "Flip : [Off, On].(not : Flip -> Flip\nnot(Off) -> On\nnot(On) -> Off)\nflip(x) -> x.not()\n",
    );
    let checked = crate::checked(program, &mut cx).unwrap();
    let scheme = &checked
        .functions
        .iter()
        .find(|function| cx.symbols.text(function.name).ends_with("$$flip"))
        .unwrap()
        .scheme;
    assert_eq!(scheme.bounds.len(), 1);
    assert_eq!(cx.symbols.text(scheme.bounds[0].member), "not");
}

/// So is a method only one type in scope has: a type out of scope may
/// have it too, as `Stdout` has `write!` where only `Host` is
/// imported, and `say!` is generic over both.
#[test]
fn infers_bound_for_unique_method() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram { program, context: mut cx } = fixture.load(
        "Fake : [Fake].(write! : (Fake, Nat) => Nat\nwrite!(_, n) -> n)\nsay!(out, n) -> out.write!(n)\n",
    );
    let checked = crate::checked(program, &mut cx).unwrap();
    let scheme = &checked
        .functions
        .iter()
        .find(|function| cx.symbols.text(function.name).ends_with("$$say!"))
        .unwrap()
        .scheme;
    assert_eq!(scheme.bounds.len(), 1);
    assert_eq!(cx.symbols.text(scheme.bounds[0].member), "write!");
}

/// The receiver is nothing generic: what `anything` returns, which nothing
/// decides. `Bool` is the one type in scope with a `not`, and is not chosen.
#[test]
fn an_undecided_receiver_takes_no_visible_type_s_method() {
    assert_eq!(
        checked_message("anything(n) -> anything(n)\nchoose(n) -> anything(n).not()\n"),
        Err("`not` is called on a value of unknown type".to_owned())
    );
}

#[test]
fn checks_polymorphic_utilities() {
    let root = crate::standard_path();
    let entry = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/programs/utilities.fn");
    let loaded = modules::load_program(&entry, root, &crate::test_host()).unwrap();
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = crate::resolve(loaded).unwrap();
    let checked = crate::checked(program, &mut cx).unwrap();
    assert!(!methods(&checked).is_empty());
}

#[test]
fn exposes_standard_arithmetic() {
    let fixture = Fixture::new("check");
    let entry = fixture.write(
        "arithmetic.fn",
        "nat_ops : (Nat, Nat) -> Nat\n\
         nat_ops(a, b) -> ((((a + b) - b) * b) / b) % b\n\
         int_ops : (Int, Int) -> Int\n\
         int_ops(a, b) -> ((((a + b) - b) * b) / b) % b\n\
         u8_ops : (U8, U8) -> U8\n\
         u8_ops(a, b) -> ((((a + b) - b) * b) / b) % b\n",
    );
    let root = crate::standard_path();
    let loaded = modules::load_program(&entry, root, &crate::test_host()).unwrap();
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = crate::resolve(loaded).unwrap();
    let checked = crate::checked(program, &mut cx).unwrap();
    let methods: HashSet<_> = methods(&checked)
        .into_iter()
        .map(|target| cx.symbols.text(target))
        .collect();
    for ty in ["Nat", "Int", "U8"] {
        for operation in ["add", "sub", "mul", "div", "mod"] {
            assert!(
                methods
                    .iter()
                    .any(|name| name.ends_with(&format!("{ty}.{operation}"))),
                "missing {ty}.{operation}"
            );
        }
    }
}

#[test]
fn rejects_effects_in_pure_contexts() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture.load("stop! : Nat => Nat\nstop!(n) -> n\nbad : Nat\nbad = stop!(0)\n");
    let failure = crate::checked(program, &mut cx).unwrap_err();
    assert!(
        failure
            .message
            .contains("`bad` cannot call the effect `stop!`")
    );
}

/// An effect may stand anywhere in an expression an effect's body holds
/// but where it might be skipped, which the parser rejects: an argument,
/// an operand, a block inside one, and a branch.
#[test]
fn allows_effect_inside_expression() {
    let fixture = Fixture::new("check");
    let stop = "stop! : Bool => Bool\nstop!(b) -> b\nid : Bool -> Bool\nid(b) -> b\n";
    for body in [
        "ok = id(stop!(b))",
        "ok = stop!(b) & b",
        "ok = (\n    s = stop!(b)\n    s\n  )",
        "ok = id((\n    s = stop!(b)\n    s\n  ))",
        "ok = if b then (\n    s = stop!(b)\n    s\n  ) else False",
        "ok = id(if stop!(b) then stop!(b) else False)",
    ] {
        let source = format!("{stop}fine! : Bool => Bool\nfine!(b) -> (\n  {body}\n  ok\n)\n");
        let crate::ResolvedProgram {
            program,
            context: mut cx,
        } = fixture.load(&source);
        crate::checked(program, &mut cx).expect(body);
    }
}

/// A constructor passed where its position wants another type says what
/// it builds and what is wanted, rather than that there is no method.
#[test]
fn reports_constructor_type_mismatch() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture.load("bad : Nat\nbad = Zero.add(True)\n");
    let failure = crate::checked(program, &mut cx).unwrap_err();
    assert_eq!(failure.message, "the argument of `add` has the wrong type");
    assert_eq!(failure.labels[0].text, "expected `Nat`, found `Bool`");
}

/// A record has no `compare`: asked of one, the help names a key to order
/// by, its first two fields in name order, rather than offering to
/// derive what no record has.
#[test]
fn suggests_record_sort_key() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram { program, context: mut cx } = fixture.load(
        "less : ({score: Nat, id: Nat, name: Str}, {score: Nat, id: Nat, name: Str}) -> Order\nless(a, b) -> a.compare(b)\n",
    );
    let failure = crate::checked(program, &mut cx).unwrap_err();
    assert_eq!(
        failure.message,
        "`{id: Nat, name: Str, score: Nat}` has no method `compare`"
    );
    assert_eq!(
        failure.help,
        ["compare a key of each record, such as `(r.id, r.name)`"]
    );
}

/// A type over a record is not offered a derived `compare`, which would be
/// rejected: it is told to write one.
#[test]
fn suggests_explicit_record_comparison() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture.load(
        "Item : {score: Nat, id: Nat}\nless : (Item, Item) -> Order\nless(a, b) -> a.compare(b)\n",
    );
    let failure = crate::checked(program, &mut cx).unwrap_err();
    assert_eq!(failure.message, "`Item` has no method `compare`");
    assert_eq!(
        failure.help,
        [
            "write a `compare` clause in the block of `Item`: `compare(Item(a), Item(b)) -> (a.id, a.score).compare((b.id, b.score))`"
        ]
    );
}

/// A bodyless `compare` over a record, or over a sum with a record in a
/// constructor, is rejected as the type's, not as the record's missing
/// method; only a wrapper's help shows the clause to write.
#[test]
fn rejects_derived_record_comparison() {
    for (source, message, help) in [
        (
            "Item : {score: Nat, id: Nat}.(\n  compare : (Item, Item) -> Order\n)\n",
            "the compiler cannot derive `compare` for `Item`",
            "write a `compare` clause in the block of `Item`: `compare(Item(a), Item(b)) -> (a.id, a.score).compare((b.id, b.score))`",
        ),
        (
            "Shape : [Dot, Box({w: Nat})].(\n  compare : (Shape, Shape) -> Order\n)\n",
            "the compiler cannot derive `compare` for `Shape`",
            "write a `compare` clause in the block of `Shape`",
        ),
    ] {
        let fixture = Fixture::new("check");
        let crate::ResolvedProgram {
            program,
            context: mut cx,
        } = fixture.load(source);
        let failure = crate::checked(program, &mut cx).unwrap_err();
        assert_eq!(failure.message, message);
        assert_eq!(failure.help, [help]);
    }
}

#[test]
fn rejects_negative_nat() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture.load("bad : Nat\nbad = -1\n");
    let failure = crate::checked(program, &mut cx).unwrap_err();
    assert!(failure.message.contains("negative number"));
}

/// Whether the checker accepts `source`, with its message where not.
fn checked_message(source: &str) -> Result<(), String> {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture.load(source);
    crate::checked(program, &mut cx)
        .map(drop)
        .map_err(|failure| failure.message)
}

#[test]
fn binary_operators_require_matching_operands_except_for_shifts() {
    for (op, name, result) in [
        ("+", "add", "a"),
        ("-", "sub", "a"),
        ("*", "mul", "a"),
        ("/", "div", "a"),
        ("%", "mod", "a"),
        ("==", "equals", "Bool"),
        ("!=", "equals", "Bool"),
        ("<", "compare", "Order"),
        ("<=", "compare", "Order"),
        (">", "compare", "Order"),
        (">=", "compare", "Order"),
        ("&", "and", "a"),
        ("|", "or", "a"),
        ("^", "xor", "a"),
        ("<<", "shift_left", "a"),
        (">>", "shift_right", "a"),
    ] {
        let bound = format!("where a.{name} : (a, Nat) -> {result}");
        let named = format!("apply : (a, Nat) -> {result} {bound}\napply(x, n) -> x.{name}(n)");
        assert_eq!(checked_message(&named), Ok(()), "{name}");

        let output = if name == "compare" { "Bool" } else { result };
        let infix = format!("apply : (a, Nat) -> {output} {bound}\napply(x, n) -> x {op} n");
        let expected = match op {
            "<<" | ">>" => Ok(()),
            _ => Err("these operands have different types".to_owned()),
        };
        assert_eq!(checked_message(&infix), expected, "{op}");
    }
}

#[test]
fn arithmetic_leaves_the_result_type_to_the_method() {
    let source = "product : (a, a) -> b where a.mul : (a, a) -> b\nproduct(x, y) -> x * y\n";
    assert_eq!(checked_message(source), Ok(()));
}

/// A member that a bound needs takes a function as a signature does.
#[test]
fn a_bound_s_member_takes_a_function_and_returns_none() {
    for (member, expected) in [
        ("m : (a, Nat -> Nat) -> a", Ok(())),
        ("m : a -> List(Nat)", Ok(())),
        (
            "m : a -> (Nat -> Nat)",
            Err("`a.m` cannot return a function"),
        ),
        (
            "m : a -> List(Nat -> Nat)",
            Err("`a.m` cannot return a value that contains a function"),
        ),
        (
            "m : (a, List(Nat -> Nat)) -> a",
            Err("`a.m` cannot take a value that contains a function"),
        ),
        (
            "m : (a, Nat -> (Nat -> Nat)) -> a",
            Err("this callback cannot return a function"),
        ),
    ] {
        let source = format!("same : a -> a where a.{member}\nsame(x) -> x\n");
        let expected = expected.map_err(str::to_owned);
        assert_eq!(checked_message(&source), expected, "{member}");
    }
}

const PAYLOAD: &str = "T1 : [A1(Nat), C1([Bad, Worse])]\n";

/// A payload is the closed row its constructor declares, even where the
/// body returns it before the constructor is chosen: the value is widened
/// into the caller's row where it is returned.
#[test]
fn returns_a_closed_payload_matched_before_its_constructor_is_chosen() {
    for body in [
        "h0 : Nat -> [Bad, Worse]\nh0(k) -> (A1(k) is (\n  C1(f) then f\n  A1(n) then Bad\n))\n",
        "chain : (Result(a, e), a -> Result(b, e)) -> Result(b, e)\nchain(Ok(value), next) -> next(value)\nchain(Error(error), _) -> Error(error)\nh0 : Nat -> Result(Nat, [Bad, Worse])\nh0(k) -> chain(Ok(k), |x| C1(Bad) is (\n  C1(f) then Error(f)\n  A1(n) then Ok(n)\n))\n",
    ] {
        assert_eq!(checked_message(&format!("{PAYLOAD}{body}")), Ok(()));
    }
}

/// The row such a body returns still takes no tag its signature lacks, and
/// a payload's closed row still takes no row a caller may widen.
#[test]
fn returns_no_payload_row_its_signature_or_constructor_lacks() {
    for (body, message) in [
        (
            "h0 : Nat -> [Bad, Worse]\nh0(k) -> (A1(k) is (\n  C1(f) then f\n  A1(n) then Awful\n))\n",
            "`[Bad, Worse]` has no tag `Awful`",
        ),
        (
            "h0 : Nat -> [Bad, Worse]\nh0(k) -> (\n  r = A1(k) is (\n    C1(f) then f\n    A1(n) then Bad\n  )\n  r is (\n    Bad then Awful\n    _ then r\n  )\n)\n",
            "`[Bad, Worse]` has no tag `Awful`",
        ),
        (
            "h0 : [Bad, Worse, *] -> [Bad, Worse]\nh0(x) -> (C1(x) is (\n  C1(f) then f\n  A1(n) then Bad\n))\n",
            "the argument of `C1` has the wrong type",
        ),
    ] {
        assert_eq!(
            checked_message(&format!("{PAYLOAD}{body}")),
            Err(message.to_owned())
        );
    }
}

/// A closed row has `equals`, including one the body returns, which the
/// comparison keeps closed: the value is widened where it is returned.
#[test]
fn compares_a_row_its_body_returns() {
    let source = "h0 : (Bool, Str) -> [Bad, Worse(Str)]\nh0(flag, s) -> (\n  b = if flag then Bad else Worse(s)\n  if b == Bad then Worse(s) else b\n)\n";
    assert_eq!(checked_message(source), Ok(()));
}

/// A row whose rest the caller chooses has no `equals`, nor does a row
/// holding a type without one, and a comparison names only the row's tags.
#[test]
fn compares_no_returned_row_without_equals() {
    for (source, message) in [
        (
            "h0 : [Bad, *] -> Bool\nh0(x) -> x == Bad\n",
            "`[Bad, *]` has no method `equals`",
        ),
        (
            "Level : Str\nh0 : (Bool, Str) -> [Bad, Worse(Level)]\nh0(flag, s) -> (\n  b = if flag then Bad else Worse(Level(s))\n  if b == Bad then Worse(Level(s)) else b\n)\n",
            "`Level` has no method `equals`",
        ),
        (
            "h0 : (Bool, Str) -> [Bad, Worse(Str)]\nh0(flag, s) -> (\n  b = if flag then Bad else Worse(s)\n  if b == Awful then Worse(s) else b\n)\n",
            "`[Bad, Worse(Str)]` has no tag `Awful`",
        ),
    ] {
        assert_eq!(checked_message(source), Err(message.to_owned()));
    }
}

const SEALED_COUNTER: &str = "Counter : {count: Nat, step: Nat}.(\n\
    of : Nat -> Counter\n\
    of(step) -> Counter({count: 0, step})\n\
    \n\
    count_of(counter) -> counter.count\n\
    reset : Counter -> Counter\n\
    reset(Counter(fields)) -> Counter({count: 0, *fields})\n\
    )\n";

/// Whether a program whose `counter` module ends in `counter` and whose
/// entry is `main` checks.
fn checks_with_counter(counter: &str, main: &str) -> bool {
    let fixture = Fixture::new("check");
    fixture.write("counter.fn", counter);
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture.load(main);
    crate::checked(program, &mut cx).is_ok()
}

#[test]
fn reads_and_copies_fields_of_a_type_exported_with_its_constructors() {
    let counter = format!("export {{Counter.*}}\n{SEALED_COUNTER}");
    assert!(checks_with_counter(
        &counter,
        "import counter {Counter}\n\
         count : Counter -> Nat\n\
         count(counter) -> counter.count\n\
         copied : Counter -> {count: Nat, step: Nat}\n\
         copied(Counter(fields)) -> {count: 1, *fields}\n\
         step : Counter -> Nat\n\
         step(counter) -> counter.step\n",
    ));
}

#[test]
fn reads_and_copies_fields_of_a_sealed_type_inside_its_module() {
    let counter = format!(
        "export {{Counter}}\n{SEALED_COUNTER}\
         step : Counter -> Nat\n\
         step(counter) -> counter.step\n\
         copied : Counter -> {{count: Nat, step: Nat}}\n\
         copied(Counter(fields)) -> {{count: 1, *fields}}\n"
    );
    assert!(checks_with_counter(&counter, "import counter {Counter}\n"));
}

#[test]
fn reads_a_sealed_type_s_field_through_its_own_module_s_definition() {
    let counter = format!("export {{Counter}}\n{SEALED_COUNTER}");
    assert!(checks_with_counter(
        &counter,
        "import counter {Counter}\n\
         count : Counter -> Nat\n\
         count(counter) -> Counter.count_of(counter)\n",
    ));
}

#[test]
fn refuses_a_sealed_type_s_field_outside_its_module() {
    let counter = format!("export {{Counter}}\n{SEALED_COUNTER}");
    assert!(!checks_with_counter(
        &counter,
        "import counter {Counter}\n\
         count : Counter -> Nat\n\
         count(counter) -> counter.count\n",
    ));
}

/// The message and help of the error a program whose `counter` module ends
/// in `counter` and whose entry is `main` fails with.
fn refused_with_counter(counter: &str, main: &str) -> (String, Vec<String>) {
    let fixture = Fixture::new("check");
    fixture.write("counter.fn", counter);
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture.load(main);
    let failure = crate::checked(program, &mut cx).expect_err("the program is refused");
    (failure.message, failure.help)
}

const GETTER_COUNTER: &str = "export {Counter}\n\
    Counter : {count: Nat}.(\n\
    of : Nat -> Counter\n\
    of(count) -> Counter({count})\n\
    count : Counter -> Nat\n\
    count(counter) -> counter.count\n\
    )\n";

#[test]
fn calls_a_sealed_type_s_getter_named_like_its_field() {
    assert!(checks_with_counter(
        GETTER_COUNTER,
        "import counter {Counter}\n\
         count : Counter -> Nat\n\
         count(counter) -> counter.count()\n\
         apply : (Counter, Counter -> Nat) -> Nat\n\
         apply(counter, read) -> read(counter)\n\
         section : Counter -> Nat\n\
         section(counter) -> apply(counter, .count())\n\
         named : Counter -> Nat\n\
         named(counter) -> Counter.count(counter)\n",
    ));
}

#[test]
fn refuses_a_hidden_field_and_calls_the_getter_in_its_help() {
    let main = "import counter {Counter}\n\
        count : Counter -> Nat\n\
        count(p) -> p.count\n";
    assert_eq!(
        refused_with_counter(GETTER_COUNTER, main),
        (
            "field `count` is private to `counter`".to_owned(),
            vec!["call the method: `p.count()`".to_owned()],
        )
    );
}

#[test]
fn refuses_a_hidden_field_with_no_getter_and_names_the_export() {
    let counter = format!("export {{Counter}}\n{SEALED_COUNTER}");
    let main = "import counter {Counter}\n\
        step : Counter -> Nat\n\
        step(p) -> p.step\n";
    let (message, help) = refused_with_counter(&counter, main);
    assert_eq!(message, "field `step` is private to `counter`");
    assert_eq!(
        help,
        ["use a method of `Counter`, or export its constructors: `export {Counter.*}`"]
    );
}

#[test]
fn reads_a_field_and_calls_a_method_of_the_same_name() {
    assert_eq!(
        checked_message(
            "Both : {a: Nat}.(\n\
             a : Both -> Both\n\
             a(both) -> both\n\
             )\n\
             field : Both -> Nat\n\
             field(both) -> both.a\n\
             method : Both -> Both\n\
             method(both) -> both.a()\n\
             apply : (Both, Both -> b) -> b\n\
             apply(both, read) -> read(both)\n\
             fields : Both -> Nat\n\
             fields(both) -> apply(both, .a)\n\
             methods : Both -> Both\n\
             methods(both) -> apply(both, .a())\n",
        ),
        Ok(())
    );
}

#[test]
fn refuses_a_method_read_without_parentheses() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture.load(
        "Counter : {count: Nat}.(\n\
         doubled : Counter -> Nat\n\
         doubled(counter) -> counter.count\n\
         )\n\
         twice : Counter -> Nat\n\
         twice(p) -> p.doubled\n",
    );
    let failure = crate::checked(program, &mut cx).expect_err("the read is refused");
    assert_eq!(failure.message, "`Counter` has no field `doubled`");
    assert_eq!(failure.help, ["call the method: `p.doubled()`"]);
}

#[test]
fn refuses_a_section_that_names_a_method_without_parentheses() {
    let fixture = Fixture::new("check");
    let crate::ResolvedProgram {
        program,
        context: mut cx,
    } = fixture.load(
        "Counter : {count: Nat}.(\n\
         doubled : Counter -> Nat\n\
         doubled(counter) -> counter.count\n\
         )\n\
         apply : (Counter, Counter -> Nat) -> Nat\n\
         apply(counter, read) -> read(counter)\n\
         twice : Counter -> Nat\n\
         twice(counter) -> apply(counter, .doubled)\n",
    );
    let failure = crate::checked(program, &mut cx).expect_err("the section is refused");
    assert_eq!(failure.message, "`Counter` has no field `doubled`");
    assert_eq!(failure.help, ["call the method: `.doubled()`"]);
}
