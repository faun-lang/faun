use super::evaluate::{Error, Host, HostResult, Memory, Outcome};
use super::*;
use crate::targets::{Accepted, SymbolTable, Target, compile};
use barb::constructor;
use num_bigint::BigUint;

fn program() -> Program {
    let (mut p, main) = Program::new("main");
    p.define(main, |b, _| {
        let zero = b.constant(Class::Word, 0);
        b.ret(&[zero]);
    });
    p
}

struct Reply {
    calls: Vec<String>,
    respond: fn(&[BigUint]) -> HostResult,
}

impl Host for Reply {
    fn call(
        &mut self,
        name: &str,
        args: &[BigUint],
        _: &mut Memory<'_>,
    ) -> Result<HostResult, Error> {
        self.calls.push(name.to_owned());
        Ok((self.respond)(args))
    }
}

fn reply(respond: fn(&[BigUint]) -> HostResult) -> Reply {
    Reply {
        calls: Vec::new(),
        respond,
    }
}

fn run(
    p: &Program,
    id: FunctionId,
    args: &[BigUint],
    host: &mut Reply,
) -> Result<evaluate::Evaluation, Error> {
    evaluate::evaluate(p, id, args, evaluate::Config::default(), host)
}

fn call_external(p: &mut Program, function: FunctionId) {
    let declaration = p.function(function);
    let classes = p.signature(declaration.params).to_vec();
    let returns = declaration.returns;
    p.define(p.entry(), |b, _| {
        let status = b.constant(Class::Word, 0);
        let args: Vec<_> = classes.iter().map(|&class| b.constant(class, 0)).collect();
        b.call(function, &args);
        if returns == Returns::Never {
        } else {
            b.ret(&[status]);
        }
    });
}

#[derive(Debug)]
struct Provider(u16);

impl Target for Provider {
    fn name(&self) -> &'static str {
        "test provider"
    }
    fn word(&self) -> u16 {
        self.0
    }
    fn provides(&self, routine: &str) -> bool {
        ["exit!", "count!"].contains(&routine)
    }
    /// The built-in routines it provides, and one answering a whole word,
    /// which no built-in routine does.
    fn routines(&self) -> crate::platform::Routines {
        let mut routines = crate::platform::Routines::builtin();
        routines.push(crate::platform::Routine {
            name: "count!".to_owned(),
            parameters: Vec::new(),
            returns: crate::platform::Returns::Value(Class::Word),
        });
        routines.with_word(self.0)
    }
    fn emit(&self, _: Accepted<'_>, _: SymbolTable) -> Result<Vec<u8>, String> {
        Ok(Vec::new())
    }
}

#[test]
fn distinguishes_unit_and_never_returns() {
    for returns in [Returns::Never, Returns::Values([].as_slice())] {
        let mut p = program();
        let effect = p.external("host", &[], returns);
        p.define(p.entry(), |b, _| {
            b.call(effect, &[]);
            let zero = b.constant(Class::Word, 0);
            b.ret(&[zero]);
        });
        if returns == Returns::Never {
            assert!(validate(&p).unwrap_err().contains("does not come back"));
        } else {
            validate(&p).unwrap();
        }
        let mut host = reply(|_| HostResult::Return(vec![]));
        let result = run(&p, effect, &[], &mut host);
        if returns == Returns::Never {
            assert_eq!(
                result.unwrap_err(),
                Error::InvalidProgram("non-returning host returned")
            );
        } else {
            assert_eq!(result.unwrap().outcome, Outcome::Returned(vec![]));
        }
    }
}

#[test]
fn validates_external_signatures_and_return_behavior() {
    for (params, returns) in [
        (&[][..], Returns::Never),
        (&[Class::Address][..], Returns::Never),
        (&[Class::Word][..], Returns::Values(&[][..])),
        (&[Class::Word][..], Returns::Values(&[Class::Word][..])),
    ] {
        let mut p = program();
        let external = p.external("exit!", params, returns);
        call_external(&mut p, external);
        validate(&p).unwrap();
        assert!(
            compile(&Provider(64), &p, SymbolTable::Omitted)
                .unwrap_err()
                .contains("provider contract")
        );
    }
}

#[test]
fn accepts_only_target_word_width_for_abi() {
    for bits in [16, 32, 64] {
        for class in [Class::Word, Class::fixed(bits)] {
            let mut p = program();
            let external = p.external("count!", &[], Returns::Values(&[class]));
            call_external(&mut p, external);
            compile(&Provider(bits), &p, SymbolTable::Omitted).unwrap();
        }
        let mut p = program();
        let external = p.external("count!", &[], Returns::Values(&[Class::fixed(bits - 1)]));
        call_external(&mut p, external);
        assert!(
            compile(&Provider(bits), &p, SymbolTable::Omitted)
                .unwrap_err()
                .contains("provider contract")
        );
    }
}

#[test]
fn rejects_unit_declaration_for_terminal_provider() {
    use crate::platform;
    for returns in [platform::Returns::Unit, platform::Returns::Never] {
        let mut source = barb::Program::default();
        let unit = source.declare_type("Unit");
        source.define_type(unit, &[constructor("Unit", &[])]);
        let never = source.declare_type("Never");
        source.define_type(never, &[]);
        let result = if returns == platform::Returns::Unit {
            never
        } else {
            unit
        };
        let foreign = source.declare("foreign", &[], result);
        let main = source.declare("main", &[], result);
        source.define(main, |b, _| b.call(foreign, &[]));
        source.set_entry(main);
        let mut routines = platform::Routines::default();
        routines.push(platform::Routine {
            name: "foreign".into(),
            parameters: vec![],
            returns,
        });
        let error = lower_built(&source, &routines).unwrap_err();
        assert!(error.contains("about returning"), "{error}");
    }
}
