//! What can be wrong with a name, and how each problem is worded.
//!
//! Resolution reports a [`ResolveError`] with the facts. Converting it into a
//! [`PassError`] is the only place that writes sentences, so the wording of
//! the whole stage is read and edited here, by `notes/diagnostics.md`.

use super::{ALIAS_PARTS, Advised, PassError, RebindingScope, counted};

pub(super) enum ResolveError {
    Unknown {
        kind: NameKind,
        name: String,
        similar: Option<String>,
    },
    /// A module imported whole exports the name, and `import` names it.
    UnimportedName {
        name: String,
        import: String,
    },
    ModuleAsValue {
        module: String,
    },
    /// `verb` is what the reader does with the member once it is imported.
    ModuleMember {
        module: String,
        member: String,
        verb: &'static str,
        import: Option<String>,
    },
    MissingMember {
        owner: String,
        member: String,
        kind: MemberKind,
        similar: Option<String>,
    },
    /// A test binds the name, but may not have succeeded here.
    UntestedName {
        name: String,
        place: HiddenPlace,
    },
    CalledValue {
        written: String,
    },
    ExpectWithoutBool,

    BindingNamesWhole,
    BindingWithAlternatives,
    RepeatedInBinding {
        name: String,
    },
    RepeatedInAlternative {
        name: String,
    },
    RepeatedLocal {
        name: String,
    },
    ConditionalAssignment {
        name: String,
    },
    UnreadBinding {
        name: String,
        scope: RebindingScope,
    },
    UnevenAlternatives {
        name: String,
    },
    /// `bound` is the one alternative `name` takes, and `alternatives` all of
    /// them.
    UngroupedAlternatives {
        name: String,
        bound: String,
        alternatives: Vec<String>,
    },

    EqualityInAlternative {
        written: String,
    },
    EqualityInBinding {
        written: String,
    },
    EqualityWithOwnName {
        written: String,
        name: String,
    },
    EqualityWithWhole {
        name: String,
        value: String,
    },

    SumPatternOutsideParameters {
        sum: String,
    },
    SumPatternTwice {
        sum: String,
    },
    SumPatternFields {
        sum: String,
        bound: usize,
        constructor: String,
        carried: usize,
    },
    SumBuiltWithoutPattern {
        sum: String,
    },

    RepeatedField {
        field: String,
    },
    NestedFieldOutsideUpdate,
    OverlappingUpdate {
        field: String,
    },

    MisplacedHole,
    VariableWithArguments,

    RepeatedParameter {
        alias: AliasKind,
        name: String,
        parameter: String,
    },
    UndeclaredParameter {
        alias: String,
        variable: String,
    },
    UnusedParameter {
        alias: String,
        parameter: String,
    },
    AliasArguments {
        alias: String,
        expected: usize,
        given: usize,
    },
    RecursiveAlias {
        alias: String,
    },
    OversizedAlias {
        alias: String,
    },

    ConstraintAliasAsType {
        alias: String,
    },
    NotConstraintAlias {
        name: String,
    },
    ConstraintAliasArguments {
        alias: String,
        expected: usize,
        given: usize,
    },
    RecursiveConstraintAlias {
        alias: String,
    },
    OversizedConstraintAlias {
        alias: String,
    },
    BoundOnType {
        alias: String,
        parameter: String,
    },
    ConflictingBounds {
        variable: String,
        member: String,
    },
}

#[derive(Clone, Copy)]
pub(super) enum NameKind {
    Name,
    Value,
    Type,
    Method,
    Constructor,
    ConstraintAlias,
}

impl NameKind {
    const fn noun(self) -> &'static str {
        match self {
            Self::Name => "name",
            Self::Value => "value",
            Self::Type => "type",
            Self::Method => "method",
            Self::Constructor => "constructor",
            Self::ConstraintAlias => "constraint alias",
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum MemberKind {
    Method,
    Constructor,
}

#[derive(Clone, Copy)]
pub(super) enum AliasKind {
    Type,
    Constraint,
}

#[derive(Clone, Copy)]
pub(super) enum HiddenPlace {
    Elsewhere,
    Arguments,
}

impl From<ResolveError> for PassError {
    fn from(error: ResolveError) -> Self {
        use ResolveError as E;
        match error {
            E::Unknown {
                kind,
                name,
                similar,
            } => Self::from(format!("unknown {} `{name}`", kind.noun()))
                .did_you_mean(similar.as_deref()),
            E::UnimportedName { name, import } => Self::from(format!("unknown name `{name}`"))
                .help(format!("import it by name: `{import}`")),
            E::ModuleAsValue { module } => {
                Self::from(format!("`{module}` is a module, not a value"))
                    .label("this module cannot be used as a value")
            }
            E::ModuleMember {
                module,
                member,
                verb,
                import,
            } => {
                let error = Self::from(format!(
                    "`{module}` is a module, and its functions are imported by name"
                ))
                .label("this module cannot be used as a value");
                match import {
                    Some(import) => error.help(format!("write `{import}` and {verb} `{member}`")),
                    None => error,
                }
            }
            E::MissingMember {
                owner,
                member,
                kind: MemberKind::Method,
                similar,
            } => Self::from(format!("type `{owner}` has no method `{member}`"))
                .did_you_mean(similar.as_deref()),
            E::MissingMember {
                owner,
                member,
                kind: MemberKind::Constructor,
                similar,
            } => Self::from(format!(
                "type `{owner}` has no constructor `{member}` visible here"
            ))
            .did_you_mean(similar.as_deref()),
            E::UntestedName { name, place } => {
                let error = Self::from(format!(
                    "`{name}` is in scope only where its pattern test succeeds"
                ))
                .label("this test might not succeed here");
                let error = match place {
                    HiddenPlace::Elsewhere => error,
                    HiddenPlace::Arguments => error.help(
                        "a test's names go along `&`, not into a call's arguments: `r is Ok(v) & v < 100`",
                    ),
                };
                error.help("a test binds along its `&` chain, into `then`, into its clause from a guard, for the lines below its `else` line, and into its arm from an arm's pattern; past an `|` only what both sides bind, and nothing under `!` or in `else`")
            }
            E::CalledValue { written } => Self::from(format!(
                "`{written}` is a value, not a function: write `{written}`"
            )),
            E::ExpectWithoutBool => {
                Self::from("`expect` needs `Bool`, but the type is not in scope")
            }

            E::BindingNamesWhole => {
                Self::from("this binding names the value and takes it apart at once")
                    .help("bind the name on its own line, then take that name apart on the next")
            }
            E::BindingWithAlternatives => Self::from(
                "a binding cannot contain alternatives: use `|` in a clause parameter or a test",
            )
            .help("test the value: `value is (A(x) | B(x)) else return …`"),
            E::RepeatedInBinding { name } => Self::from(format!(
                "`{name}` is written twice in a pattern that cannot fail"
            ))
            .label("written again here")
            .help("give each part a separate name: only clause parameters and tests can compare repeated names"),
            E::RepeatedInAlternative { name } => Self::from(format!(
                "`{name}` is written twice in an alternative of an `|`"
            ))
            .label("written again here")
            .help("compare the parts in a guard instead of repeating a name within an alternative"),
            E::RepeatedLocal { name } => {
                Self::from(format!("local `{name}` is bound more than once"))
            }
            E::ConditionalAssignment { name } => {
                Self::from(format!("this assignment to `{name}` might not execute"))
                    .label("in a condition, or the right of `&` or `|`")
                    .help("assign it on a line of its own, before or after")
            }
            E::UnreadBinding { name, scope } => {
                let help = match scope {
                    RebindingScope::Nested => format!(
                        "bind the branch result to keep the updated value: `{name} = if … then … else {name}`"
                    ),
                    RebindingScope::Clause => {
                        "read what it binds, or leave the binding out".to_owned()
                    }
                };
                Self::from(format!("`{name}` is bound again here and nothing reads it"))
                    .label("bound for nothing")
                    .help(help)
            }
            E::UnevenAlternatives { name } => Self::from(uneven(&name)),
            E::UngroupedAlternatives {
                name,
                bound,
                alternatives,
            } => Self::from(uneven(&name))
                .label(format!("this binds `{name}` to `{bound}` alone"))
                .help(format!(
                    "to bind `{name}` to any of them, bracket the alternatives: `{name} is ({})`",
                    alternatives.join(" | ")
                )),

            E::EqualityInAlternative { written } => Self::from(format!(
                "`{written}` compares across alternatives, but another alternative may not bind it"
            ))
            .help("test each alternative on its own, joined by `|`: `r is Ok(==n) | r is Err(_)`"),
            E::EqualityInBinding { written } => Self::from(format!(
                "`{written}` compares only in a clause's head or a test"
            ))
            .help("a binding's pattern cannot fail: test the value with `value is pattern else return …`"),
            E::EqualityWithOwnName { written, name } => Self::from(format!(
                "`{written}` compares with a name from outside its pattern, and this pattern binds `{name}`"
            ))
            .help(format!(
                "write `{name}` again in place of `{written}` to compare the two parts for equality"
            )),
            E::EqualityWithWhole { name, value } => Self::from(format!(
                "`=={name}` compares a part of a pattern, not the whole value"
            ))
            .help(format!(
                "to compare the whole value, write `==` between values: `{value} == {name}`"
            )),

            E::SumPatternOutsideParameters { sum } => Self::from(format!(
                "`{sum}(…)` can match every constructor of `{sum}` only in clause parameters"
            ))
            .help("take the value apart in a clause of its own"),
            E::SumPatternTwice { sum } => Self::from(format!(
                "this clause names `{sum}`'s payload twice, so `{sum}(…)` in its body would have no one constructor to put back"
            ))
            .help("match the constructors instead"),
            E::SumPatternFields {
                sum,
                bound,
                constructor,
                carried,
            } => Self::from(format!(
                "`{constructor}` has {}, but `{sum}` binds {bound}",
                counted(carried, "field")
            ))
            .help(format!(
                "`{sum}(…)` covers every constructor only where each carries as many fields as it names; match the constructors instead"
            )),
            E::SumBuiltWithoutPattern { sum } => Self::from(format!(
                "`{sum}(…)` builds the constructor its clause took apart, and this clause takes none apart as `{sum}`"
            ))
            .help(format!(
                "name the constructor, or take the value apart as `{sum}(…)` among the clause's parameters"
            )),

            E::RepeatedField { field } => {
                Self::from(format!("this record names `{field}` twice")).label("named again here")
            }
            E::NestedFieldOutsideUpdate => Self::from(
                "a field of a field is replaced only in an update: `{a.b: value, *base}`",
            ),
            E::OverlappingUpdate { field } => {
                Self::from(format!("`{field}` is replaced whole and in part"))
                    .help("replace it whole, or each part of it, not both")
            }

            E::MisplacedHole => Self::from("`_` is not allowed as a type here").note(
                "`_` is allowed only in a function's signature, where the clauses decide the type",
            ),
            E::VariableWithArguments => Self::from("a type variable cannot take arguments"),

            E::RepeatedParameter {
                alias,
                name,
                parameter,
            } => {
                let noun = match alias {
                    AliasKind::Type => "alias",
                    AliasKind::Constraint => "constraint alias",
                };
                Self::from(format!(
                    "{noun} `{name}` names its parameter `{parameter}` twice"
                ))
            }
            E::UndeclaredParameter { alias, variable } => Self::from(format!(
                "`{variable}` is not among the parameters of alias `{alias}`"
            ))
            .help(format!(
                "write it among them, `{alias}({variable})`, or name a type"
            )),
            E::UnusedParameter { alias, parameter } => Self::from(format!(
                "alias `{alias}` never uses its parameter `{parameter}`"
            ))
            .help("this alias omits a type parameter, so it cannot distinguish its instantiations: declare a type with `:`"),
            E::AliasArguments {
                alias, expected: 0, ..
            } => Self::from(format!("`{alias}` is an alias and takes no arguments")),
            E::AliasArguments {
                alias,
                expected,
                given,
            } => Self::from(format!(
                "alias `{alias}` expects {}, but this use supplies {given}",
                counted(expected, "type")
            )),
            E::RecursiveAlias { alias } => Self::from(format!("alias `{alias}` names itself"))
                .help("declare a recursive type with `:`"),
            E::OversizedAlias { alias } => Self::from(format!(
                "alias `{alias}` names a type of more than {ALIAS_PARTS} parts"
            )),

            E::ConstraintAliasAsType { alias } => Self::from(format!(
                "`{alias}` is a constraint alias, which is applied in a `where` clause and is no type"
            )),
            E::NotConstraintAlias { name } => {
                Self::from(format!("`{name}` is not a constraint alias"))
            }
            E::ConstraintAliasArguments {
                alias,
                expected,
                given,
            } => Self::from(format!(
                "constraint alias `{alias}` takes {}, and is given {given}",
                counted(expected, "argument")
            )),
            E::RecursiveConstraintAlias { alias } => {
                Self::from(format!("constraint alias `{alias}` applies itself"))
            }
            E::OversizedConstraintAlias { alias } => Self::from(format!(
                "constraint alias `{alias}` applies more than {ALIAS_PARTS} aliases"
            )),
            E::BoundOnType { alias, parameter } => Self::from(format!(
                "constraint alias `{alias}` bounds `{parameter}`, which is given a type rather than a type variable"
            )),
            E::ConflictingBounds { variable, member } => Self::from(format!(
                "`{variable}.{member}` is required twice, at two different types"
            )),
        }
    }
}

fn uneven(name: &str) -> String {
    format!("`{name}` is bound by some alternatives of this `|` and not others")
}
