//! What can be wrong with a name, and how each problem is worded.
//!
//! Resolution reports a [`ResolveError`] with the facts. Converting it into a
//! [`PassError`] is the only place that writes sentences, so the wording of
//! the whole stage is read and edited here, by `notes/diagnostics.md`.

use super::{ALIAS_PARTS, Advised, PassError, RebindingScope, counted, given};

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
    ResultRest,
    VariableWithArguments {
        variable: String,
    },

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
                let error = Self::from(format!("`{module}` is a module, not a value"))
                    .label("this module cannot be used as a value")
                    .note("a module's names are imported one by one");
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
                "type `{owner}` has no visible constructor `{member}`"
            ))
            .did_you_mean(similar.as_deref()),
            E::UntestedName { name, place } => {
                let error = Self::from(format!("`{name}` is not in scope here"))
                    .label(format!("the test that binds `{name}` might not succeed here"))
                    .note("a test binds its names along `&`, in `then`, below its `else` line, and in its clause or arm; an `|` keeps only the names both sides bind");
                match place {
                    HiddenPlace::Elsewhere => error,
                    HiddenPlace::Arguments => {
                        error.help("join the test and its use with `&`: `r is Ok(v) & v < 100`")
                    }
                }
            }
            E::CalledValue { written } => {
                Self::from(format!("`{written}` is a value, not a function"))
                    .help(format!("remove the parentheses: `{written}`"))
            }
            E::ExpectWithoutBool => Self::from("`expect` needs `Bool`, but it is not in scope"),

            E::BindingNamesWhole => {
                Self::from("this binding names the value and destructures it")
                    .help("bind the name on its own line, then destructure it on the next")
            }
            E::BindingWithAlternatives => Self::from("this binding cannot contain alternatives")
                .help("test the value: `value is (A(x) | B(x)) else return …`"),
            E::RepeatedInBinding { name } => Self::from(format!("this pattern names `{name}` twice"))
                .label("named again here")
                .note("only clause parameters and tests can compare repeated names")
                .help("give each part its own name"),
            E::RepeatedInAlternative { name } => {
                Self::from(format!("this alternative names `{name}` twice"))
                    .label("named again here")
                    .help("give each part its own name, and compare them in a guard")
            }
            E::RepeatedLocal { name } => Self::from(format!("this pattern names `{name}` twice"))
                .label("named again here"),
            E::ConditionalAssignment { name } => {
                Self::from(format!("this assignment to `{name}` might not execute"))
                    .label("this is in a condition, or the right of `&` or `|`")
                    .help(format!("assign `{name}` on its own line"))
            }
            E::UnreadBinding { name, scope } => {
                let help = match scope {
                    RebindingScope::Nested => format!(
                        "bind the branch result to keep the new value: `{name} = if … then … else {name}`"
                    ),
                    RebindingScope::Clause => {
                        format!("read `{name}` after this line, or remove the binding")
                    }
                };
                Self::from(format!("this binding of `{name}` is unused"))
                    .label("bound again here")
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
                    "group the alternatives: `{name} is ({})`",
                    alternatives.join(" | ")
                )),

            E::EqualityInAlternative { written } => {
                Self::from(format!("this alternative cannot contain `{written}`"))
                    .note("the comparison guards the whole pattern, not one alternative")
                    .help("test each alternative on its own: `r is Ok(==n) | r is Err(_)`")
            }
            E::EqualityInBinding { written } => {
                Self::from(format!("this pattern cannot contain `{written}`"))
                    .note("a comparison can fail, and this pattern must always match")
                    .help("test the value: `value is pattern else return …`")
            }
            E::EqualityWithOwnName { written, name } => Self::from(format!(
                "`{written}` cannot compare with a name its own pattern binds"
            ))
            .help(format!(
                "write `{name}` in place of `{written}` to compare the two parts"
            )),
            E::EqualityWithWhole { name, value } => {
                Self::from(format!("`=={name}` cannot compare the whole value"))
                    .note("a pattern's `==` compares one part of the value")
                    .help(format!("compare the values directly: `{value} == {name}`"))
            }

            E::SumPatternOutsideParameters { sum } => {
                Self::from(format!("`{sum}(…)` cannot match every constructor here"))
                    .note("a type's name matches every constructor only in clause parameters")
                    .help("destructure the value in a clause of its own")
            }
            E::SumPatternTwice { sum } => {
                Self::from(format!("this clause destructures `{sum}(…)` twice"))
                    .note(format!(
                        "`{sum}(…)` in the body rebuilds the one constructor the clause matched"
                    ))
                    .help("match the constructors instead")
            }
            E::SumPatternFields {
                sum,
                bound,
                constructor,
                carried,
            } => Self::from(format!(
                "`{constructor}` has {}, but `{sum}(…)` binds {bound}",
                counted(carried, "field")
            ))
            .note(format!(
                "`{sum}(…)` matches every constructor, so each needs as many fields as it binds"
            ))
            .help("match the constructors instead"),
            E::SumBuiltWithoutPattern { sum } => {
                Self::from(format!("`{sum}(…)` has no constructor to build here"))
                    .note(format!(
                        "`{sum}(…)` rebuilds the constructor that `{sum}(…)` matched in the clause's parameters"
                    ))
                    .help(format!(
                        "write the constructor, or match `{sum}(…)` in the clause's parameters"
                    ))
            }

            E::RepeatedField { field } => {
                Self::from(format!("this record names `{field}` twice")).label("named again here")
            }
            E::NestedFieldOutsideUpdate => {
                Self::from("this record cannot set a field of a field")
                    .help("update a record that has the field: `{a.b: value, *base}`")
            }
            E::OverlappingUpdate { field } => Self::from(format!(
                "this update replaces both `{field}` and a part of `{field}`"
            ))
            .help("replace the whole field or its parts, not both"),

            E::ResultRest => Self::from("this result row cannot end in `*`")
                .note("`*` stands for tags the caller chooses, and a definition returns only the tags it names")
                .help("remove the `*`, or write `_` as the result to let the compiler infer it"),
            E::MisplacedHole => Self::from("`_` cannot be a type here").note(
                "`_` is a type only in a function's signature, where the compiler infers it from the clauses",
            ),
            E::VariableWithArguments { variable } => Self::from(format!(
                "type variable `{variable}` cannot take arguments"
            )),

            E::RepeatedParameter {
                alias,
                name,
                parameter,
            } => {
                let noun = match alias {
                    AliasKind::Type => "alias",
                    AliasKind::Constraint => "constraint alias",
                };
                Self::from(format!("{noun} `{name}` names `{parameter}` twice"))
            }
            E::UndeclaredParameter { alias, variable } => {
                Self::from(format!("alias `{alias}` has no parameter `{variable}`")).help(format!(
                    "add `{variable}` to the alias's parameters, or write a type in its place"
                ))
            }
            E::UnusedParameter { alias, parameter } => Self::from(format!(
                "alias `{alias}` does not use its parameter `{parameter}`"
            ))
            .note(format!(
                "an alias is the same type as its definition, so `{parameter}` would change nothing"
            ))
            .help("remove the parameter, or declare a type with `:`"),
            E::AliasArguments {
                alias,
                expected,
                given: count,
            } => Self::from(format!(
                "alias `{alias}` takes {}, but {} given",
                counted(expected, "type"),
                given(count)
            )),
            E::RecursiveAlias { alias } => Self::from(format!("alias `{alias}` contains itself"))
                .help("declare a recursive type with `:`"),
            E::OversizedAlias { alias } => Self::from(format!(
                "alias `{alias}` expands to more than {ALIAS_PARTS} parts"
            )),

            E::ConstraintAliasAsType { alias } => {
                Self::from(format!("`{alias}` is a constraint alias, not a type"))
                    .help("apply it in a `where` clause")
            }
            E::NotConstraintAlias { name } => {
                Self::from(format!("`{name}` is a type, not a constraint alias"))
            }
            E::ConstraintAliasArguments {
                alias,
                expected,
                given: count,
            } => Self::from(format!(
                "constraint alias `{alias}` takes {}, but {} given",
                counted(expected, "argument"),
                given(count)
            )),
            E::RecursiveConstraintAlias { alias } => {
                Self::from(format!("constraint alias `{alias}` contains itself"))
            }
            E::OversizedConstraintAlias { alias } => Self::from(format!(
                "constraint alias `{alias}` expands to more than {ALIAS_PARTS} aliases"
            )),
            E::BoundOnType { alias, parameter } => Self::from(format!(
                "constraint alias `{alias}` needs a type variable for `{parameter}`"
            ))
            .note(format!("it bounds `{parameter}`, and a bound applies only to a type variable")),
            E::ConflictingBounds { variable, member } => Self::from(format!(
                "these bounds give `{variable}.{member}` two different types"
            )),
        }
    }
}

fn uneven(name: &str) -> String {
    format!("this `|` binds `{name}` in only some alternatives")
}
