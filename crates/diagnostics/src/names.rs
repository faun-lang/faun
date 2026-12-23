//! What can be wrong with a name, and with the patterns, records and types
//! it is written in.

use crate::Span;
use crate::diagnostic::{Advised, Message, Piece, Rewrite, counted, given};

#[derive(Clone, Debug)]
pub enum NameError {
    Unknown {
        kind: NameKind,
        name: String,
        similar: Option<String>,
    },
    /// `std` or `std.host` exports the type, and `import` names it.
    UnimportedType {
        name: String,
        import: String,
    },
    /// `not x`, for which Faun has `!x`.
    Not,
    /// A module imported whole exports the name, and `import` names it.
    UnimportedName {
        name: String,
        import: String,
    },
    ModuleAsValue {
        module: String,
    },
    /// A declared type's name, which is never a structural tag. `constructor`
    /// is one of its visible constructors.
    TypeAsValue {
        name: String,
        constructor: Option<String>,
    },
    /// A bare word that constructors of more than one type in scope own.
    /// `owners` are those types, sorted.
    SharedWord {
        word: String,
        owners: Vec<String>,
    },
    /// `module.member`, where `import` imports the member.
    ModuleMember {
        module: String,
        member: String,
        used: MemberUse,
        import: Option<String>,
    },
    MissingMember {
        owner: String,
        member: String,
        kind: MemberKind,
        similar: Option<String>,
    },
    UnimportedConstructor {
        owner: String,
        constructor: String,
    },
    /// A local named as a type variable of the definition's signature.
    LocalNamesTypeVariable {
        name: String,
    },
    /// A test binds the name, but may not have succeeded here.
    UntestedName {
        name: String,
        place: HiddenPlace,
    },
    CalledValue {
        written: String,
    },
    /// A bare name in `owner`'s block names a member and a definition
    /// outside the block.
    SiblingAndGlobal {
        name: String,
        /// Whether the member is a function, called as `T.name(…)`.
        called: bool,
        owner: String,
        outside: Outside,
    },
    ExpectWithoutBool,
    /// A lambda bound to a name is used other than called or passed.
    StoredLambda {
        name: String,
    },
    EffectfulBoundLambda {
        name: String,
    },
    LambdaArity {
        name: String,
        parameters: usize,
        arguments: usize,
    },

    BindingNamesWhole,
    BindingWithAlternatives,
    RepeatedName {
        name: String,
        comparison: Comparison,
    },
    RepeatedInAlternative {
        name: String,
    },
    ConditionalAssignment {
        name: String,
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
    EqualityWithWhole {
        name: String,
        value: String,
    },

    RepeatedField {
        field: String,
    },
    RepeatedTag {
        tag: String,
    },
    NestedFieldOutsideUpdate,
    OverlappingUpdate {
        field: String,
    },
    BuilderFunction,
    BuilderBase,
    WildField,
    BuilderFields {
        count: usize,
    },

    MisplacedHole,
    /// `alias` names the alias that wrote the `*`, where one did.
    HandedOutRest {
        alias: Option<String>,
    },
    VariableWithArguments {
        variable: String,
    },

    RepeatedParameter {
        owner: OwnerKind,
        name: String,
        parameter: String,
    },
    UndeclaredParameter {
        owner: OwnerKind,
        name: String,
        variable: String,
    },
    UnusedParameter {
        alias: String,
        parameter: String,
    },
    TypeArguments {
        owner: OwnerKind,
        name: String,
        parameters: Vec<String>,
        given: usize,
    },
    RecursiveAlias {
        alias: String,
    },
    OversizedAlias {
        alias: String,
        limit: usize,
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
        limit: usize,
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

#[derive(Clone, Copy, Debug)]
pub enum NameKind {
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

#[derive(Clone, Copy, Debug)]
pub enum MemberKind {
    Method,
    Constructor,
}

/// What the reader does with a module's member.
#[derive(Clone, Copy, Debug)]
pub enum MemberUse {
    Read,
    Called,
}

/// What declares type parameters.
#[derive(Clone, Copy, Debug)]
pub enum OwnerKind {
    Type,
    Alias,
    ConstraintAlias,
}

impl OwnerKind {
    const fn noun(self) -> &'static str {
        match self {
            Self::Type => "type",
            Self::Alias => "alias",
            Self::ConstraintAlias => "constraint alias",
        }
    }
}

/// Whether a pattern may test what it matches with `==name`.
#[derive(Clone, Copy, Debug)]
pub enum Comparison {
    Allowed,
    Rejected,
}

#[derive(Clone, Copy, Debug)]
pub enum Outside {
    TopLevel,
    Imported,
}

#[derive(Clone, Copy, Debug)]
pub enum HiddenPlace {
    Elsewhere,
    Arguments,
}

impl From<NameError> for Message {
    #[expect(
        clippy::too_many_lines,
        reason = "one arm for each mistake, so that similar ones are read together"
    )]
    fn from(error: NameError) -> Self {
        use NameError as E;
        match error {
            E::Unknown {
                kind,
                name,
                similar,
            } => Self::from(format!("unknown {} `{name}`", kind.noun()))
                .did_you_mean(similar.as_deref()),
            E::UnimportedType { name, import } => Self::from(format!("unknown type `{name}`"))
                .help(format!("import it: `{import}`")),
            E::Not => Self::from("unknown name `not`").help("negate a `Bool` with `!`: `!done`"),
            E::UnimportedName { name, import } => Self::from(format!("unknown name `{name}`"))
                .help(format!("import it by name: `{import}`")),
            E::ModuleAsValue { module } => {
                Self::from(format!("`{module}` is a module, not a value"))
                    .label("this module cannot be used as a value")
            }
            E::TypeAsValue { name, constructor } => {
                let error = Self::from(format!("`{name}` is a type, not a value"))
                    .note("a type's name is never a structural tag");
                match constructor {
                    Some(constructor) => error.help(format!(
                        "build a value with a constructor: `{name}.{constructor}`"
                    )),
                    None => error,
                }
            }
            E::SharedWord { word, owners } => {
                let readings: Vec<_> = owners
                    .iter()
                    .map(|owner| format!("`{owner}.{word}`"))
                    .collect();
                let readings = readings.join(" or ");
                Self::from(format!("`{word}` could be {readings}"))
                    .label("more than one type here has this constructor")
                    .note("a word that several types in scope own needs its type's name")
                    .help(format!("write {readings}"))
            }
            E::ModuleMember {
                module,
                member,
                used,
                import,
            } => {
                let error = Self::from(format!("`{module}` is a module, not a value"))
                    .label("this module cannot be used as a value")
                    .note("a module's names are imported one by one");
                match (import, used) {
                    (Some(import), MemberUse::Read) => {
                        error.help(format!("write `{import}` and use `{member}`"))
                    }
                    (Some(import), MemberUse::Called) => {
                        error.help(format!("write `{import}` and call `{member}`"))
                    }
                    (None, _) => error,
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
            E::UnimportedConstructor { owner, constructor } => Self::from(format!(
                "constructor `{owner}.{constructor}` is not imported"
            )),
            E::LocalNamesTypeVariable { name } => {
                Self::from(format!("this binding cannot be named `{name}`"))
                    .note(format!(
                        "the signature names a type variable `{name}`, and `{name}.member` reads its member"
                    ))
                    .help("rename the binding, or the type variable")
            }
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
            E::SiblingAndGlobal {
                name,
                called,
                owner,
                outside,
            } => {
                let arguments = if called { "(…)" } else { "" };
                let outside = match outside {
                    Outside::TopLevel => "a top-level definition",
                    Outside::Imported => "an imported definition",
                };
                Self::from(format!(
                    "`{name}` names both a member of `{owner}` and {outside}"
                ))
                .note("a bare name in a type's block could mean either")
                .help(format!(
                    "write `{owner}.{name}{arguments}` for the member, or rename one of them"
                ))
            }
            E::ExpectWithoutBool => Self::from("`expect` needs `Bool`, but it is not in scope"),
            E::StoredLambda { name } => {
                Self::from(format!("`{name}` is a lambda, which can only be called or passed"))
                    .note("a function is never stored, so no closure exists at run time")
                    .help(format!("call it, `{name}(…)`, or pass it to a call, `xs.map({name})`"))
            }
            E::EffectfulBoundLambda { name } => {
                Self::from(format!("`{name}` is bound to a lambda that calls an effect"))
                    .note("a call of a name without `!` cannot run an effect")
                    .help("pass the lambda to the call directly: `xs.each!(|x| …)`")
            }
            E::LambdaArity {
                name,
                parameters,
                arguments,
            } => Self::from(format!(
                "`{name}` takes {}, but this call passes {}",
                counted(parameters, "argument"),
                counted(arguments, "argument"),
            )),

            E::BindingNamesWhole => {
                Self::from("this binding names the value and destructures it")
                    .help("bind the name on its own line, then destructure it on the next")
            }
            E::BindingWithAlternatives => Self::from("this binding cannot contain alternatives")
                .help("test the value: `value is (A(x) | B(x)) else return …`"),
            E::RepeatedName { name, comparison } => {
                let help = match comparison {
                    Comparison::Allowed => format!("write `=={name}` to compare the two"),
                    Comparison::Rejected => "give each part its own name".to_owned(),
                };
                Self::from(format!("this pattern names `{name}` twice"))
                    .label("named again here")
                    .help(help)
            }
            E::RepeatedInAlternative { name } => {
                Self::from(format!("this alternative names `{name}` twice"))
                    .label("named again here")
                    .help("give each part its own name, and compare them in a guard")
            }
            E::ConditionalAssignment { name } => {
                Self::from(format!("this assignment to `{name}` might not execute"))
                    .label("this is in a condition, or the right of `&` or `|`")
                    .help(format!("assign `{name}` on its own line"))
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
                    .help("test each alternative on its own: `r is Ok(==n) | r is Error(_)`")
            }
            E::EqualityInBinding { written } => {
                Self::from(format!("this pattern cannot contain `{written}`"))
                    .note("a comparison can fail, and this pattern must always match")
                    .help("test the value: `value is pattern else return …`")
            }
            E::EqualityWithWhole { name, value } => {
                Self::from(format!("`=={name}` cannot compare the whole value"))
                    .note("a pattern's `==` compares one part of the value")
                    .help(format!("compare the values directly: `{value} == {name}`"))
            }

            E::RepeatedField { field } => {
                Self::from(format!("this record names `{field}` twice")).label("named again here")
            }
            E::RepeatedTag { tag } => {
                Self::from(format!("this row names `{tag}` twice")).label("named again here")
            }
            E::NestedFieldOutsideUpdate => {
                Self::from("this record cannot set a field of a field")
                    .help("update a record that has the field: `{a.b: value, *base}`")
            }
            E::OverlappingUpdate { field } => Self::from(format!(
                "this update replaces both `{field}` and a part of `{field}`"
            ))
            .help("replace the whole field or its parts, not both"),
            E::BuilderFunction => Self::from("a builder calls a function, and this names none")
                .note("`f.{a: x, b: y}` calls `f` once for each field after the first")
                .help("name the function before `.{`, as in `Result.map2.{a: x, b: y}`"),
            E::WildField => Self::from("only a builder's record has a field named `_`")
                .note("`f.{_: x, a: y}` passes `x` to `f` and leaves it out of the record")
                .help("name the field, or remove it"),
            E::BuilderBase => Self::from("a builder's record cannot have a base")
                .note("a builder builds its record from its fields alone")
                .help("remove the `*` and its base"),
            E::BuilderFields { count } => Self::from(format!(
                "a builder needs two fields or more, and this record has {}",
                if count == 0 { "none" } else { "one" }
            ))
            .note("a builder calls its function once for each field after the first")
            .help("add a field, or build the record from the one value without a builder"),

            E::HandedOutRest { alias } => {
                let error = Self::from("`*` cannot be written in a value the definition gives out")
                    .note("`*` stands for what the caller chooses, so it may be written only where the definition receives a value from its caller: a parameter, a callback's result, and so on");
                match alias {
                    Some(alias) => error
                        .label(format!("`{alias}` stands for a type with `*`"))
                        .help(format!("write the type without its `*` in place of `{alias}`, or `_` to let the compiler infer it")),
                    None => error.help("remove the `*`, or write `_` to let the compiler infer the type"),
                }
            }
            E::MisplacedHole => Self::from("`_` cannot be a type here").note(
                "`_` is a type only in a function's signature, where the compiler infers it from the clauses",
            ),
            E::VariableWithArguments { variable } => Self::from(format!(
                "type variable `{variable}` cannot take arguments"
            )),

            E::RepeatedParameter {
                owner,
                name,
                parameter,
            } => Self::from(format!(
                "{} `{name}` names `{parameter}` twice",
                owner.noun()
            ))
            .label("named again here"),
            E::UndeclaredParameter {
                owner,
                name,
                variable,
            } => Self::from(format!(
                "{} `{name}` has no parameter `{variable}`",
                owner.noun()
            ))
            .help(format!(
                "add `{variable}` to the {}'s parameters, or write a type in its place",
                owner.noun()
            )),
            E::UnusedParameter { alias, parameter } => Self::from(format!(
                "alias `{alias}` does not use its parameter `{parameter}`"
            ))
            .note(format!(
                "an alias is the same type as its definition, so `{parameter}` would change nothing"
            ))
            .help("remove the parameter, or declare a type with `:`"),
            E::TypeArguments {
                owner,
                name,
                parameters,
                given: count,
            } => {
                let error = Self::from(format!(
                    "{} `{name}` takes {}, but {} given",
                    owner.noun(),
                    counted(parameters.len(), "type"),
                    given(count)
                ));
                if parameters.is_empty() {
                    error.help(format!("remove the parentheses: `{name}`"))
                } else {
                    error.help(format!("write `{name}({})`", parameters.join(", ")))
                }
            }
            E::RecursiveAlias { alias } => Self::from(format!("alias `{alias}` contains itself"))
                .help("declare a recursive type with `:`"),
            E::OversizedAlias { alias, limit } => Self::from(format!(
                "alias `{alias}` expands to more than {limit} parts"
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
            E::OversizedConstraintAlias { alias, limit } => Self::from(format!(
                "constraint alias `{alias}` expands to more than {limit} aliases"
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

/// `Int.from_u8(c)` as `c.to_int()`.
#[must_use]
pub fn conversion_method(value: Span, method: &str) -> Rewrite {
    Rewrite {
        help: "convert it".to_owned(),
        code: vec![Piece::Receiver(value), Piece::Text(format!(".{method}()"))],
    }
}

/// `println!(…)` as `host.println!(…)`.
#[must_use]
pub fn host_effect(effect: &str, arguments: Span) -> Rewrite {
    Rewrite {
        help: "call it on the host".to_owned(),
        code: vec![
            Piece::Text(format!("host.{effect}")),
            Piece::Source(arguments),
        ],
    }
}

/// `f(x, y)` as `x.f(y)`, where `rest` is what follows the first argument.
#[must_use]
pub fn method_call(receiver: Span, method: &str, rest: &str) -> Rewrite {
    Rewrite {
        help: "call it as a method".to_owned(),
        code: vec![
            Piece::Receiver(receiver),
            Piece::Text(format!(".{method}({rest}")),
        ],
    }
}
