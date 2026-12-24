//! What can be wrong with a name, and how each problem is worded.
//!
//! Resolution reports a [`ResolveError`] with the facts. Converting it into a
//! [`Unplaced`] is the only place that writes sentences, so the wording of
//! the whole stage is read and edited here, by `docs/diagnostics.md`.

use crate::modules::TypeKind;

use super::{ALIAS_PARTS, Advised, UnimportedMember, Unplaced, counted, given};

pub(super) enum ResolveError {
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
    UnimportedMember {
        owner: String,
        member: String,
        unimported: UnimportedMember,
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
    AlreadyBound {
        name: String,
        again: Again,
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

/// What declares type parameters.
#[derive(Clone, Copy)]
pub(super) enum OwnerKind {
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

impl From<TypeKind> for OwnerKind {
    fn from(kind: TypeKind) -> Self {
        match kind {
            TypeKind::Data => Self::Type,
            TypeKind::Alias => Self::Alias,
            TypeKind::Constraints => Self::ConstraintAlias,
        }
    }
}

/// Where a name in scope is bound again, and not as its next value.
#[derive(Clone, Copy)]
pub(super) enum Again {
    InPattern {
        /// Whether the pattern may test what it matches with `==name`.
        can_compare: bool,
    },
    /// By a line in a lambda that the name is outside of.
    InLambda,
    /// By a line in a branch, an arm or another block inside the name's own.
    InBranch,
    /// By a line whose value does not read the earlier one.
    Unread,
}

#[derive(Clone, Copy)]
pub(super) enum Outside {
    TopLevel,
    Imported,
}

#[derive(Clone, Copy)]
pub(super) enum HiddenPlace {
    Elsewhere,
    Arguments,
}

impl From<ResolveError> for Unplaced {
    fn from(error: ResolveError) -> Self {
        use ResolveError as E;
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
            E::UnimportedMember {
                owner,
                member,
                unimported,
            } => unimported.advise(Self::from(format!(
                "constructor `{owner}.{member}` is not imported"
            ))),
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
            E::AlreadyBound { name, again } => already_bound(&name, again),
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

fn already_bound(name: &str, again: Again) -> Unplaced {
    let another = "give this value another name";
    let (label, help) = match again {
        Again::InPattern { can_compare: true } => (
            "bound again here".to_owned(),
            format!("write `=={name}` to compare the two, or {another}"),
        ),
        Again::InPattern { can_compare: false } => {
            ("bound again here".to_owned(), another.to_owned())
        }
        Again::InLambda => (
            format!("the `{name}` outside this lambda would not change"),
            "carry a value from call to call with a fold: `xs.fold(0, |sum, x| sum + x)`"
                .to_owned(),
        ),
        Again::InBranch => (
            format!("the `{name}` outside this block would not change"),
            format!("bind the result of the whole: `{name} = if … then … else {name}`"),
        ),
        Again::Unread => (
            format!("this line does not read the earlier `{name}`"),
            another.to_owned(),
        ),
    };
    Unplaced::from(format!("`{name}` is already bound"))
        .label(label)
        .note(format!(
            "`{name} = f({name})` gives `{name}` its next value, in its own block"
        ))
        .help(help)
}
