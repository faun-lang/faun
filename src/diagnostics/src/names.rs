//! Mistakes with names, and with the patterns, records and types that contain
//! them.

use crate::calls::{value_called, value_called_with};
use crate::coverage::Alone;
use crate::diagnostic::{Advised, HasAdvice, Message, PassError, Piece, Rewrite, counted, given};
use crate::{ModuleId, Span};

#[derive(Clone, Debug)]
pub enum NameError {
    Unknown {
        kind: NameKind,
        name: String,
        similar: Option<String>,
    },
    /// `faun` or `faun.host` exports the type. `import` is the line that
    /// imports it.
    UnimportedType {
        name: String,
        import: String,
    },
    /// The host exports a type of this name, but the program may have meant to
    /// declare its own. `import` is the line that imports the host's.
    UndeclaredOrUnimportedType {
        name: String,
        import: String,
    },
    /// Nothing exports the type or has a similar name.
    UndeclaredType {
        name: String,
        parameters: usize,
    },
    /// `_a` as a type. Faun writes `a` for any type, and `_` for a type that
    /// the compiler infers.
    TypeWithUnderscore {
        name: String,
    },
    /// `not x`, which Faun writes `!x`.
    Not,
    /// Another module exports the name. `import` is the line that imports it.
    UnimportedName {
        name: String,
        import: String,
    },
    /// `module.member`, where the module exists but is not imported.
    UnimportedModule {
        module: String,
        member: String,
        used: MemberUse,
        import: String,
    },
    /// A call of `name!`, where the program defines the function without the
    /// `!`, as `defined`. That function calls `effect`, so it needs the `!`.
    UnmarkedEffect {
        name: String,
        defined: String,
        at: Span,
        effect: String,
    },
    /// `host`, in a function that does not take it.
    Host,
    ModuleAsValue {
        module: String,
    },
    /// `constructor` is one of the type's visible constructors.
    TypeAsValue {
        name: String,
        constructor: Option<String>,
    },
    /// A word on its own that is a constructor of several types in scope.
    /// `owners` lists those types, sorted.
    SharedWord {
        word: String,
        owners: Vec<String>,
    },
    /// `module.member`, where the module is imported. `import` is the line that
    /// imports the member, if there is one.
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
    /// A local with the name of a type variable in the definition's signature.
    LocalNamesTypeVariable {
        name: String,
    },
    /// A test such as `r is Ok(v)` binds the name, but the test might not have
    /// succeeded here.
    UntestedName {
        name: String,
        place: HiddenPlace,
        /// Whether the name means something outside the test.
        has_outer: bool,
    },
    /// A line binds the name in an earlier block, which has ended.
    BoundInBlock {
        name: String,
    },
    CalledValue {
        written: String,
        /// The number of arguments in a call of a value of this module, or zero
        /// for any other value.
        arguments: usize,
    },
    /// A name on its own in the block of the type `owner`. It could be a member
    /// of the type or a definition outside the block.
    SiblingAndGlobal {
        name: String,
        /// Whether the member is a function, called as `T.name(…)`.
        called: bool,
        owner: String,
        outside: Outside,
    },
    ExpectWithoutBool,

    BindingNamesWhole,
    AlreadyBound {
        name: String,
        first: Span,
        again: Again,
    },
    UnevenAlternatives {
        name: String,
    },
    /// `name is A | B`, which binds `name` to only one alternative. `bound` is
    /// that alternative, and `alternatives` lists all of them.
    UngroupedAlternatives {
        name: String,
        bound: String,
        alternatives: Vec<String>,
    },

    EqualityInAlternative {
        written: String,
        /// Whether the pattern is a clause's parameter.
        in_parameters: bool,
    },
    EqualityInBinding {
        written: String,
        within: Alone,
    },
    EqualityWithWhole {
        name: String,
        value: String,
    },

    RepeatedField {
        field: String,
        first: Span,
    },
    RepeatedTag {
        tag: String,
        first: Span,
    },
    NestedFieldOutsideUpdate,
    /// The section `.add(1)` of `{count: .add(1)}`, which has no base.
    SectionOutsideUpdate {
        field: String,
    },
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
    /// A `*` in the type of a value that the definition gives to its caller.
    /// `alias` is the type alias that contains the `*`, or `None` if the
    /// signature itself does.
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
        first: Span,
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
        parameters: Vec<String>,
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
            Self::ConstraintAlias => "set of bounds",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub enum MemberKind {
    Method,
    Constructor,
}

/// The way that the code uses a module's member.
#[derive(Clone, Copy, Debug)]
pub enum MemberUse {
    Read,
    Called,
}

/// A kind of declaration that has type parameters.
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
            Self::ConstraintAlias => "set of bounds",
        }
    }
}

/// The place where a name in scope is bound again. The line `n = f(n)` is
/// allowed in the block that binds `n`, because it gives `n` its next value.
#[derive(Clone, Copy, Debug)]
pub enum Again {
    InPattern {
        /// Whether the pattern may test what it matches with `==name`.
        can_compare: bool,
    },
    /// On a line in a lambda, where the name is from outside the lambda.
    InLambda,
    /// On a line `name = …` in the block of an `if`'s branch.
    InBranch,
    /// On a line in another block inside the one that binds the name.
    InBlock,
    /// On a line whose value does not read the earlier one.
    Unread,
}

#[derive(Clone, Copy, Debug)]
pub enum Outside {
    TopLevel,
    Imported,
}

#[derive(Clone, Copy, Debug)]
pub enum HiddenPlace {
    /// The test is in one argument of a call, and the name in another.
    Arguments,
    Arm,
    /// The condition of an `if … then … else …`.
    If,
    /// `condition else return …`
    ElseLine,
    /// `if condition return …`
    IfLine,
    /// A test that is a value of its own.
    Test,
    /// A test that is a line of its own.
    Line,
    /// A line `value is name`, which tests nothing.
    LineOfName,
    /// One side of `|`.
    Alternative,
}

impl HiddenPlace {
    fn explain(self, error: Message) -> Message {
        match self {
            Self::Arguments => {
                error.help("join the test and its use with `&`: `r is Ok(v) & v < 100`")
            }
            Self::Arm => error.note("the names in an arm's pattern are in scope only in that arm"),
            Self::If => {
                error.note("the names that an `if` tests for are in scope only in its `then`")
            }
            Self::ElseLine => error.note(
                "the names that an `else` line tests for are in scope only on the lines below it",
            ),
            Self::IfLine => {
                error.note("the names that this `if` tests for are in scope only in its `return`")
            }
            Self::Test => error
                .note("the names in a test are in scope along `&`, and in the `then` of its `if`"),
            Self::Line => {
                error.help("leave the block where the test fails: `r is Ok(v) else return …`")
            }
            Self::LineOfName => error.note("`is` tests a value, and `=` binds one"),
            Self::Alternative => error.note("`|` keeps only the names that both sides bind"),
        }
    }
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
            } => Self::new(format!("unknown {} `{name}`", kind.noun()))
                .did_you_mean(similar.as_deref()),
            E::UnimportedType { name, import } => Self::new(format!("unknown type `{name}`"))
                .help(format!("import it: `{import}`")),
            E::UndeclaredOrUnimportedType { name, import } => {
                Self::new(format!("unknown type `{name}`")).help(format!(
                    "declare it, `{name} : …`, or import the host's: `{import}`"
                ))
            }
            E::UndeclaredType { name, parameters } => {
                let error = Self::new(format!("unknown type `{name}`"));
                error.help(if parameters == 0 {
                    format!(
                        "declare it, such as `{name} : {{name: Str}}` or `{name} : [First, Second]`"
                    )
                } else {
                    let variables: Vec<_> =
                        ('a'..='z').take(parameters).map(String::from).collect();
                    format!("declare it: `{name}({}) : …`", variables.join(", "))
                })
            }
            E::TypeWithUnderscore { name } => {
                let variable = name.trim_start_matches('_');
                Self::new(format!("unknown type `{name}`")).help(format!(
                    "write `{variable}` for any type, or `_` for one that the compiler infers"
                ))
            }
            E::Not => Self::new("unknown name `not`").help("negate a `Bool` with `!`: `!done`"),
            E::UnimportedName { name, import } => Self::new(format!("unknown name `{name}`"))
                .help(format!("import it by name: `{import}`")),
            E::UnimportedModule {
                module,
                member,
                used,
                import,
            } => Self::new(format!("unknown name `{module}`"))
                .note(format!("`{module}` is a module, and its names are imported one by one"))
                .help(use_import(&import, &member, used)),
            E::UnmarkedEffect {
                name,
                defined,
                effect,
                ..
            } => Self::new(format!("unknown name `{name}`")).help(format!(
                "rename `{defined}` to `{name}` where it is defined, since it calls `{effect}`"
            )),
            E::Host => Self::new("unknown name `host`")
                .note("only `main!` receives the host, so any other function needs it as a parameter")
                .help("add `host` to this function's parameters, and pass it in each call"),
            E::ModuleAsValue { module } => {
                Self::new(format!("`{module}` is a module, not a value"))
                    .note("a module's names are imported one by one")
            }
            E::TypeAsValue { name, constructor } => {
                let error = Self::new(format!("`{name}` is a type, not a value"));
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
                Self::new(format!("`{word}` could be {readings}"))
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
                let error = Self::new(format!("`{module}` is a module, not a value"))
                    .note("a module's names are imported one by one");
                match import {
                    Some(import) => error.help(use_import(&import, &member, used)),
                    None => error,
                }
            }
            E::MissingMember {
                owner,
                member,
                kind: MemberKind::Method,
                similar,
            } => Self::new(format!("type `{owner}` has no method `{member}`"))
                .did_you_mean(similar.as_deref()),
            E::MissingMember {
                owner,
                member,
                kind: MemberKind::Constructor,
                similar,
            } => Self::new(format!("type `{owner}` has no constructor `{member}`"))
            .did_you_mean(similar.as_deref()),
            E::UnimportedConstructor { owner, constructor } => Self::new(format!(
                "constructor `{owner}.{constructor}` is not imported"
            )),
            E::LocalNamesTypeVariable { name } => {
                Self::new(format!("this binding cannot be named `{name}`"))
                    .note(format!(
                        "the signature names a type variable `{name}`, and `{name}.member` reads its member"
                    ))
                    .help("rename the binding, or the type variable")
            }
            E::UntestedName {
                name,
                place,
                has_outer,
            } => {
                let label = match place {
                    HiddenPlace::LineOfName => format!("only that `is` can read `{name}`"),
                    _ => format!("the test that binds `{name}` might not succeed here"),
                };
                let error = place.explain(
                    Self::new(format!("`{name}` is not in scope here"))
                        .label(label),
                );
                let error = match place {
                    HiddenPlace::LineOfName => error.help(format!("bind it: `{name} = …`")),
                    _ => error,
                };
                if has_outer {
                    error.help(format!(
                        "to read the `{name}` from outside the test, give the one in the test another name"
                    ))
                } else {
                    error
                }
            }
            E::BoundInBlock { name } => Self::new(format!("`{name}` is not in scope here"))
                .note(format!("the block that binds `{name}` has ended"))
                .help(format!(
                    "end the block with the value, and bind the result of the whole: `{name} = …`"
                )),
            E::CalledValue { written, arguments: 0 } => value_called(&written),
            E::CalledValue { written, arguments } => value_called_with(&written, arguments),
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
                Self::new(format!(
                    "`{name}` names both a member of `{owner}` and {outside}"
                ))
                .note("a bare name in a type's block could mean either")
                .help(format!(
                    "write `{owner}.{name}{arguments}` for the member, or rename one of them"
                ))
            }
            E::ExpectWithoutBool => Self::new("`expect` needs `Bool`, but it is not in scope"),
            E::BindingNamesWhole => {
                Self::new("this binding names the value and destructures it")
                    .help("bind the name on its own line, then destructure it on the next")
            }
            E::AlreadyBound { name, again, .. } => already_bound(&name, again),
            E::UnevenAlternatives { name } => Self::new(uneven(&name)),
            E::UngroupedAlternatives {
                name,
                bound,
                alternatives,
            } => Self::new(uneven(&name))
                .label(format!("this binds `{name}` to `{bound}` alone"))
                .help(format!(
                    "group the alternatives: `{name} is ({})`",
                    alternatives.join(" | ")
                )),

            E::EqualityInAlternative {
                written,
                in_parameters,
            } => Self::new(format!("this alternative cannot contain `{written}`"))
                .note("the comparison guards the whole pattern, not one alternative")
                .help(if in_parameters {
                    "write a clause for each alternative"
                } else {
                    "test each alternative on its own, as `r is Ok(==n) | r is Error(_)` does"
                }),
            E::EqualityInBinding { written, .. } => {
                Self::new(format!("this pattern cannot contain `{written}`"))
                    .note("a comparison can fail, and nothing here says what to do then")
            }
            E::EqualityWithWhole { name, value } => {
                Self::new(format!("`=={name}` cannot compare the whole value"))
                    .note("a pattern's `==` compares one part of the value")
                    .help(format!("compare the values directly: `{value} == {name}`"))
            }

            E::RepeatedField { field, .. } => {
                Self::new(format!("this record names `{field}` twice"))
            }
            E::RepeatedTag { tag, .. } => Self::new(format!("this row names `{tag}` twice")),
            E::NestedFieldOutsideUpdate => {
                Self::new("this record cannot set a field of a field")
                    .help("update a record that has the field: `{a.b: value, *base}`")
            }
            E::SectionOutsideUpdate { field } => {
                Self::new(format!("this record has no old value of `{field}`"))
                    .note("a section as a field's value reads the field of the record after `*`")
                    .help(format!("update a record: `{{{field}: .…, *base}}`"))
            }
            E::OverlappingUpdate { field } => Self::new(format!(
                "this update replaces both `{field}` and a part of `{field}`"
            ))
            .help("replace the whole field or its parts, not both"),
            E::BuilderFunction => Self::new("a builder calls a function, and this names none")
                .note("`f.{a: x, b: y}` calls `f` once for each field after the first")
                .help("name the function before `.{`, as in `Result.map2.{a: x, b: y}`"),
            E::WildField => Self::new("only a builder's record has a field named `_`")
                .note("`f.{_: x, a: y}` passes `x` to `f` and leaves it out of the record")
                .help("name the field, or remove it"),
            E::BuilderBase => Self::new("a builder's record cannot have a base")
                .note("a builder builds its record from its fields alone")
                .help("remove the `*` and its base"),
            E::BuilderFields { count } => Self::new(format!(
                "a builder needs two fields or more, and this record has {}",
                if count == 0 { "none" } else { "one" }
            ))
            .note("a builder calls its function once for each field after the first")
            .help("add a field, or build the record from the one value without a builder"),

            E::HandedOutRest { alias } => {
                let error = Self::new("`*` cannot be written in a value the definition gives out")
                    .note("`*` stands for what the caller chooses, so it can only be in the type of a value the caller gives, such as a parameter");
                match alias {
                    Some(alias) => error
                        .label(format!("`{alias}` stands for a type with `*`"))
                        .help(format!("write the type without its `*` in place of `{alias}`, or `_` to let the compiler infer it")),
                    None => error.help("remove the `*`, or write `_` to let the compiler infer the type"),
                }
            }
            E::MisplacedHole => Self::new("`_` cannot be a type here").note(
                "`_` is a type only in a function's signature, where the compiler infers it from the clauses",
            ),
            E::VariableWithArguments { variable } => Self::new(format!(
                "type variable `{variable}` cannot take arguments"
            )),

            E::RepeatedParameter {
                owner,
                name,
                parameter,
                ..
            } => Self::new(format!(
                "{} `{name}` names `{parameter}` twice",
                owner.noun()
            )),
            E::UndeclaredParameter {
                owner,
                name,
                variable,
            } => Self::new(format!(
                "{} `{name}` has no parameter `{variable}`",
                owner.noun()
            ))
            .help(format!(
                "add `{variable}` to its parameters, or write a type in its place"
            )),
            E::UnusedParameter { alias, parameter } => Self::new(format!(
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
                let error = Self::new(format!(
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
            E::RecursiveAlias { alias } => Self::new(format!("alias `{alias}` contains itself"))
                .help("declare a recursive type with `:`"),
            E::OversizedAlias { alias, limit } => Self::new(format!(
                "alias `{alias}` expands to more than {limit} parts"
            )),

            E::ConstraintAliasAsType { alias, parameters } => {
                Self::new(format!("`{alias}` is a set of bounds, not a type")).help(format!(
                    "write a type variable here, and bound it after the signature: `where {alias}({})`",
                    parameters.join(", ")
                ))
            }
            E::NotConstraintAlias { name } => {
                Self::new(format!("`{name}` is a type, not a set of bounds"))
            }
            E::ConstraintAliasArguments {
                alias,
                expected,
                given: count,
            } => Self::new(format!(
                "set of bounds `{alias}` takes {}, but {} given",
                counted(expected, "argument"),
                given(count)
            )),
            E::RecursiveConstraintAlias { alias } => {
                Self::new(format!("set of bounds `{alias}` contains itself"))
            }
            E::OversizedConstraintAlias { alias, limit } => Self::new(format!(
                "set of bounds `{alias}` expands to more than {limit} others"
            )),
            E::BoundOnType { alias, parameter } => Self::new(format!(
                "set of bounds `{alias}` needs a type variable for `{parameter}`"
            ))
            .note(format!("it bounds `{parameter}`, and a bound applies only to a type variable")),
            E::ConflictingBounds { variable, member } => Self::new(format!(
                "these bounds give `{variable}.{member}` two different types"
            )),
        }
    }
}

impl NameError {
    /// Returns whether one import, definition or correction fixes every use of
    /// the name.
    const fn has_one_fix(&self) -> bool {
        matches!(
            self,
            Self::Unknown { .. }
                | Self::UnimportedType { .. }
                | Self::UndeclaredOrUnimportedType { .. }
                | Self::UndeclaredType { .. }
                | Self::UnimportedName { .. }
                | Self::UnimportedModule { .. }
                | Self::UnimportedConstructor { .. }
                | Self::MissingMember { .. }
        )
    }

    pub fn at(self, module: ModuleId, span: Span) -> PassError {
        if self.has_one_fix() {
            return Message::from(self).at(module, span).with_one_fix();
        }
        match self {
            Self::UnmarkedEffect {
                ref defined, at, ..
            } => {
                let label = format!("`{defined}` is defined here");
                Message::from(self).at(module, span).also(module, at, label)
            }
            Self::AlreadyBound { first, .. } => {
                Message::from(self)
                    .at(module, span)
                    .also(module, first, "bound here")
            }
            Self::RepeatedField { first, .. }
            | Self::RepeatedTag { first, .. }
            | Self::RepeatedParameter { first, .. } => Message::from(self)
                .label("named again here")
                .at(module, span)
                .also(module, first, "first named here"),
            Self::EqualityInBinding { within, .. } => {
                within.advise(Message::from(self).at(module, span))
            }
            _ => Message::from(self).at(module, span),
        }
    }
}

fn already_bound(name: &str, again: Again) -> Message {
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
        Again::InBlock => (
            format!("the `{name}` outside this block would not change"),
            another.to_owned(),
        ),
        Again::Unread => (
            format!("this line does not read the earlier `{name}`"),
            format!("{another}, or read the earlier `{name}` in this line"),
        ),
    };
    Message::new(format!("`{name}` is already bound"))
        .label(label)
        .note(format!(
            "`{name} = f({name})` gives `{name}` its next value, in its own block"
        ))
        .help(help)
}

fn use_import(import: &str, member: &str, used: MemberUse) -> String {
    match used {
        MemberUse::Read => format!("write `{import}`, and use `{member}`"),
        MemberUse::Called => format!("write `{import}`, and call `{member}`"),
    }
}

/// A name from another language, for something that Faun writes in another way.
/// The [`Span`] in a variant is the only argument of the call.
#[derive(Clone, Copy, Debug)]
pub enum Foreign<'a> {
    /// `null`
    Null,
    /// `panic("no")`
    Panic,
    /// `assert(x == 1)`
    Assert,
    Range {
        count: Option<Span>,
    },
    /// `int("42")`, which Faun writes `Int.from_str("42")`.
    Parse {
        /// The number's type.
        ty: &'a str,
        text: Option<Span>,
    },
    /// `Map.new()` or `Map`, which Faun writes `Map.empty`.
    Empty {
        owner: &'a str,
    },
    /// `str(x)` outside an interpolation, which Faun writes `"${x}"`.
    Text {
        value: Span,
    },
    /// `Str([72, 105])`
    Bytes {
        value: Span,
    },
    /// `"${str(x)}"`, where the interpolation needs only `x`.
    InterpolatedText {
        value: Span,
    },
    /// `open("a.txt")`
    Open {
        path: Option<Span>,
    },
    /// `input()`
    Input,
    /// `f(a) -> let y = a`
    Bind,
    /// `await(x)`
    Await,
}

/// Adds how Faun writes `foreign`. This is a help if it is sure to fit the
/// code, and otherwise a note.
#[expect(
    clippy::too_many_lines,
    reason = "one arm for each name that another language has"
)]
pub fn written_otherwise(error: PassError, foreign: Foreign<'_>) -> PassError {
    let around = |before: &str, code: Piece, after: &str| {
        vec![Piece::text(before), code, Piece::text(after)]
    };
    match foreign {
        Foreign::Null => {
            error.help("return a `Result` where a value can be missing: `Ok(…)` or `Error(Missing)`")
        }
        Foreign::Panic => error
            .note("a function returns `Error(…)` to report a failure, and `host.exit!(1)` ends the program"),
        Foreign::Assert => error.note(
            "a test is a line of its own, outside any function: `expect 1 + 2 == 3`",
        ),
        Foreign::Bind => error.help("bind the name above the result, in a block: `-> ( y = … … )`"),
        Foreign::Await => error.note(
            "a call of an effect returns when the effect is done: `line = host.stdin.read_line!()`",
        ),
        Foreign::Range { count: Some(count) } => {
            error.rewrite("call it on `List`", around("List.range(", Piece::Source(count), ")"))
        }
        Foreign::Range { count: None } => {
            error.note("`List.range(3)` is `[0, 1, 2]`, and a range always starts at 0")
        }
        Foreign::Parse {
            ty,
            text: Some(text),
        } => error.rewrite(
            "read the number as a `Result`",
            around(&format!("{ty}.from_str("), Piece::Source(text), ")"),
        ),
        Foreign::Parse {
            ty,
            text: None,
        } => error.note(format!("`{ty}.from_str` reads a number from a `Str`")),
        Foreign::Empty { owner } => error.help(format!("start with the empty one: `{owner}.empty`")),
        Foreign::Text { value } => error.rewrite(
            "insert the value into a string",
            around("\"${", Piece::Interpolation(value), "}\""),
        ),
        Foreign::Bytes { value } => error.rewrite(
            "decode the bytes, which returns a `Result`",
            around("Str.from_utf8(", Piece::Source(value), ")"),
        ),
        Foreign::InterpolatedText { value } => error.rewrite(
            "remove the call, since an interpolation writes a value as text",
            around("${", Piece::Interpolation(value), "}"),
        ),
        Foreign::Open { path: Some(path) } => error.rewrite(
            "open it through the host",
            around("host.files.open!(", Piece::Source(path), ")"),
        ),
        Foreign::Open { path: None } => {
            error.note("`host.files.open!(\"a.txt\")` opens a file, where `host` is what `main!` receives")
        }
        Foreign::Input => {
            error.note("`host.stdin.read_line!()` reads a line of the input, where `host` is what `main!` receives")
        }
    }
}

fn uneven(name: &str) -> String {
    format!("this `|` binds `{name}` in only some alternatives")
}

/// Suggests `c.to_int()` for `Int.from_u8(c)`.
pub fn conversion_method(value: Span, method: &str) -> Rewrite {
    Rewrite {
        help: "convert it".to_owned(),
        code: vec![Piece::Receiver(value), Piece::Text(format!(".{method}()"))],
    }
}

/// Suggests `host.println!(…)` for `println!(…)`. `has_host` says whether
/// `host` is in scope.
pub fn host_effect(effect: &str, arguments: Span, has_host: bool) -> Rewrite {
    Rewrite {
        help: if has_host {
            "call it on the host".to_owned()
        } else {
            "add the parameter `host`, and call it on that".to_owned()
        },
        code: vec![
            Piece::Text(format!("host.{effect}")),
            Piece::Source(arguments),
        ],
    }
}

/// Suggests `x.f(y)` for `f(x, y)`. `rest` is the code after the first argument
/// and its comma, here `y)`.
pub fn method_call(receiver: Span, method: &str, rest: &str) -> Rewrite {
    Rewrite {
        help: "call it as a method".to_owned(),
        code: vec![
            Piece::Receiver(receiver),
            Piece::Text(format!(".{method}({rest}")),
        ],
    }
}
