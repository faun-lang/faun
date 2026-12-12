//! Package checks shared by applications, libraries and generated test runners.

use std::path::Path;

use crate::context::Context;
use crate::host::Main;
use crate::library::{LoadedWithLibrary, Types};
use crate::packages::Packages;
use crate::platform::DebugMode;
use crate::{Diagnostic, Platform, ResolvedProgram, WithWarnings};
use crate::{
    check, declarations, derive, exhaustive, hir, host, test_uses, typed, unused_definitions,
};

/// Typed definitions and the source and symbol tables needed to inspect them.
#[derive(Debug)]
pub struct CheckedProgram {
    pub program: typed::Program,
    pub context: Context,
    pub main: Option<Main>,
}

/// Check the entire package through pattern coverage, including unused functions.
/// Warnings that depend on specialization are only available from [`crate::check_package_using`].
///
/// # Errors
/// Reports loading, resolution, type and pattern coverage errors.
pub fn analyze_package(
    source: &Path,
    platform: &Platform,
    packages: Packages,
) -> Result<WithWarnings<CheckedProgram>, Diagnostic> {
    let loaded = crate::load_package(source, platform, packages)?;
    let resolved = resolve_package(loaded, platform.debug())?;
    let mut output = check_package(resolved)?;
    let warnings = output.context.take_warnings();
    Ok(WithWarnings { output, warnings })
}

pub(crate) struct ResolvedPackage {
    pub(crate) program: hir::Program,
    pub(crate) context: Context,
    pub(crate) main: Option<Main>,
    types: Types,
}

pub(crate) fn resolve_package(
    package: LoadedWithLibrary,
    debug: DebugMode,
) -> Result<ResolvedPackage, Diagnostic> {
    let LoadedWithLibrary {
        loaded,
        names,
        types,
    } = package;
    let main = Main::find_in(&loaded)?;
    let facts = test_uses::Facts::of(&loaded);
    let entrances = unused_definitions::Entrances::of(&loaded);
    let ResolvedProgram {
        program,
        mut context,
    } = crate::resolve_after(loaded, names, debug)?;
    test_uses::check(&program, &context, &facts)?;
    unused_definitions::warn(&program, &entrances, &mut context);
    let program = host::sign_main(program, &context, main.as_ref());
    Ok(ResolvedPackage {
        program,
        context,
        main,
        types,
    })
}

pub(crate) fn check_package(resolved: ResolvedPackage) -> Result<CheckedProgram, Diagnostic> {
    let ResolvedPackage {
        program,
        mut context,
        main,
        types,
    } = resolved;
    let checked = check_program(program, &mut context, types)?;
    Ok(CheckedProgram {
        program: checked.typed,
        context,
        main,
    })
}

/// Checks types and pattern coverage.
///
/// # Errors
/// Reports type errors and non-exhaustive clauses.
pub fn checked(program: hir::Program, cx: &mut Context) -> Result<typed::Program, Diagnostic> {
    Ok(check_program(program, cx, Types::default())?.typed)
}

pub(crate) fn check_program(
    program: hir::Program,
    cx: &mut Context,
    types: Types,
) -> Result<Types, Diagnostic> {
    let declarations = declarations::normalize(program);
    let derived = derive::requested(declarations, cx)?;
    let Types {
        environment,
        mut typed,
    } = types;
    let inferred = check::type_check_after(derived, cx, environment, &typed.data)?;
    let from = typed.functions.len();
    typed.extend(inferred.program);
    let coverage = exhaustive::check(&typed, from, &inferred.visible_constructors, cx);
    cx.report(coverage)?;
    Ok(Types {
        environment: inferred.environment,
        typed,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::scratch::Scratch;

    #[test]
    fn inference_recovers_for_independent_definitions() {
        let files = Scratch::new("recover");
        let entry = files.write(
            "lib.fn",
            "broken(x) -> x + True
dependent(x) -> broken(x)
first : Nat -> Bool
first(x) -> x
second : Bool -> Nat
second(x) -> x
",
        );
        let error =
            analyze_package(&entry, &crate::test_platform(), Packages::default()).unwrap_err();
        assert!(error.message.contains("no method `add`"));
        let [first, second] = &*error.also else {
            panic!("expected only the two independent errors after the first: {error}");
        };
        assert!(first.to_string().contains("expected `Bool`, found `Nat`"));
        assert!(second.to_string().contains("expected `Nat`, found `Bool`"));
    }

    #[test]
    fn analysis_keeps_unused_generic_definitions_and_their_warnings() {
        let files = Scratch::new("analyze");
        let entry = files.write(
            "main.fn",
            "identity(x) -> x\nmain!(host) -> host.exit!(0)\n",
        );
        let result = analyze_package(&entry, &crate::test_platform(), Packages::default()).unwrap();
        let checked = result.output;
        let main = checked.main.unwrap();
        let identity = checked
            .program
            .functions
            .iter()
            .find(|function| {
                function.module == main.module
                    && checked
                        .context
                        .symbols
                        .text(function.name)
                        .ends_with("identity")
            })
            .unwrap();
        assert_eq!(identity.scheme.variables.len(), 1);
        assert!(
            result
                .warnings
                .iter()
                .any(|warning| warning.to_string().contains("identity"))
        );
    }

    #[test]
    fn analysis_checks_pattern_coverage_without_an_entry_point() {
        let files = Scratch::new("coverage");
        let entry = files.write("lib.fn", "first : List(a) -> a\nfirst([x, *rest]) -> x\n");
        let error =
            analyze_package(&entry, &crate::test_platform(), Packages::default()).unwrap_err();
        assert!(
            error.to_string().contains("does not handle every list"),
            "{error}"
        );
    }

    #[test]
    fn a_library_still_checks_resources_after_analysis() {
        let files = Scratch::new("resources");
        let entry = files.write(
            "lib.fn",
            "import std.host {File}

close_twice! : File => Nat
close_twice!(file) -> (
  x = file.close!()
  y = file.close!()
  0
)
",
        );
        let platform = crate::test_platform();
        let analyzed = analyze_package(&entry, &platform, Packages::default()).unwrap();
        assert!(analyzed.output.main.is_none());
        let error = crate::check_package(&entry, &platform).unwrap_err();
        assert!(error.to_string().contains("already consumed"), "{error}");
    }
}
