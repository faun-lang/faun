//! Package checks shared by applications, libraries and generated test runners.

use std::path::Path;

use faun_diagnostics::PassErrors;
use faun_diagnostics::warnings::Warning;

use crate::context::Context;
use crate::coverage::{CertainTest, Declared};
use crate::host::Main;
use crate::library::{LoadedWithLibrary, Types};
use crate::packages::Packages;
use crate::platform::DebugMode;
use crate::{Diagnostic, Platform, ResolvedProgram, WithWarnings};
use crate::{
    check, circular_values, coverage, declarations, derive, hir, host, pointless, typed,
    unused_definitions,
};

/// Typed definitions and the source and symbol tables needed to inspect them.
#[derive(Clone, Debug)]
pub struct CheckedProgram {
    pub program: typed::Program,
    pub context: Context,
    pub main: Option<Main>,
}

impl CheckedProgram {
    /// Collect analysis warnings now. Later lowering returns only new warnings.
    pub fn take_warnings(&mut self) -> Vec<Diagnostic> {
        self.context.take_warnings()
    }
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
    let resolved = resolve_package(source, platform, packages)?;
    let mut output = check_resolved(resolved)?;
    let warnings = output.take_warnings();
    Ok(WithWarnings { output, warnings })
}

/// A package ready for type checking, with its standard library already loaded.
#[derive(Debug)]
pub struct ResolvedPackage {
    pub(crate) program: hir::Program,
    pub(crate) context: Context,
    pub(crate) main: Option<Main>,
    types: Types,
}

impl ResolvedPackage {
    /// Resolved definitions before type inference.
    #[must_use]
    pub const fn program(&self) -> &hir::Program {
        &self.program
    }

    /// Source locations and names used by the resolved definitions.
    #[must_use]
    pub const fn context(&self) -> &Context {
        &self.context
    }
}

/// Load the package and resolve names. Continue with [`check_resolved`].
///
/// # Errors
/// Reports loading, entry point and resolution errors.
pub fn resolve_package(
    source: &Path,
    platform: &Platform,
    packages: Packages,
) -> Result<ResolvedPackage, Diagnostic> {
    let loaded = crate::library::load_package(source, platform.name(), packages)?;
    resolve_loaded(loaded, platform.debug())
}

pub(crate) fn resolve_loaded(
    package: LoadedWithLibrary,
    debug: DebugMode,
) -> Result<ResolvedPackage, Diagnostic> {
    let LoadedWithLibrary {
        loaded,
        names,
        types,
    } = package;
    let main = Main::find_in(&loaded)?;
    let entrances = unused_definitions::Entrances::of(&loaded);
    let ResolvedProgram {
        program,
        mut context,
    } = crate::resolve_after(loaded, names, debug, None)?;
    unused_definitions::warn(&program, &entrances, &mut context);
    let program = host::sign_main(program, &context, main.as_ref());
    Ok(ResolvedPackage {
        program,
        context,
        main,
        types,
    })
}

/// Infer types and check pattern coverage without reading files again.
/// Warnings stay with the program until [`CheckedProgram::take_warnings`]
/// or [`crate::lower_checked`].
///
/// # Errors
/// Reports type and pattern coverage errors.
pub fn check_resolved(resolved: ResolvedPackage) -> Result<CheckedProgram, Diagnostic> {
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
    cx.report(circular_values::check(&declarations, &cx.symbols))?;
    let derived = derive::requested(declarations, cx)?;
    let Types {
        environment,
        mut typed,
    } = types;
    let inferred = check::type_check_after(derived, cx, environment, &typed.data)?;
    let from = typed.functions.len();
    typed.extend(inferred.program);
    let declared = Declared {
        data: &typed.data,
        environment: &inferred.environment,
        visible_constructors: &inferred.visible_constructors,
    };
    let certain = cx.report(coverage::check(&typed.functions[from..], &declared, cx))?;
    for CertainTest { at, instead } in certain {
        cx.warnings.add(at, Warning::CertainTest { instead });
    }
    let discarded = std::mem::take(&mut cx.discarded);
    cx.report(PassErrors::from(discarded).finish())?;
    pointless::warn(&typed.functions[from..], cx);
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
    fn resumes_from_resolved_sources_and_reports_warnings_once() {
        let files = Scratch::new("stages");
        let entry = files.write(
            "main.fn",
            "identity(x) -> x\nmain!(host) -> host.exit!(0)\n",
        );
        let platform = crate::test_platform();
        let resolved = resolve_package(&entry, &platform, Packages::default()).unwrap();
        assert!(!resolved.program().modules.is_empty());
        files.write("main.fn", "this is no longer valid Faun");
        let mut checked = check_resolved(resolved).unwrap();
        let warnings = checked.take_warnings();
        assert!(warnings.iter().any(|w| w.message.contains("identity")));
        let lowered = crate::lower_checked(checked, &platform).unwrap();
        assert!(matches!(lowered.output, crate::Package::Application(_)));
        assert!(lowered.warnings.is_empty());
    }

    /// A search that split every column would not end.
    #[test]
    fn covers_many_columns_whose_rows_each_test_one() {
        const COLUMNS: usize = 40;
        let row = |tested: Option<usize>| {
            let patterns: Vec<_> = (0..COLUMNS)
                .map(|column| match tested {
                    Some(tested) if tested == column => "True",
                    Some(_) => "_",
                    None => "False",
                })
                .collect();
            format!("any({}) -> 1\n", patterns.join(", "))
        };
        let rows: String = (0..COLUMNS).map(Some).chain([None]).map(row).collect();
        let types = ["Bool"; COLUMNS].join(", ");
        let files = Scratch::new("columns");
        let entry = files.write("lib.fn", &format!("any : ({types}) -> Nat\n{rows}"));
        analyze_package(&entry, &crate::test_platform(), Packages::default()).unwrap();
    }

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
            "import faun.host {InputFile}

close_twice! : InputFile => Nat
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
        assert!(error.to_string().contains("already closed"), "{error}");
    }
}
