//! Parses a Faun file.
//!
//! [`lex`] splits it into tokens, and [`parse`] makes a [`Module`] of them,
//! whose [`Tree`](ast::Tree) is what the file says: the argument `.size()`
//! isn't changed to `|x| x.size()`, and no name is looked up. The frontend does
//! both. [`parse_file`] also returns the tokens and comments, for tools, and
//! works for a file with errors.

/// Defines an enum with a constant `ALL` of its variants, which tests use.
macro_rules! listed {
    (
        $(#[$meta:meta])*
        $visibility:vis enum $name:ident {
            $($(#[$doc:meta])* $variant:ident,)+
        }
    ) => {
        $(#[$meta])*
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        $visibility enum $name {
            $($(#[$doc])* $variant,)+
        }

        #[cfg(test)]
        impl $name {
            pub(crate) const ALL: &[Self] = &[$(Self::$variant,)+];
        }
    };
}

pub mod ast;
mod block_line;
mod code;
mod discarded;
mod error;
pub mod examples;
mod grammar;
pub use grammar::operators::have_no_order;
pub use grammar::{ExpressionParser, Infix, expression, module_header};
pub mod highlight;
mod joints;
pub mod lex;
mod lines;
pub mod literal;
mod mistakes;
mod patterns;
mod placement;
mod reordered;
mod token;
pub mod ungrouped;
mod unpaired;
pub mod visit;

#[cfg(test)]
mod tests;

#[cfg(test)]
mod ebnf;

/// The message of a test that fails because the grammar changed.
#[cfg(test)]
const INVARIANT: &str = "this changes a grammar invariant: \
    update the README section and this number on purpose";

pub use ast::{Module, Span};
pub use error::{ErrorDetails, LateCheck, SyntaxError};
pub use grammar::DEEPEST;

/// The number of syntax errors at which parsing stops.
pub use faun_diagnostics::ERRORS_SHOWN;
use faun_diagnostics::syntax::tokens::source_too_large;

/// Parses a file.
///
/// # Errors
///
/// Returns the errors [`parse_lenient`] finds, if it finds any.
pub fn parse(source: &str) -> Result<Module, Vec<SyntaxError>> {
    parse_with_tokens(source).map(|(module, _)| module)
}

/// Parses a file and returns the tokens that describe the same source spans.
///
/// # Errors
///
/// Returns the same syntax errors as [`parse`].
pub fn parse_with_tokens(source: &str) -> Result<(Module, Vec<lex::Token>), Vec<SyntaxError>> {
    checked(parse_file(source))
}

fn checked(
    file: Result<ParsedFile<'_>, lex::SourceTooLarge>,
) -> Result<(Module, Vec<lex::Token>), Vec<SyntaxError>> {
    match file {
        Ok(file) if file.errors.is_empty() && file.discarded.is_empty() => {
            Ok((file.module, file.tokens))
        }
        file => Err(recovered(file).1),
    }
}

/// Parses a file that can have errors.
///
/// A line that can't be parsed becomes an [`ast::Item::Error`], but
/// `f(x) -> "\q"` stays a clause. Returns up to [`ERRORS_SHOWN`] errors.
#[must_use]
pub fn parse_lenient(source: &str) -> (Module, Vec<SyntaxError>) {
    recovered(parse_file(source))
}

/// Parses a file whose names are then resolved.
///
/// The errors beside the module are about lines such as `f(x)` whose value
/// isn't used. Show them only if there are no others, as a wrong name often
/// causes them.
///
/// # Errors
///
/// Returns every other syntax error.
pub fn parse_to_resolve(source: &str) -> Result<(Module, Vec<SyntaxError>), Vec<SyntaxError>> {
    match parse_file(source) {
        Ok(file) if file.errors.is_empty() => Ok((file.module, file.discarded)),
        file => Err(recovered(file).1),
    }
}

fn recovered(file: Result<ParsedFile<'_>, lex::SourceTooLarge>) -> (Module, Vec<SyntaxError>) {
    match file {
        Ok(mut file) => {
            if file.errors.is_empty() {
                file.errors.extend(file.discarded.into_iter().next());
            }
            (file.module, file.errors)
        }
        Err(lex::SourceTooLarge) => (
            Module::default(),
            vec![SyntaxError::new(Span::default(), source_too_large())],
        ),
    }
}

/// A parsed file with its text, tokens and comments.
#[derive(Debug)]
pub struct ParsedFile<'a> {
    source: &'a str,
    tokens: Vec<lex::Token>,
    pub module: Module,
    pub errors: Vec<SyntaxError>,
    /// The errors of lines such as `f(x)` whose value isn't used. Read them
    /// only if `errors` is empty.
    pub discarded: Vec<SyntaxError>,
}

impl<'a> ParsedFile<'a> {
    #[must_use]
    pub const fn source(&self) -> &'a str {
        self.source
    }

    #[must_use]
    pub fn tokens(&self) -> &[lex::Token] {
        &self.tokens
    }

    pub fn comments(&self) -> impl Iterator<Item = Span> + '_ {
        lex::comments(self.source, &self.tokens)
    }
}

/// Parses a file and keeps its tokens. Its syntax errors are in the result.
///
/// # Errors
///
/// Returns an error only if the file is too large for a [`Span`].
pub fn parse_file(source: &str) -> Result<ParsedFile<'_>, lex::SourceTooLarge> {
    let tokens = lex::lex(source)?;
    Ok(parsed(source, tokens))
}

/// Parses a file from the unmodified tokens returned by [`lex::lex`] for this source.
///
/// # Errors
///
/// Returns the same syntax errors as [`parse`].
///
/// # Panics
///
/// Can panic if the tokens do not belong to this source.
pub fn parse_tokens(
    source: &str,
    tokens: Vec<lex::Token>,
) -> Result<(Module, Vec<lex::Token>), Vec<SyntaxError>> {
    checked(Ok(parsed(source, tokens)))
}

/// Parses the tokens of a few definitions, followed by [`lex::Kind::Eof`]. This
/// takes no longer in a larger file, because it leaves out the check of the
/// comments that [`validate_tokens`] does.
///
/// # Panics
///
/// Can panic if the tokens do not belong to this source.
#[must_use]
pub fn parse_part(source: &str, tokens: &[lex::Token]) -> Option<Module> {
    let file = grammar::parse(tokens, source);
    let module = file.module;
    let valid = file.errors.is_empty()
        && file.first_item_error.is_none()
        && placement::validate(&module.items, &module.tree, source, &mut Vec::new()).is_ok()
        && literal::validate(tokens, source).is_ok();
    valid.then_some(module)
}

/// Visits top-level definitions in source order, reusing the tree between batches.
/// The tokens must be the unmodified result of [`lex::lex`] for this source.
/// Discard any results of `visit` on error.
///
/// # Errors
///
/// Returns the same syntax errors as [`parse`].
///
/// # Panics
///
/// Can panic if the tokens do not belong to this source.
pub fn parse_batches(
    source: &str,
    tokens: &[lex::Token],
    visit: impl FnMut(&Module),
) -> Result<(), Vec<SyntaxError>> {
    if try_batches(source, tokens, std::iter::empty(), visit) {
        return Ok(());
    }
    // Recovery and discarded-value diagnostics need the full tree.
    Err(parse_tokens(source, tokens.to_vec())
        .expect_err("the full parser must report a failed syntax check"))
}

/// Read items outside the supplied ranges. Discard the batches on failure
/// and retry with the full parser if a range might split a definition.
///
/// # Panics
/// Can panic if the tokens or ranges do not belong to this source.
pub fn try_batches(
    source: &str,
    tokens: &[lex::Token],
    checked: impl Iterator<Item = std::ops::Range<usize>>,
    mut visit: impl FnMut(&Module),
) -> bool {
    let mut valid = true;
    let mut batch = |m: &Module| {
        let mut unused = Vec::new();
        valid = valid
            && placement::validate(&m.items, &m.tree, source, &mut unused).is_ok()
            && unused.is_empty();
        if valid {
            visit(m);
        }
    };
    let file = grammar::parse_batches(tokens, source, 2048, checked, &mut batch);
    if !file.errors.is_empty() || file.first_item_error.is_some() {
        return false;
    }
    batch(&file.module);
    valid && validate_tokens(tokens, source).is_ok()
}

fn parsed(source: &str, tokens: Vec<lex::Token>) -> ParsedFile<'_> {
    let file = grammar::parse(&tokens, source);
    let grammar::File {
        module,
        first_item_error,
        mut errors,
        joints,
    } = file;
    let mut unused = Vec::new();
    // The other checks need every line to have been parsed.
    if errors.is_empty() {
        errors.extend(
            first_item_error
                .or_else(|| validate_module(&module, &tokens, source, &mut unused).err()),
        );
    } else {
        unpaired::correct(&mut errors, &tokens, source);
    }
    let mut discarded = Vec::new();
    if errors.is_empty() {
        unused.sort_by_key(|&value| module.tree[value].span);
        for value in unused {
            let discard = discarded::discarded(&module.tree, value, source);
            let mistake = joints.explain_discarded(&discard.error, &tokens, source);
            if mistake.is_some() || discard.is_certain {
                errors.push(mistake.unwrap_or(discard.error));
                break;
            }
            discarded.push(discard.error);
        }
    }
    ParsedFile {
        source,
        tokens,
        module,
        errors,
        discarded,
    }
}

fn validate_module(
    module: &Module,
    tokens: &[lex::Token],
    source: &str,
    unused: &mut Vec<ast::ExprId>,
) -> Result<(), SyntaxError> {
    placement::validate(&module.items, &module.tree, source, unused)?;
    validate_tokens(tokens, source)
}

/// Check literal values and directional controls after reading the grammar.
///
/// # Errors
/// Returns the first error in a literal or a comment.
///
/// # Panics
/// Can panic if the tokens do not belong to this source.
pub fn validate_tokens(tokens: &[lex::Token], source: &str) -> Result<(), SyntaxError> {
    reordered::validate(tokens, source)?;
    literal::validate(tokens, source)
}
