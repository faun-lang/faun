//! Checks that each definition is in one place. Its signature comes first, then
//! its clauses, and only comments may be between them.

use rustc_hash::FxHashMap as HashMap;

use super::{Diagnostic, LoadError, Name, Source, Span};

/// A line of a module or of a type's block.
#[derive(Clone, Copy)]
pub(super) enum Line {
    Signature(Name),
    /// A clause, or the definition of a value.
    Clause(Name),
    /// The `expect` keyword.
    Expect(Span),
    Other,
}

/// The latest line of a definition, and its first clause.
struct Earlier {
    at: usize,
    line: Line,
    first_clause: Option<Name>,
}

pub(super) fn reject_apart(
    lines: impl Iterator<Item = Line>,
    file: &Source,
) -> Result<(), Diagnostic> {
    let lines: Vec<Line> = lines.collect();
    let mut definitions: HashMap<&str, Earlier> = HashMap::default();
    for (at, &line) in lines.iter().enumerate() {
        let (Line::Signature(name) | Line::Clause(name)) = line else {
            continue;
        };
        let text = name.text(file.text());
        let first_clause = matches!(line, Line::Clause(_)).then_some(name);
        let Some(earlier) = definitions.get_mut(text) else {
            definitions.insert(
                text,
                Earlier {
                    at,
                    line,
                    first_clause,
                },
            );
            continue;
        };
        if let (Line::Signature(_), Some(clause)) = (line, earlier.first_clause) {
            let error = LoadError::SignatureBelow {
                name: text.to_owned(),
                definition: clause.0,
            };
            return Err(error.at(file, name.0));
        }
        if earlier.at + 1 != at {
            return Err(apart(&lines[earlier.at + 1..at], earlier.line, name, file));
        }
        earlier.at = at;
        earlier.line = line;
        earlier.first_clause = earlier.first_clause.or(first_clause);
    }
    Ok(())
}

/// Returns the error for a clause of `name` that is apart from the rest of its
/// definition. `before` is the line above it in the definition, and `between`
/// has the lines that separate the two.
fn apart(between: &[Line], before: Line, name: Name, file: &Source) -> Diagnostic {
    let text = name.text(file.text()).to_owned();
    if let [Line::Expect(expect), ..] = *between
        && between.iter().all(|line| matches!(line, Line::Expect(_)))
    {
        return LoadError::ExpectInDefinition { name: text }.at(file, expect);
    }
    match before {
        Line::Signature(signature) => LoadError::SignatureApart {
            name: text,
            definition: name.0,
        }
        .at(file, signature.0),
        Line::Clause(clause) => LoadError::ClausesApart {
            name: text,
            before: clause.0,
        }
        .at(file, name.0),
        Line::Expect(_) | Line::Other => unreachable!("only a definition has a name"),
    }
}
