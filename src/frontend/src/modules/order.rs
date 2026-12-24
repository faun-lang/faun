//! A definition is written in one place: its signature, then its clauses,
//! with nothing between them but comments.

use rustc_hash::FxHashMap as HashMap;

use super::{Diagnostic, LoadError, Name, Source, Span};

/// A line of a module or of a type's block.
#[derive(Clone, Copy)]
pub(super) enum Line {
    Signature(Name),
    /// A value's definition is one too.
    Clause(Name),
    /// The `expect` keyword.
    Expect(Span),
    Other,
}

/// What came before a clause of the same name.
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

/// The error for a clause of `name` with the lines `between` it and `before`,
/// the part of the definition above it.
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
