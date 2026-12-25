//! Finds the name a misspelled one was probably meant to be.

use crate::ast::Span;
use faun_diagnostics::coverage::{Alone, ParameterName};

/// The candidate closest to `name`, or `None` if none is close enough to
/// suggest.
///
/// If several are equally close, the first in alphabetical order is chosen. The
/// order of a hash map then can't change a message.
pub fn closest<'a>(name: &str, candidates: impl IntoIterator<Item = &'a str>) -> Option<&'a str> {
    let written: Vec<char> = name.chars().collect();
    let lowered = name.to_lowercase();
    // A third of the name can differ, as in rustc. All one-letter names are one
    // edit apart, so at least one letter must stay the same.
    let limit = (written.len().max(3) / 3).min(written.len().saturating_sub(1));
    candidates
        .into_iter()
        .filter(|candidate| *candidate != name)
        .filter_map(|candidate| {
            if candidate.to_lowercase() == lowered {
                return Some((0, candidate));
            }
            let letters: Vec<char> = candidate.chars().collect();
            if letters.len().abs_diff(written.len()) > limit {
                return None;
            }
            let edits = edit_distance(&written, &letters);
            (edits <= limit).then_some((edits, candidate))
        })
        .min()
        .map(|(_, candidate)| candidate)
}

/// The Faun type to suggest for `name`, a type in other languages.
pub(crate) fn familiar_type(name: &str) -> Option<&'static str> {
    Some(match name {
        "String" | "Text" => "Str",
        "Integer" | "I8" | "I16" | "I32" | "I64" | "I128" | "Int8" | "Int16" | "Int32"
        | "Int64" | "BigInt" => "Int",
        "Natural" | "Uint" | "UInt" | "Usize" => "Nat",
        "Uint8" | "UInt8" | "Byte" | "Char" => "U8",
        "Uint16" | "UInt16" => "U16",
        "Uint32" | "UInt32" => "U32",
        "Uint64" | "UInt64" => "U64",
        "Boolean" => "Bool",
        "Float" | "Double" | "Float64" => "F64",
        "Float32" => "F32",
        "Array" | "Vec" | "Vector" => "List",
        "Option" | "Optional" | "Maybe" | "Either" => "Result",
        "Dict" | "Dictionary" | "HashMap" => "Map",
        "HashSet" => "Set",
        _ => return None,
    })
}

/// The Faun constructor to suggest for `name`, a constructor in other
/// languages.
pub(crate) fn familiar_constructor(name: &str) -> Option<&'static str> {
    Some(match name {
        "Err" | "Failure" | "Left" => "Error",
        "Some" | "Just" | "Success" | "Right" => "Ok",
        "Less" => "Lt",
        "Equal" => "Eq",
        "Greater" => "Gt",
        _ => return None,
    })
}

/// The method in `methods` to suggest for `name`, a method in other languages.
pub(crate) fn familiar<'a>(
    name: &str,
    methods: &(impl Iterator<Item = &'a str> + Clone),
) -> Option<&'a str> {
    let words = snake_case(name);
    let find = |wanted: &str| methods.clone().find(|method| *method == wanted);
    familiar_methods(&words)
        .iter()
        .find_map(|familiar| find(familiar))
        .or_else(|| find(&words).filter(|_| words != name))
}

/// Faun's names for a method that other languages call `name`, with the
/// likeliest first. Each type has only some of them.
#[expect(
    clippy::too_many_lines,
    reason = "one arm for each method that other languages have"
)]
fn familiar_methods(name: &str) -> &'static [&'static str] {
    match name {
        "len" | "length" => &["size"],
        "push" | "push_back" | "add" => &["append", "insert"],
        "cons" | "push_front" | "unshift" => &["prepend"],
        "extend" | "append" | "plus" => &["concat"],
        "put" | "set" => &["insert"],
        "delete" | "erase" => &["remove"],
        "filter" | "select" => &["keep_if"],
        "reject" => &["drop_if"],
        "reduce" | "foldl" | "fold_left" | "inject" => &["fold"],
        "foldr" => &["fold_right"],
        "take" => &["keep"],
        "skip" => &["drop"],
        "sublist" | "subarray" => &["slice"],
        "abs_diff" => &["distance"],
        "take_while" => &["keep_while"],
        "scan" => &["running_fold"],
        "chunks" | "chunked" | "chunks_exact" => &["blocks"],
        "concat_map" => &["flat_map"],
        "zip_with" => &["map2"],
        "some" => &["any"],
        "every" => &["all"],
        "maximum" => &["max"],
        "minimum" => &["min"],
        "skip_while" => &["drop_while"],
        "bind" | "and_then" | "then" => &["try_map", "flat_map"],
        "head" => &["first"],
        "enumerate" => &["with_index"],
        "sort_by" | "sorted_by" => &["sort_on"],
        "sorted" => &["sort"],
        "min_by" | "min_by_key" | "minimum_by" => &["min_on"],
        "max_by" | "max_by_key" | "maximum_by" => &["max_on"],
        "rotate" => &["rotate_left"],
        "has" | "includes" | "contains_key" | "has_key" | "elem" => &["contains"],
        "index_of" | "position" => &["find_index"],
        "foreach!" | "for_each!" | "foreach" | "for_each" | "each" => &["each!"],
        "strip" => &["trim"],
        "startswith" => &["starts_with"],
        "endswith" => &["ends_with"],
        "strip_prefix" | "removeprefix" => &["drop_prefix"],
        "strip_suffix" | "removesuffix" => &["drop_suffix"],
        "splitlines" => &["lines"],
        "split_whitespace" => &["words"],
        "nth" | "at" => &["get"],
        "unwrap" | "unwrap_or" | "with_default" | "get_or" => &["ok_or"],
        "is_err" => &["is_error"],
        "map_err" => &["map_error"],
        "items" | "entries" => &["to_list"],
        "new" | "create" | "init" | "make" => &["empty"],
        "parse" | "of_string" | "from_string" => &["from_str"],
        "bytes" | "encode" => &["to_utf8"],
        _ => familiar_effects(name),
    }
}

fn familiar_effects(name: &str) -> &'static [&'static str] {
    match name {
        "write!" | "puts!" | "echo!" => &["println!"],
        "argv" | "argv!" => &["args!"],
        "lines!" | "readlines!" => &["read_lines!"],
        "read_to_string!" | "text!" => &["read_text!"],
        _ => &[],
    }
}

/// Returns whether a word in the method name `name` matches the field, as in
/// `readFile!` and `files`.
pub(crate) fn mentions(name: &str, field: &str) -> bool {
    snake_case(name)
        .trim_end_matches('!')
        .split('_')
        .any(|word| word == field || field.strip_suffix('s') == Some(word))
}

/// Returns whether a method called `name` reads a whole file in other
/// languages.
pub(crate) fn reads_a_file(name: &str) -> bool {
    let name = snake_case(name);
    let mut words = name.trim_end_matches('!').split('_');
    words.any(|word| matches!(word, "read" | "load" | "contents" | "text" | "slurp"))
}

/// The purpose of a function or a value that other languages have.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Purpose {
    Null,
    Panic,
    Assert,
    Range,
    /// Reads a number of this type from text.
    Parse(&'static str),
    Text,
    Open,
    Input,
    /// `let x = 1`
    Bind,
    Await,
}

pub(crate) fn foreign_purpose(name: &str) -> Option<Purpose> {
    Some(match name {
        "null" | "nil" | "none" | "undefined" => Purpose::Null,
        "panic" | "raise" | "throw" | "abort" | "die" => Purpose::Panic,
        "assert" | "assert_eq" | "assert_equal" | "assertEquals" => Purpose::Assert,
        "range" => Purpose::Range,
        "int" | "atoi" | "parse_int" | "parseInt" => Purpose::Parse("Int"),
        "float" | "parse_float" | "parseFloat" => Purpose::Parse("F64"),
        "string" | "repr" => Purpose::Text,
        "open" | "read_file" | "readFile" => Purpose::Open,
        "input" | "gets" | "read_line" | "readline" => Purpose::Input,
        "let" | "var" | "val" | "const" => Purpose::Bind,
        "await" => Purpose::Await,
        _ if converts_to_text(name) => Purpose::Text,
        _ => return None,
    })
}

/// Describes the only parameter of a lambda, with a name to suggest for the
/// value that it matches.
pub(crate) fn lone_parameter(pattern: Span, body: Span, source: &str) -> Alone {
    let is_word = |letter: char| letter.is_ascii_alphanumeric() || letter == '_';
    let written = pattern.text(source).split_once(" is ");
    let name = match written {
        Some((name, _)) if name.chars().all(is_word) => ParameterName::Written(Span {
            start: pattern.start,
            end: pattern.start + u32::try_from(name.len()).expect("a source has u32 offsets"),
        }),
        _ => {
            let words =
                [pattern, body].map(|span| span.text(source).split(|letter| !is_word(letter)));
            let words: Vec<&str> = words.into_iter().flatten().collect();
            let mut names = ["x", "value", "argument"].into_iter();
            let Some(free) = names.find(|name| !words.contains(name)) else {
                return Alone::Parameters;
            };
            ParameterName::Free(free)
        }
    };
    Alone::Lambda {
        pattern,
        body,
        name,
    }
}

/// Returns whether other languages use `name` for converting a value to text.
pub(crate) fn converts_to_text(name: &str) -> bool {
    matches!(name, "to_str" | "to_string" | "toString" | "str")
}

/// The type, in lower case, that a conversion named `from_x`, `of_x` or
/// `round_of_x` converts from.
pub(crate) fn converted_type(name: &str) -> Option<&str> {
    ["round_of_", "of_", "from_"]
        .iter()
        .find_map(|form| name.strip_prefix(form))
}

/// The names that a conversion from the type `from` can have, with the exact
/// conversion first.
pub(crate) fn conversions(from: &str) -> impl Iterator<Item = String> {
    ["of_", "round_of_", "from_"]
        .into_iter()
        .map(move |form| format!("{form}{from}"))
}

/// Returns whether `name` is a function of a standard type that takes no value
/// of the type. Such a function is called as `List.range(3)`.
pub(crate) fn is_type_function(name: &str) -> bool {
    converted_type(name).is_some()
        || matches!(
            name,
            "with_seed"
                | "range"
                | "repeat"
                | "wrap"
                | "grouped"
                | "counted"
                | "hex"
                | "is_ascii"
                | "is_utf8"
        )
}

/// Converts a name such as `isEmpty` to `is_empty`, the form that Faun uses.
pub(crate) fn snake_case(name: &str) -> String {
    let mut words = String::with_capacity(name.len() + 2);
    for letter in name.chars() {
        if letter.is_ascii_uppercase() && !words.is_empty() {
            words.push('_');
        }
        words.push(letter.to_ascii_lowercase());
    }
    words
}

/// The restricted Damerau-Levenshtein distance. It counts a swap of two
/// neighbouring letters as one edit.
fn edit_distance(from: &[char], to: &[char]) -> usize {
    let mut before_previous = vec![0; to.len() + 1];
    let mut previous: Vec<usize> = (0..=to.len()).collect();
    for (row, &letter) in from.iter().enumerate() {
        let mut current = vec![row + 1; to.len() + 1];
        for (column, &other) in to.iter().enumerate() {
            let substituted = previous[column] + usize::from(letter != other);
            let removed = previous[column + 1] + 1;
            let inserted = current[column] + 1;
            let mut edits = substituted.min(removed).min(inserted);
            if row > 0 && column > 0 && letter == to[column - 1] && other == from[row - 1] {
                edits = edits.min(before_previous[column - 1] + 1);
            }
            current[column + 1] = edits;
        }
        before_previous = std::mem::replace(&mut previous, current);
    }
    previous[to.len()]
}

#[cfg(test)]
mod tests {
    use super::closest;

    #[test]
    fn suggests_only_close_names() {
        for (name, candidates, expected) in [
            (
                "display_nam",
                &["display_name", "name"][..],
                Some("display_name"),
            ),
            ("nmae", &["age", "name"], Some("name")),
            ("color", &["Color"], Some("Color")),
            ("println", &["print!", "println!"], Some("println!")),
            ("café", &["cafe"], Some("cafe")),
            ("x", &["y", "X"], Some("X")),
            ("x", &["y", "xs"], None),
            ("cat", &["dog"], None),
            ("length", &["width"], None),
            ("name", &["name"], None),
            ("", &["a"], None),
        ] {
            assert_eq!(
                closest(name, candidates.iter().copied()),
                expected,
                "{name}"
            );
        }
    }

    #[test]
    fn breaks_ties_alphabetically() {
        assert_eq!(closest("bat", ["cat", "bar"]), Some("bar"));
        assert_eq!(closest("bat", ["bar", "cat"]), Some("bar"));
    }
}
