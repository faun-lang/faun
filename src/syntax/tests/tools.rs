use faun_syntax::{ast::Item, parse, parse_file};

#[test]
fn keeps_comments_and_tokens_around_a_broken_line() {
    let source = "# café\r\nf(x) -> \"# string\" # first\r\ng(x) -> @\r\nh(x) -> x\r\n# last";
    let file = parse_file(source).unwrap();
    let comments: Vec<_> = file
        .comments()
        .map(|span| span.text(file.source()))
        .collect();
    assert_eq!(comments, ["# café", "# first", "# last"]);
    assert!(
        file.tokens()
            .iter()
            .any(|token| token.text(file.source()) == "h")
    );
    assert!(matches!(
        file.module.items[..],
        [Item::Clause(_), Item::Error(_), Item::Clause(_)]
    ));
    let errors = parse(source).unwrap_err();
    assert_eq!(file.errors.len(), 1);
    assert_eq!(file.errors[0].span, errors[0].span);
    assert_eq!(file.errors[0].message, errors[0].message);
}

#[test]
fn parses_without_loading_imports_or_resolving_names() {
    let source = "import missing {name}\nf(x) -> unknown(x)\n";
    let file = parse_file(source).unwrap();
    assert!(file.errors.is_empty());
    assert_eq!(file.module, parse(source).unwrap());
}
