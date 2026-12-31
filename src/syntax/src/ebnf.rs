//! Checks the grammar in `grammar.ebnf` against the parser.
//!
//! The rules must be LL(1): at every choice, the next token selects the one
//! branch. A recognizer built from them looks only at the next token. It must
//! accept what the parser accepts, for every program in the repository and
//! for programs written to probe each rule. This keeps the file and the
//! parser from drifting apart unnoticed.

use super::INVARIANT;
use super::error::LateCheck;
use super::lex::{self, Kind, Token};
use std::collections::HashMap;
use std::path::Path;

const GRAMMAR: &str = include_str!("grammar.ebnf");

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Kinds(u128);

impl Kinds {
    fn one(terminal: usize) -> Self {
        let at = u32::try_from(terminal).expect("a terminal's number fits");
        Self(
            1_u128
                .checked_shl(at)
                .expect("the grammar has under 128 terminals"),
        )
    }

    const fn with(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    fn has(self, terminal: Option<usize>) -> bool {
        terminal.is_some_and(|terminal| self.intersects(Self::one(terminal)))
    }

    const fn intersects(self, other: Self) -> bool {
        self.0 & other.0 != 0
    }
}

#[derive(Debug)]
enum Node {
    Sequence(Vec<Self>),
    Choice(Vec<Self>),
    Optional(Box<Self>),
    Repeated(Box<Self>),
    /// Indexes [`Grammar::terminals`].
    Token(usize),
    Rule(usize),
}

struct Grammar {
    names: Vec<String>,
    terminals: Vec<Kind>,
    rules: Vec<Node>,
    nullable: Vec<bool>,
    first: Vec<Kinds>,
    follow: Vec<Kinds>,
}

#[expect(
    clippy::too_many_lines,
    reason = "one arm for each terminal the grammar spells"
)]
fn terminal(spelling: &str) -> Kind {
    match spelling {
        "EOF" => Kind::Eof,
        "NAME" => Kind::Ident,
        "EFFECT" => Kind::EffectIdent,
        "TYPE" => Kind::TypeIdent,
        "NUMBER" => Kind::Number,
        "DECIMAL" => Kind::Decimal,
        "CHAR" => Kind::Char,
        "STR_START" => Kind::StrStart,
        "STR_TEXT" => Kind::StrText,
        "STR_END" => Kind::StrEnd,
        "INTERPOLATION_START" => Kind::InterpolationStart,
        "INTERPOLATION_END" => Kind::InterpolationEnd,
        "CALL_PAREN" => Kind::CallParen,
        "\"_\"" => Kind::Wild,
        "\"package\"" => Kind::KwPackage,
        "\"import\"" => Kind::KwImport,
        "\"export\"" => Kind::KwExport,
        "\"expect\"" => Kind::KwExpect,
        "\"where\"" => Kind::KwWhere,
        "\"if\"" => Kind::KwIf,
        "\"then\"" => Kind::KwThen,
        "\"else\"" => Kind::KwElse,
        "\"is\"" => Kind::KwIs,
        "\"return\"" => Kind::KwReturn,
        "\"(\"" => Kind::LParen,
        "\")\"" => Kind::RParen,
        "\"[\"" => Kind::LBracket,
        "\"]\"" => Kind::RBracket,
        "\"{\"" => Kind::LBrace,
        "\"}\"" => Kind::RBrace,
        "\".\"" => Kind::Dot,
        "\":\"" => Kind::Colon,
        "\"->\"" => Kind::Arrow,
        "\"=>\"" => Kind::FatArrow,
        "\"=\"" => Kind::Eq,
        "\"?\"" => Kind::Question,
        "\"!\"" => Kind::Bang,
        "\"|\"" => Kind::Bar,
        "\"^\"" => Kind::Caret,
        "\"&\"" => Kind::Amp,
        "\"==\"" => Kind::EqEq,
        "\"!=\"" => Kind::Ne,
        "\"<\"" => Kind::Lt,
        "\"<=\"" => Kind::Le,
        "\">\"" => Kind::Gt,
        "\">=\"" => Kind::Ge,
        "\"<<\"" => Kind::Shl,
        "\">>\"" => Kind::Shr,
        "\"+\"" => Kind::Plus,
        "\"-\"" => Kind::Minus,
        "\"/\"" => Kind::Slash,
        "\"%\"" => Kind::Percent,
        "\"*\"" => Kind::Star,
        "\",\"" => Kind::Comma,
        other => panic!("grammar.ebnf names no token kind `{other}`"),
    }
}

fn words(text: &str) -> Vec<&str> {
    let mut words = Vec::new();
    let mut rest = text;
    loop {
        rest = rest.trim_start();
        if let Some(after) = rest.strip_prefix("(*") {
            let end = after.find("*)").expect("a comment closes");
            rest = &after[end + 2..];
            continue;
        }
        let Some(first) = rest.chars().next() else {
            return words;
        };
        let length = if first == '"' {
            rest[1..].find('"').expect("a terminal closes") + 2
        } else if first.is_ascii_alphabetic() {
            rest.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '-'))
                .unwrap_or(rest.len())
        } else {
            1
        };
        words.push(&rest[..length]);
        rest = &rest[length..];
    }
}

impl Grammar {
    fn read(text: &str) -> Self {
        let words = words(text);
        let mut names: Vec<String> = Vec::new();
        for (at, word) in words.iter().enumerate() {
            if words.get(at + 1) == Some(&"=") && word.starts_with(|c: char| c.is_ascii_lowercase())
            {
                names.push((*word).to_owned());
            }
        }
        let index: HashMap<&str, usize> = names
            .iter()
            .enumerate()
            .map(|(at, name)| (name.as_str(), at))
            .collect();
        let mut reader = Reader {
            words: &words,
            at: 0,
            index: &index,
            terminals: Vec::new(),
        };
        let mut rules = Vec::new();
        while reader.at < words.len() {
            reader.next();
            assert_eq!(reader.next(), "=", "a rule is `name = ...`");
            rules.push(reader.choice());
            assert_eq!(reader.next(), ";", "a rule ends with `;`");
        }
        let mut grammar = Self {
            terminals: reader.terminals,
            nullable: vec![false; rules.len()],
            first: vec![Kinds::default(); rules.len()],
            follow: vec![Kinds::default(); rules.len()],
            names,
            rules,
        };
        grammar.solve();
        grammar
    }

    /// Computes the nullable, first and follow sets as least fixed points.
    fn solve(&mut self) {
        let mut changed = true;
        while changed {
            changed = false;
            for rule in 0..self.rules.len() {
                let nullable = self.nullable(&self.rules[rule]);
                let first = self.first(&self.rules[rule]);
                changed |= nullable != self.nullable[rule] || first != self.first[rule];
                self.nullable[rule] = nullable;
                self.first[rule] = first;
            }
        }
        let mut changed = true;
        while changed {
            let before = self.follow.clone();
            for (body, &after) in self.rules.iter().zip(&before) {
                let mut follow = std::mem::take(&mut self.follow);
                self.visit(body, after, &mut |node, after| {
                    if let Node::Rule(inner) = node {
                        follow[*inner] = follow[*inner].with(after);
                    }
                });
                self.follow = follow;
            }
            changed = self.follow != before;
        }
    }

    fn nullable(&self, node: &Node) -> bool {
        match node {
            Node::Sequence(items) => items.iter().all(|item| self.nullable(item)),
            Node::Choice(branches) => branches.iter().any(|branch| self.nullable(branch)),
            Node::Optional(_) | Node::Repeated(_) => true,
            Node::Token(_) => false,
            Node::Rule(rule) => self.nullable[*rule],
        }
    }

    fn first(&self, node: &Node) -> Kinds {
        match node {
            Node::Sequence(items) => {
                let mut first = Kinds::default();
                for item in items {
                    first = first.with(self.first(item));
                    if !self.nullable(item) {
                        break;
                    }
                }
                first
            }
            Node::Choice(branches) => branches.iter().fold(Kinds::default(), |first, branch| {
                first.with(self.first(branch))
            }),
            Node::Optional(inner) | Node::Repeated(inner) => self.first(inner),
            Node::Token(terminal) => Kinds::one(*terminal),
            Node::Rule(rule) => self.first[*rule],
        }
    }

    /// The caller passes as `after` what may follow `node`.
    fn visit(&self, node: &Node, after: Kinds, seen: &mut impl FnMut(&Node, Kinds)) {
        seen(node, after);
        match node {
            Node::Sequence(items) => {
                let mut follow = after;
                for item in items.iter().rev() {
                    self.visit(item, follow, seen);
                    follow = if self.nullable(item) {
                        follow.with(self.first(item))
                    } else {
                        self.first(item)
                    };
                }
            }
            Node::Choice(branches) => {
                for branch in branches {
                    self.visit(branch, after, seen);
                }
            }
            Node::Optional(inner) => self.visit(inner, after, seen),
            Node::Repeated(inner) => self.visit(inner, after.with(self.first(inner)), seen),
            Node::Token(_) | Node::Rule(_) => {}
        }
    }

    fn conflicts(&self) -> Vec<String> {
        let mut conflicts = Vec::new();
        for (rule, body) in self.rules.iter().enumerate() {
            let name = &self.names[rule];
            self.visit(body, self.follow[rule], &mut |node, after| match node {
                Node::Choice(branches) => {
                    let mut seen = Kinds::default();
                    for branch in branches {
                        let first = self.first(branch);
                        if first.intersects(seen) {
                            conflicts.push(format!("`{name}`: two branches begin alike"));
                        }
                        seen = seen.with(first);
                    }
                    let empty = branches
                        .iter()
                        .filter(|branch| self.nullable(branch))
                        .count();
                    if empty > 1 {
                        conflicts.push(format!("`{name}`: two branches may be empty"));
                    }
                    if empty > 0 && seen.intersects(after) {
                        conflicts.push(format!(
                            "`{name}`: a branch begins as what follows an empty one"
                        ));
                    }
                }
                Node::Optional(inner) | Node::Repeated(inner) => {
                    if self.nullable(inner) {
                        conflicts.push(format!("`{name}`: an optional part may be empty"));
                    }
                    if self.first(inner).intersects(after) {
                        conflicts.push(format!(
                            "`{name}`: an optional part begins as what follows it"
                        ));
                    }
                }
                _ => {}
            });
        }
        conflicts
    }

    fn reads(&self, tokens: &[Token]) -> Result<(), usize> {
        let mut at = 0;
        self.read_node(&self.rules[0], tokens, &mut at)?;
        if at == tokens.len() { Ok(()) } else { Err(at) }
    }

    fn terminal_at(&self, tokens: &[Token], at: usize) -> Option<usize> {
        let kind = tokens.get(at).map_or(Kind::Eof, |token| token.kind);
        self.terminals.iter().position(|terminal| *terminal == kind)
    }

    fn read_node(&self, node: &Node, tokens: &[Token], at: &mut usize) -> Result<(), usize> {
        let next = self.terminal_at(tokens, *at);
        match node {
            Node::Sequence(items) => items
                .iter()
                .try_for_each(|item| self.read_node(item, tokens, at)),
            Node::Choice(branches) => {
                let branch = branches
                    .iter()
                    .find(|branch| self.first(branch).has(next))
                    .or_else(|| branches.iter().find(|branch| self.nullable(branch)))
                    .ok_or(*at)?;
                self.read_node(branch, tokens, at)
            }
            Node::Optional(inner) => {
                if self.first(inner).has(next) {
                    self.read_node(inner, tokens, at)?;
                }
                Ok(())
            }
            Node::Repeated(inner) => {
                while self.first(inner).has(self.terminal_at(tokens, *at)) {
                    self.read_node(inner, tokens, at)?;
                }
                Ok(())
            }
            Node::Token(terminal) => {
                if next == Some(*terminal) {
                    *at += 1;
                    Ok(())
                } else {
                    Err(*at)
                }
            }
            Node::Rule(rule) => self.read_node(&self.rules[*rule], tokens, at),
        }
    }

    fn unreached(&self) -> Vec<&str> {
        let mut reached = vec![false; self.rules.len()];
        let mut pending = vec![0];
        while let Some(rule) = pending.pop() {
            if std::mem::replace(&mut reached[rule], true) {
                continue;
            }
            self.visit(&self.rules[rule], Kinds::default(), &mut |node, _| {
                if let Node::Rule(inner) = node {
                    pending.push(*inner);
                }
            });
        }
        self.names
            .iter()
            .zip(reached)
            .filter(|(_, reached)| !reached)
            .map(|(name, _)| name.as_str())
            .collect()
    }
}

struct Reader<'w> {
    words: &'w [&'w str],
    at: usize,
    index: &'w HashMap<&'w str, usize>,
    terminals: Vec<Kind>,
}

impl Reader<'_> {
    fn next(&mut self) -> &str {
        let word = self.words[self.at];
        self.at += 1;
        word
    }

    fn peek(&self) -> Option<&str> {
        self.words.get(self.at).copied()
    }

    fn choice(&mut self) -> Node {
        let mut branches = vec![self.sequence()];
        while self.peek() == Some("|") {
            self.next();
            branches.push(self.sequence());
        }
        if branches.len() == 1 {
            branches.pop().expect("one branch")
        } else {
            Node::Choice(branches)
        }
    }

    fn sequence(&mut self) -> Node {
        let mut items = Vec::new();
        while let Some(word) = self.peek()
            && !matches!(word, "|" | ";" | "]" | "}" | ")")
        {
            items.push(self.item());
        }
        if items.len() == 1 {
            items.pop().expect("one item")
        } else {
            Node::Sequence(items)
        }
    }

    fn item(&mut self) -> Node {
        let word = self.next().to_owned();
        let closed = |reader: &mut Self, close: &str| {
            let inner = reader.choice();
            assert_eq!(reader.next(), close, "a bracket closes");
            inner
        };
        match word.as_str() {
            "[" => Node::Optional(Box::new(closed(self, "]"))),
            "{" => Node::Repeated(Box::new(closed(self, "}"))),
            "(" => closed(self, ")"),
            name if name.starts_with(|c: char| c.is_ascii_lowercase()) => Node::Rule(
                *self
                    .index
                    .get(name)
                    .unwrap_or_else(|| panic!("grammar.ebnf has no rule `{name}`")),
            ),
            spelling => {
                let kind = terminal(spelling);
                let number = self
                    .terminals
                    .iter()
                    .position(|known| *known == kind)
                    .unwrap_or_else(|| {
                        self.terminals.push(kind);
                        self.terminals.len() - 1
                    });
                Node::Token(number)
            }
        }
    }
}

struct SourceFile {
    path: String,
    source: String,
}

fn repository_programs() -> Vec<SourceFile> {
    fn gather(directory: &Path, found: &mut Vec<SourceFile>) {
        for entry in std::fs::read_dir(directory).expect("a directory") {
            let path = entry.expect("an entry").path();
            if path.is_dir() {
                gather(&path, found);
            } else if path.extension().is_some_and(|extension| extension == "fn") {
                let text = std::fs::read_to_string(&path).expect("a source");
                found.push(SourceFile {
                    path: path.display().to_string(),
                    source: text,
                });
            }
        }
    }
    let mut found = Vec::new();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for directory in ["src", "library", "examples"] {
        gather(&root.join(directory), &mut found);
    }
    assert!(found.len() > 20, "the repository's programs are found");
    found
}

/// Each program's path and text.
pub(crate) fn repository_sources() -> impl Iterator<Item = (String, String)> {
    repository_programs()
        .into_iter()
        .map(|file| (file.path, file.source))
}

fn parse_with_both(grammar: &Grammar, label: &str, source: &str) -> bool {
    let tokens = lex::lex(source).expect("a small source");
    let grammar_reads = grammar.reads(&tokens);
    let parser_reads = super::grammar::parse(&tokens, source).errors.is_empty();
    assert_eq!(
        grammar_reads.is_ok(),
        parser_reads,
        "{label}: grammar.ebnf {} it, and the parser {} it (grammar stopped at token {:?})",
        if grammar_reads.is_ok() {
            "reads"
        } else {
            "refuses"
        },
        if parser_reads { "reads" } else { "refuses" },
        grammar_reads.err(),
    );
    parser_reads
}

#[test]
fn grammar_is_ll1_and_fully_used() {
    let grammar = Grammar::read(GRAMMAR);
    assert_eq!(grammar.conflicts(), Vec::<String>::new());
    assert_eq!(grammar.unreached(), Vec::<&str>::new());
}

#[test]
fn grammar_matches_parser_on_repository_programs() {
    let grammar = Grammar::read(GRAMMAR);
    for SourceFile { path, source } in repository_programs() {
        // A program in `tests/refused` or `tests/refused_syntax` may fail to
        // parse; both must agree, unless a late check refuses what the
        // grammar reads, which `only_late_checks_reject_what_the_grammar_reads`
        // checks.
        let refused = path.contains("tests/refused");
        if refused && first_error(&source).is_some_and(|error| error.late.is_some()) {
            continue;
        }
        let read = parse_with_both(&grammar, &path, &source);
        assert!(read || refused, "{path} is read");
    }
}

/// Programs both accept, one probing each rule.
const ACCEPTED: &[&str] = &[
    "f(x) -> x .y ? . z\nf(a, b) -> [a ==b, *a *b, - a, ! b]\nf(xs) -> xs.map(. a) == xs.map( .a )\n",
    "import faun.host {Host, List.*, x: y}\nexport {f, Host.*}\npackage {faun: \"0.1\", uses: {md5: \"../md5\"}}\n",
    "f : (List(a), a -> b) -> {x: a, *} where Show(a) & Eq(a) & a.show : a -> Str\n",
    "sum : List(a) -> a where\n  a.zero : a &\n  a.add : (a, a) -> a\n",
    "f : a -> a where a.zero : a & Show(a) & a.add : (a, a) -> a\n",
    "Maybe(a) : [None, Some(a)].(\n  map : (Maybe(a), a -> b) -> Maybe(b)\n  map(None, _) -> None\n  map(Some(x), f) -> Some(f(x))\n)\n",
    "Name = ((a, b) -> c)\nNum(a) = where a.add : (a, a) -> a\n",
    "f(x) if x > 0 then (\n  log!(x)\n  [y, *rest] = x\n  {a, b: c, *} = y\n  -a * 2 + c?.d.e(|p, Q(r)| p) | !b\n)\n",
    "f(x) -> [(\n  y = x\n  y\n), (a, b), (c)]\nexpect (\n  f!()\n  True\n)\n",
    "Edge(e) = {target: Nat, weight: e}\ng(x) if (\n  y = x\n  y\n) then x.map(|z| (\n  w = z\n  w\n))\n",
    "expect 'a'..'z' == \"s${x}t\"\n",
    "f(x) -> [(x), (x, y), _, 1.5, -2, *xs]\n",
    "f(x) -> x\n  .map(g)\n  .keep_if(h) +\n  1\n",
    "f(x) -> Result.map2.{_: x, a: y, b}\ng(x) -> h(map2.{a: x.y, b: c.{d, e}} == k, 1 + g.{a, b})\n",
    "f([x, *r], {a, *}) if x.p(|y| y) ^ !a then\n  r\nf(_, _) if\n  (a, b) == c then 0\n",
    "T : [A, B].(\n  f(A) if g then 1\n  f(_) -> 0\n)\n",
    "",
    "main! : Host => [] main!(host) -> 0\n",
    "a = 1 b = 2 f(x) -> (y = x z = y (z, y)) T : Nat.(zero = 0 one = 1)\n",
    "f(x) -> x is (A then 1 (B, C) then 2 D if a then 3 if b then 4 _ return 0)\n",
    "f(x) -> x is (\n  A\n  if a then 1\n  _ then 0\n)\n",
    "f(x) -> (if x return 1 y = x if y then 2 else 3)\n",
    "x = 1\nT : Nat.(\n  zero = 0\n)\n",
    "table =\n  [1, 2]\n",
    "f(x) -> if x > 0 then -x if x == 0 then 0 else x.abs() + 1\n",
    "f(x) -> (\n  y = x\n  if y then (\n    z = y\n    z\n  ) else 0\n)\n",
    "f(x) -> if x\n  then 1\n  else 2\nf(x)\n  if (if x then a else b) then x\n",
    "f(x) -> 1 + (if x then 1 else 2)\n",
    "f(x) -> g(if x then 1 else 2, if y then 3 else 4)\n",
    "f(r) -> if r is Ok(v) & v > 0 then v else 0\nf(r) -> r is (A | B(_)) | r is [*_, C]\n",
    "f(a, b) -> (a, b) is (Ok(x), Ok(y)) & x <= y\n",
    "f(x, ==y, all is [_, *_]) -> x is Some(==y) | x is (==z, w)\n",
    "f(x) -> (\n  (if x then True else False) else return 0\n  if x then 1 else 2\n)\n",
    "f(xs) -> (\n  total = 0\n  total = total + xs.sum()\n  total\n)\n",
    "f(r) -> (\n  if r is Error(e) return Error(e)\n  if done return 0\n  r\n)\n",
    "f(x) -> (if x return 1\n  2\n)\n",
    "f(x) -> x is (\n  A(v) if v > 0 then v\n  B | C then (\n    y = 1\n    y\n  )\n  _ then 0\n)\n",
    "f(x) -> (\n  y = x is (\n    A(v) return v\n    B if b then 2\n    _ then 1\n  )\n  y\n)\n",
    "f(x)\n  if a then 1\n  if b then (2) else 3\nf(x) if a then 1 if b then 2\nf(x) -> x\n",
    "T : [A].(\n  f(A)\n    if g then 1\n    if h then 2\n    else 3\n  f(_) -> 0\n)\n",
    "x =\n  if a then 1\n  if b then 2\n  else 3\nf(x) -> (\n  y =\n    if a then 1\n    if b then 2\n    else 3\n  if y return 4\n  if a return 5\n  if a then 1\n  if b then 2\n  else 3\n)\n",
    "f(x) -> x.map(|y|\n  if a then 1\n  if b then 2\n  else 3)\n",
    "f(x) -> x is (\n  A if a then 1\n    if b then 2\n    else 3\n  B if a then 1\n    if b then 2\n  C then 1\n  D if a then 1 else 2\n  _ return 0\n)\n",
    "f(x) -> if a then (if b then 1 else 2) else (if c then 3 else 4)\n",
    "f(c) -> {asm.macros: [], depth, *c}\n",
    "f(xs) -> (\n  xs is [x, *_] else return 0\n  y = x\n  y > 1\n    else return (\n      z = y\n      z\n    )\n  y\n)\n",
    "f(a, b, c) -> a & b == c & !a &\n  b | c & a\ng(a, b, c) -> a | b & c | (b ^ c)\nh(a, b) -> a ^ b ^ (a | b & a)\n",
    "f(x, y) -> x << 3 == y >> 1 & (x >> 5) & 7\ng(x, y) -> (x << 8) | y | (x + 1) << 2 == y\nh(x) -> x <<\n  3 ==\n  8 | x * 2 + 1 < -x >> 1 | x << 2 is 8\n",
];

/// Programs both reject.
const REJECTED: &[&str] = &[
    "f : a -> a where a.zero : a b.one : b\n",
    "Name = 1 + 2\n",
    "f(x) -> g.{_, a}\n",
    "f(x) -> g.{_.a: x, b}\n",
    "f(x) -> g.\n",
    "f(c) -> {a.: 1, *c}\n",
    "f(x) -> [a\"b\"]\n",
    "f(x) -> [a b]\n",
    "f(x) -> x ->\n",
    "f(x) if -> x\n",
    "f(x) if x if y then x\n",
    "f(x) if x = 1 then x\n",
    "f(x) -> x if x\n",
    "f : Nat if x -> Nat\n",
    "x = 1 = 2\n",
    "f(x) -> x\n  x\n",
    "f(x) ->\n  y = x\n  y\n",
    "f(x) -> (\n  y = x\n  y\ng(x) -> x\n",
    "f : a -> a where\n  a.zero : a,\nf(x) -> x\n",
    "f : a -> a where a.zero : a, Show(a)\n",
    "f : a -> a where\n  a.zero : a &\nf(x) -> x\n",
    "Pair(a, b) = Pair(1, 2)\n",
    "f(x) -> if x then 1\n",
    "f(x) if x -> 1\n",
    "f(x) if x return 1\n",
    "f(x) if x then 1 else return 2\n",
    "f(x) if x then 1 else if y then 2\n",
    "f(x) -> if x then 1 else if y then 2 else 3\n",
    "f(x) -> if x then if y then 1 else 2 else 3\n",
    "f(x) -> if if x then y else z then 1 else 2\n",
    "f(x) -> (\n  if x return if y then 1 else 2\n  3\n)\n",
    "f(x) -> x\n  if y then 1\n",
    "f(x) -> (\n  if x return 1\n  else 2\n)\n",
    "f(x) -> (\n  y = if x return 1 else 2\n  y\n)\n",
    "f(x) -> (\n  y = if x then 1 else return 2\n  y\n)\n",
    "f(x) -> (\n  if a then 1\n  if b return 2\n  else 3\n)\n",
    "f(x) -> x is (\n  A if a return 1\n  _ then 0\n)\n",
    "f(x) -> x is (\n  A if a then 1 else return 2\n  _ then 0\n)\n",
    "f(x) -> x is (\n  A then 1\n    if b then 2\n)\n",
    "f(x) -> x is (\n  A if a then 1\n    else 2\n    if b then 2\n)\n",
    "f(x) -> x is (\n  A if a then 1 else if b then 2\n)\n",
    "f(x) -> x is (\n  A then if b then 1 else 2\n)\n",
    "f(x) -> if x 1 else 2\n",
    "f(x) -> if x then 1 else\n",
    "f(x) -> 1 + if x then 1 else 2\n",
    "f(x) -> -if x then 1 else 2\n",
    "f(x) -> (\n  expect x\n)\n",
    "f(x) -> (\n  expect x else\n)\n",
    "f(x) -> (\n  y = x\n  expect y else return 0\n  y\n)\n",
    "f(x) -> x is Some(==)\n",
    "f(x) -> x is Some(==Y)\n",
    "f(x) -> (\n  if x then 1\n  2\n)\n",
    "f(x) -> (\n  if x then True else False else return 0\n  1\n)\n",
    "f(x) -> (\n  w = if x then 1 else 2 else return 0\n  w\n)\n",
    "f(x) -> (if x then 1 else 2 = y\n  y)\n",
    "f(x) -> (\n  if x\n    0\n  0\n)\n",
    "f(x) -> x is (\n  A then 1\n  B 2\n)\n",
    "f(x) -> x is (\n  A then 1\n  B then\n)\n",
    "f(x) -> x is (\n  A -> 1\n)\n",
    "f(x) -> x is (\n  A return\n)\n",
];

#[test]
fn grammar_matches_parser_on_samples() {
    let grammar = Grammar::read(GRAMMAR);
    for source in ACCEPTED {
        assert!(
            parse_with_both(&grammar, source, source),
            "{source} is read"
        );
    }
    for source in REJECTED {
        assert!(
            !parse_with_both(&grammar, source, source),
            "{source} is refused"
        );
    }
}

#[test]
fn grammar_matches_parser_on_commas() {
    let grammar = Grammar::read(GRAMMAR);
    let read = "f(x,) -> [x, *,]\ng : (Nat,) -> {a: Nat, *,}\nh : ((a, b)) -> [A,]\n\
                i([*r, a], [*, a,], [a, *r, b, c]) -> [*r, a, *r,]\n";
    assert!(parse_with_both(&grammar, read, read), "{read} is read");
    for rejected in [
        "f(x) -> [*r a]\n",
        "f(x) -> {*r, a}\n",
        "f(x) -> {a: 1 b}\n",
        "f(x) -> (,)\n",
        "f : a -> b -> c\n",
        "f : (a b) -> c\n",
        "f : {a: Nat *} -> c\n",
    ] {
        assert!(
            !parse_with_both(&grammar, rejected, rejected),
            "{rejected} is refused"
        );
    }
}

#[test]
#[expect(
    clippy::literal_string_with_formatting_args,
    reason = "the strings are Faun's interpolations, not Rust's"
)]
fn grammar_matches_parser_on_interpolations() {
    let grammar = Grammar::read(GRAMMAR);
    let read = "f(x) -> \"${x}${x + 1}${x.inspect().pad_start(7)}${g(|y| y)}\"\n";
    assert!(parse_with_both(&grammar, read, read), "{read} is read");
    for rejected in [
        "f(x) -> \"${x:<12}\"\n",
        "f(x) -> \"${x:>7}\"\n",
        "f(x) -> \"${\"a\"}\"\n",
        "f(x) -> \"${{a: x}}\"\n",
        "f(x) -> \"${x # y}\"\n",
        "f(x) -> \"${'{'}\"\n",
    ] {
        assert!(
            !parse_with_both(&grammar, rejected, rejected),
            "{rejected} is refused"
        );
    }
}

#[test]
fn grammar_matches_parser_on_range_ends() {
    let grammar = Grammar::read(GRAMMAR);
    let read = "f(_..-1, -3..5, 'a'.._, -2..-1, [0x80..0xbf, *r]) -> 1\n";
    assert!(parse_with_both(&grammar, read, read), "{read} is read");
    for rejected in ["f(1..) -> 1\n", "f(1..-_) -> 1\n", "f(_..x) -> 1\n"] {
        assert!(
            !parse_with_both(&grammar, rejected, rejected),
            "{rejected} is refused"
        );
    }
}

#[test]
fn grammar_matches_parser_on_sections() {
    let grammar = Grammar::read(GRAMMAR);
    let read = "f(xs) -> xs.map(.cost).keep_if(.damaged.not()) == ok & xs.any(.ok)\n\
                g(xs) -> xs.fold(0, .size()).map(\n  .items.all(.ok()?).equals(True),\n)\n\
                h(xs) -> xs.map(.Ok, .walk!())\n\
                i(r) -> {a: .add(1), b.c: .d.get(0)?, d: 1 + r.d, *r}\n";
    assert!(parse_with_both(&grammar, read, read), "{read} is read");
    for rejected in [
        "f(xs) -> xs.map(.0)\n",
        "f(xs) -> xs.map(.a | .b)\n",
        "f(xs) -> xs.map(1 + .a)\n",
        "f(xs) -> xs.map(.a + 1)\n",
        "f(xs) -> xs.keep_if(.a >= b, c)\n",
        "f(xs) -> xs.keep_if(.a is Ok(_))\n",
        "f(xs) -> .a\n",
        "f(xs) -> [.a]\n",
        "f(xs) -> xs.map(.)\n",
        "f(r) -> {a: .b + 1, *r}\n",
        "f(r) -> {a: .b is Ok(_), *r}\n",
        "f(r) -> {a: .5, *r}\n",
        "f(r) -> {a: b, *.r}\n",
    ] {
        assert!(
            !parse_with_both(&grammar, rejected, rejected),
            "{rejected} is refused"
        );
    }
}

#[test]
fn reports_ll1_conflicts_and_unused_rules() {
    let alike = Grammar::read("file = a | b ; a = NAME ; b = NAME TYPE ;");
    assert_eq!(alike.conflicts(), ["`file`: two branches begin alike"]);
    let greedy = Grammar::read("file = { NAME } NAME EOF ;");
    assert_eq!(
        greedy.conflicts(),
        ["`file`: an optional part begins as what follows it"]
    );
    let unused = Grammar::read("file = NAME ; other = TYPE ;");
    assert_eq!(unused.unreached(), ["other"]);
}

macro_rules! ten_of {
    ($text:expr) => {
        concat!(
            $text, $text, $text, $text, $text, $text, $text, $text, $text, $text
        )
    };
}

/// One program for each check, which the written grammar reads.
const LATE: &[(LateCheck, &str)] = &[
    (LateCheck::PatternAsValue, "f(x) -> [_, ==x, 1..3]\n"),
    (LateCheck::PatternAsValue, "f(x) -> [*, x]\n"),
    (LateCheck::ValueAsPattern, "f([*x, 0, *y]) -> x\n"),
    (LateCheck::PatternAsValue, "f(x) -> {a: 1, *}\n"),
    (LateCheck::ValueAsPattern, "f(x + 1) -> x\n"),
    (LateCheck::ValueAsPattern, "f({_: x}) -> x\n"),
    (LateCheck::ValueAsPattern, "f(x) -> x is 1.5\n"),
    (
        LateCheck::ValueAsPattern,
        "f(x) -> (\n  {a.b: c, *d} = x\n  c\n)\n",
    ),
    (LateCheck::UselessRange, "f(3..1) -> 1\n"),
    (LateCheck::UselessRange, "f(_.._) -> 1\n"),
    (LateCheck::ArmsWithoutIs, "f(x) -> (A then 1)\n"),
    (LateCheck::LineAsMember, "f(x) -> (a = 1, 2)\n"),
    (
        LateCheck::LineAsMember,
        "f(x) -> x is (if a return 1 then 2)\n",
    ),
    (LateCheck::Unordered, "f(x) -> x is A is B\n"),
    (LateCheck::Unordered, "f(x) -> x is A == y\n"),
    (
        LateCheck::Unordered,
        "f(x) -> x is (A then 1 _ then 2) + 1\n",
    ),
    (
        LateCheck::Unordered,
        "f(x) -> x is (A then 1 _ then 2) == y\n",
    ),
    (
        LateCheck::Unordered,
        "f(x) -> x is (A then B _ then C) is B\n",
    ),
    (LateCheck::Unordered, "f(x, y) -> x == y == True\n"),
    (LateCheck::Unordered, "f(x, y, z) -> x < y <= z\n"),
    (LateCheck::Unordered, "f(a, b, c) -> a ^ b & c\n"),
    (LateCheck::Unordered, "f(a, b, c) -> a | b ^ c\n"),
    (LateCheck::Unordered, "f(a, b, c) -> a & b ^ c\n"),
    (LateCheck::Unordered, "f(a, b, c) -> a ^ b == c |\n  c\n"),
    (LateCheck::Unordered, "f(x, y) -> x << 3 | y\n"),
    (LateCheck::Unordered, "f(x, y) -> x | y << 3\n"),
    (LateCheck::Unordered, "f(x, y) -> x + 1 << 3\n"),
    (LateCheck::Unordered, "f(x, y) -> x >> 1 * y\n"),
    (LateCheck::Unordered, "f(x, y) -> x << 1 << y\n"),
    (LateCheck::Unordered, "f(x, y) -> x == y >> 1 + 1\n"),
    (LateCheck::Unordered, "f(x, y) -> x ^ y << 1 & y\n"),
    (LateCheck::OneMemberTuple, "f(x) -> (x,)\n"),
    (LateCheck::OneMemberTuple, "f : (Nat,)\n"),
    (LateCheck::DiscardedValue, "f(x) -> (\n  x + 1\n  x\n)\n"),
    (LateCheck::UngroupedAlternative, "f(x) -> x is A | B\n"),
    (
        LateCheck::UngroupedAlternative,
        "f(a, x) -> a | x is A | B\n",
    ),
    // `g(x)?` is an error too, but `_` comes first.
    (LateCheck::PatternAsValue, "f(x) -> _ & g(x)?\n"),
    (
        LateCheck::UngroupedAlternative,
        "f(x) -> x.map(|A | B(_)| 1)\n",
    ),
    (LateCheck::SkippedStep, "f(x) -> x | g(x)?\n"),
    (LateCheck::SkippedStep, "f!(x) -> x | g!(x)\n"),
    (LateCheck::SkippedStep, "f!(x) -> x | g!.{a: 1, b: 2}\n"),
    (LateCheck::SkippedStep, "f!(x) if g!(x) then 1\n"),
    (
        LateCheck::SkippedStep,
        "f(x) -> x is (A if g(x)? then 1\n  _ then 2)\n",
    ),
    (
        LateCheck::ReturnInsideExpression,
        "f(x) -> 1 + (x is (A return 1\n  B then 2))\n",
    ),
    (LateCheck::ClauseHead, "f() -> 1\n"),
    (LateCheck::ClauseHead, "f -> 1\n"),
    (LateCheck::ClauseHead, "f(x) = 1\n"),
    (LateCheck::ClauseHead, "f! = 1\n"),
    (LateCheck::ClauseHead, "f(g!) -> 1\n"),
    (LateCheck::SignatureHead, "f(x) : Nat\n"),
    (LateCheck::SignatureHead, "f : Nat.(\n  g : Nat\n)\n"),
    (LateCheck::TypeHead, "T(A) : Nat\n"),
    (LateCheck::TypeHead, "T() : Nat\n"),
    (LateCheck::TypeHead, "T() = Nat\n"),
    (LateCheck::TypeHead, "T() = where Eq(a)\n"),
    (LateCheck::TypeHead, "T : Nat -> Nat\n"),
    (LateCheck::TypeHead, "T : Nat where Eq(a)\n"),
    (LateCheck::TypeHead, "T : [A, *]\n"),
    (LateCheck::TypeHead, "T = where Eq(a)\n"),
    (LateCheck::MethodBlockLine, "T : Nat.(\n  import a\n)\n"),
    (LateCheck::Literal, "f(x) -> \"\\q\"\n"),
    (LateCheck::Literal, "f(x) -> '\\u{110000}'\n"),
    (LateCheck::Literal, "f(x) -> 1.5e99999\n"),
    (LateCheck::Literal, "f(x) -> 1.e5\n"),
    (
        LateCheck::Depth,
        concat!("f(x) -> ", ten_of!(ten_of!(ten_of!("!"))), "x\n"),
    ),
    (LateCheck::ReorderedText, "f(x) -> \"\u{202e}\"\n"),
    (LateCheck::ReorderedText, "f(x) -> x # \u{2066}\n"),
];

fn first_error(source: &str) -> Option<super::ErrorDetails> {
    let errors = super::parse(source).err()?;
    errors
        .into_iter()
        .next()
        .map(super::SyntaxError::into_inner)
}

#[test]
fn late_checks_are_the_listed_eighteen() {
    let names: Vec<String> = LateCheck::ALL
        .iter()
        .map(|check| format!("{check:?}"))
        .collect();
    assert_eq!(
        names,
        [
            "PatternAsValue",
            "ValueAsPattern",
            "UselessRange",
            "ArmsWithoutIs",
            "LineAsMember",
            "Unordered",
            "OneMemberTuple",
            "DiscardedValue",
            "UngroupedAlternative",
            "SkippedStep",
            "ReturnInsideExpression",
            "ClauseHead",
            "SignatureHead",
            "TypeHead",
            "MethodBlockLine",
            "Literal",
            "Depth",
            "ReorderedText",
        ],
        "{INVARIANT}"
    );
}

#[test]
fn each_late_check_rejects_what_the_grammar_reads() {
    let grammar = Grammar::read(GRAMMAR);
    for check in LateCheck::ALL {
        assert!(
            LATE.iter().any(|(sampled, _)| sampled == check),
            "{check:?} has a program"
        );
    }
    for &(check, source) in LATE {
        let tokens = lex::lex(source).expect("a small source");
        assert!(grammar.reads(&tokens).is_ok(), "the grammar reads {source}");
        let error = first_error(source).unwrap_or_else(|| panic!("{source} is rejected"));
        assert_eq!(error.late, Some(check), "{source}: {}", error.message.text);
    }
}

/// Where the written grammar reads a program that is rejected, the error is
/// one of the listed checks.
#[test]
fn only_late_checks_reject_what_the_grammar_reads() {
    let grammar = Grammar::read(GRAMMAR);
    let programs = repository_programs()
        .into_iter()
        .map(|file| file.source)
        .chain(REJECTED.iter().map(|&source| source.to_owned()));
    for source in programs {
        let Some(error) = first_error(&source) else {
            continue;
        };
        let tokens = lex::lex(&source).expect("a small source");
        assert!(
            grammar.reads(&tokens).is_err() || error.late.is_some(),
            "{}: {source}",
            error.message.text
        );
    }
}

/// The grammar's spellings between quotes, each once, without the quotes.
fn spellings() -> Vec<&'static str> {
    let mut spellings: Vec<&str> = words(GRAMMAR)
        .into_iter()
        .filter_map(|word| word.strip_prefix('"')?.strip_suffix('"'))
        .collect();
    spellings.sort_unstable();
    spellings.dedup();
    spellings
}

#[test]
fn keywords_are_the_listed_ten() {
    let keywords: Vec<&str> = spellings()
        .into_iter()
        .filter(|spelling| spelling.starts_with(|c: char| c.is_ascii_lowercase()))
        .collect();
    assert_eq!(
        keywords,
        [
            "else", "expect", "export", "if", "import", "is", "package", "return", "then", "where"
        ],
        "{INVARIANT}"
    );
    for keyword in keywords {
        let kind = lex::lex(keyword).expect("a small source")[0].kind;
        assert_ne!(
            kind,
            Kind::Ident,
            "the lexer reads `{keyword}` as a keyword"
        );
    }
}

#[test]
fn operators_and_their_levels_are_counted() {
    let spellings = spellings();
    let punctuation = spellings
        .iter()
        .filter(|spelling| !spelling.starts_with(|c: char| c.is_ascii_lowercase() || c == '_'));
    assert_eq!(punctuation.count(), 30, "{INVARIANT}");
    let mut levels: Vec<_> = spellings
        .iter()
        .filter_map(|spelling| {
            super::grammar::operators::level(terminal(&format!("\"{spelling}\"")))
        })
        .collect();
    assert_eq!(levels.len(), 17, "infix operators: {INVARIANT}");
    levels.sort_unstable();
    levels.dedup();
    assert_eq!(levels.len(), 7, "precedence levels: {INVARIANT}");
}

/// A rule ends with `;`, and an alternative is a rule or a `|` at any depth.
/// The grammar may shrink without a word, but it grows only on purpose.
#[test]
fn grammar_is_no_larger_than_pinned() {
    let words = words(GRAMMAR);
    let count = |word: &str| words.iter().filter(|&&found| found == word).count();
    let productions = count(";");
    let alternatives = productions + count("|");
    assert!(productions <= 59, "{productions} productions: {INVARIANT}");
    assert!(
        alternatives <= 147,
        "{alternatives} alternatives: {INVARIANT}"
    );
}

/// Commas, operators and words stand between operands within a line, so a
/// line ends where an operand follows another, and a missing comma is an
/// error inside brackets.
#[test]
fn operands_stand_side_by_side_only_in_an_import() {
    // `EOF` before each rule that begins a line keeps two lines apart.
    let words = words(GRAMMAR);
    let mut parted = String::new();
    for (at, word) in words.iter().enumerate() {
        let begins_line = matches!(*word, "line" | "arms" | "next-line" | "line-value");
        if begins_line && words.get(at + 1) != Some(&"=") {
            parted.push_str("EOF ");
        }
        parted.push_str(word);
        parted.push(' ');
    }
    let grammar = Grammar::read(&parted);
    let begins_operand = |kind: Kind| {
        kind.begins_expression()
            && !matches!(kind, Kind::Minus | Kind::Bang | Kind::EqEq | Kind::KwIf)
    };
    let mut pairs = Vec::new();
    for (body, &follow) in grammar.rules.iter().zip(&grammar.follow) {
        grammar.visit(body, follow, &mut |node, after| {
            let Node::Token(terminal) = node else {
                return;
            };
            let ends = grammar.terminals[*terminal];
            if !ends.ends_operand() {
                return;
            }
            for (next, &begins) in grammar.terminals.iter().enumerate() {
                if after.has(Some(next)) && begins_operand(begins) {
                    pairs.push(format!("{ends:?} {begins:?}"));
                }
            }
        });
    }
    pairs.sort_unstable();
    pairs.dedup();
    assert_eq!(pairs, ["Ident LBrace"], "{INVARIANT}");
}

/// Every line of a program may stand on one row: a space in place of each
/// line break and comment gives the same tree.
#[test]
fn line_breaks_change_no_tree() {
    let programs = repository_programs()
        .into_iter()
        .chain(ACCEPTED.iter().map(|&source| SourceFile {
            path: source.to_owned(),
            source: source.to_owned(),
        }));
    for SourceFile { path, source } in programs {
        let Ok(module) = super::parse(&source) else {
            continue;
        };
        let mut row = String::with_capacity(source.len());
        for token in lex::lex(&source).expect("a small source") {
            let start = usize::try_from(token.start).expect("u32 fits usize");
            // One space for each byte keeps every span.
            row.extend(std::iter::repeat_n(' ', start - row.len()));
            row.push_str(token.text(&source));
        }
        let read = super::parse(&row).unwrap_or_else(|errors| panic!("{path}: {errors:?}"));
        assert!(read == module, "{path}: {INVARIANT}");
    }
}

#[test]
fn indentation_changes_no_token() {
    for SourceFile { path, source } in repository_programs() {
        let flush: String = source
            .lines()
            .flat_map(|line| [line.trim_start_matches([' ', '\t']), "\n"])
            .collect();
        let kinds = |text: &str| -> Vec<Kind> {
            let tokens = lex::lex(text).expect("a small source");
            tokens.into_iter().map(|token| token.kind).collect()
        };
        assert_eq!(kinds(&source), kinds(&flush), "{path}: {INVARIANT}");
    }
}
