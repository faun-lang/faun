//! Read one token ahead. Identifiers borrow the source and children precede
//! their parents in the module's expression arena.
use super::{Bin, Expr, Fun, Module};

struct Parser<'a> {
    token: &'a str,
    rest: &'a str,
    attached: bool,
    module: Module<'a>,
}

pub(crate) fn parse(src: &str) -> Result<Module<'_>, String> {
    let mut p = Parser {
        token: "",
        rest: src,
        attached: false,
        module: Module {
            exprs: Vec::with_capacity((src.len() / 6).min(65536)),
            funs: Vec::with_capacity((src.len() / 64).min(4096)),
        },
    };
    p.advance();
    while !p.token.is_empty() {
        let name = if p.take("main!") { "main!" } else { p.name()? };
        let params = p.list(Parser::name)?;
        p.expect("->")?;
        let body = if name == "main!" {
            p.exit()?
        } else {
            p.expr(0, LIMIT)?.0
        };
        p.module.funs.push(Fun {
            name,
            params,
            body,
            owned: 0,
        });
    }
    Ok(p.module)
}

// The fixed-width comparison and bit mask lower to SIMD on x86-64.
#[inline]
fn word(mut bytes: &[u8]) -> usize {
    let len = bytes.len();
    while let Some(chunk) = bytes.first_chunk::<16>() {
        let mut mask = 0u16;
        for (i, &b) in chunk.iter().enumerate() {
            mask |= u16::from(b.is_ascii_alphanumeric() || b == b'_') << i;
        }
        if mask != u16::MAX {
            return len - bytes.len() + usize::try_from(mask.trailing_ones()).unwrap();
        }
        bytes = &bytes[16..];
    }
    len - bytes.len()
        + bytes
            .iter()
            .take_while(|b| b.is_ascii_alphanumeric() || **b == b'_')
            .count()
}

const LIMIT: u8 = 128;

impl<'a> Parser<'a> {
    fn advance(&mut self) -> &'a str {
        let mut s = self.rest.trim_ascii_start();
        while s.starts_with('#') {
            s = s
                .split_once(['\n', '\r'])
                .map_or("", |(_, tail)| tail.trim_ascii_start());
        }
        let n = match s.as_bytes() {
            [b'a'..=b'z' | b'A'..=b'Z' | b'0'..=b'9' | b'_', ..] => {
                let len = word(s.as_bytes());
                let tail = &s[len..];
                len + usize::from(tail.starts_with('!') && !tail.starts_with("!="))
            }
            [b'-', b'>', ..] | [b'!' | b'=' | b'<' | b'>', b'=', ..] => 2,
            _ => s.chars().next().map_or(0, char::len_utf8),
        };
        let (word, rest) = s.split_at(n);
        self.attached = self.rest.len() == s.len();
        self.rest = rest;
        std::mem::replace(&mut self.token, word)
    }

    fn take(&mut self, token: &str) -> bool {
        if self.token != token {
            return false;
        }
        self.advance();
        true
    }

    fn expect(&mut self, token: &str) -> Result<(), String> {
        if token == "(" && !self.attached {
            return Err("a call's ( must touch the name".into());
        }
        if self.take(token) {
            Ok(())
        } else {
            Err(format!("expected {token}, found {:?}", self.token))
        }
    }

    fn name(&mut self) -> Result<&'a str, String> {
        if !matches!(self.token.as_bytes().first(), Some(b'a'..=b'z' | b'_'))
            || matches!(
                self.token,
                "_" | "if"
                    | "then"
                    | "else"
                    | "is"
                    | "return"
                    | "package"
                    | "import"
                    | "export"
                    | "where"
                    | "expect"
            )
            || self.token.ends_with('!')
        {
            return Err(format!("expected a name, found {:?}", self.token));
        }
        Ok(self.advance())
    }

    fn list<T>(
        &mut self,
        mut item: impl FnMut(&mut Self) -> Result<T, String>,
    ) -> Result<Vec<T>, String> {
        self.expect("(")?;
        let mut items = Vec::new();
        while !self.take(")") {
            items.push(item(self)?);
            if !self.take(",") {
                self.expect(")")?;
                break;
            }
        }
        Ok(items)
    }

    fn push(&mut self, expr: Expr<'a>) -> usize {
        let id = self.module.exprs.len();
        self.module.exprs.push(expr);
        id
    }

    fn exit(&mut self) -> Result<usize, String> {
        let mut parens = 0usize;
        while self.take("(") {
            parens += 1;
        }
        let host = self.name()?;
        self.expect(".")?;
        self.expect("exit!")?;
        self.expect("(")?;
        let wrap = self.take("U8");
        if wrap {
            self.expect(".")?;
            self.expect("wrap")?;
            self.expect("(")?;
            parens += 1;
        }
        let (value, _) = self.expr(0, LIMIT)?;
        for _ in 0..=parens {
            self.expect(")")?;
        }
        Ok(self.push(Expr::Exit(host, value, wrap)))
    }

    fn reference(&mut self, name: &'a str) -> Result<Expr<'a>, String> {
        if !self.take(".") {
            return Ok(Expr::Name(name));
        }
        for token in ["args!", "(", ")", ".", "size", "(", ")"] {
            self.expect(token)?;
        }
        Ok(Expr::Argc(name))
    }

    fn atom(&mut self, next: u8) -> Result<(usize, u8), String> {
        let mut height = 1;
        let mut child = |p: &mut Self| {
            let (id, h) = p.expr(0, next)?;
            height = height.max(h + 1);
            Ok::<_, String>(id)
        };
        if self.take("(") {
            let (id, h) = self.expr(0, next)?;
            self.expect(")")?;
            return Ok((id, h));
        }
        let node = match self.token {
            "if" => {
                self.advance();
                let cond = child(self)?;
                self.expect("then")?;
                let yes = child(self)?;
                self.expect("else")?;
                Expr::If(cond, yes, child(self)?)
            }
            "True" | "False" => Expr::Bool(self.advance() == "True"),
            s if s.as_bytes().first().is_some_and(u8::is_ascii_digit) => Expr::Num(
                self.advance()
                    .parse()
                    .map_err(|_| "invalid natural number")?,
            ),
            _ => {
                let name = self.name()?;
                if self.token == "(" {
                    Expr::Call(name, self.list(child)?)
                } else {
                    self.reference(name)?
                }
            }
        };
        Ok((self.push(node), height))
    }

    // Bound both parser recursion and the height of left-associated expressions.
    fn expr(&mut self, min: u8, limit: u8) -> Result<(usize, u8), String> {
        let next = limit.checked_sub(1).ok_or("expression too deep")?;
        let (mut left, mut height) = self.atom(next)?;
        loop {
            let (prec, op) = match self.token {
                "==" => (1, Bin::Eq),
                "!=" => (1, Bin::Ne),
                "<" => (1, Bin::Lt),
                "<=" => (1, Bin::Le),
                ">" => (1, Bin::Gt),
                ">=" => (1, Bin::Ge),
                "+" => (2, Bin::Add),
                "-" => (2, Bin::Sub),
                "*" => (3, Bin::Mul),
                _ => break,
            };
            if prec < min {
                break;
            }
            self.advance();
            let (right, h) = self.expr(prec + 1, next)?;
            height = height.max(h) + 1;
            if height > limit {
                return Err("expression too deep".into());
            }
            left = self.push(Expr::Binary(op, left, right));
            if prec == 1 {
                break;
            }
        }
        Ok((left, height))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn boundaries() {
        for n in 0..=64 {
            for byte in 0..=255u8 {
                let mut text = [b'a'; 65];
                text[n] = byte;
                let expected = if byte.is_ascii_alphanumeric() || byte == b'_' {
                    65
                } else {
                    n
                };
                assert_eq!(word(&text), expected);
                assert_eq!(word(&text[..n]), n);
            }
        }
    }

    #[test]
    fn expressions() {
        let m = parse("# comment\nf(x,y)->if x!=y then 1+x*y else f(x-1,y)\nmain!(h)->(h.exit!(U8.wrap(f(h.args!().size(),1))))").unwrap();
        let Expr::If(test, yes, _) = m.exprs[m.funs[0].body] else {
            panic!()
        };
        assert!(matches!(m.exprs[test], Expr::Binary(Bin::Ne, ..)));
        let Expr::Binary(Bin::Add, _, rhs) = m.exprs[yes] else {
            panic!()
        };
        assert!(matches!(m.exprs[rhs], Expr::Binary(Bin::Mul, ..)));
        assert!(matches!(m.exprs[m.funs[1].body], Expr::Exit("h", _, true)));
    }

    #[test]
    fn invalid() {
        for s in [
            "f (x)->x",
            "f(x)->g (x)",
            "f(x)->x<x<x",
            "f(x)->é",
            "f()->if True then 0",
            "main!(h)->0",
        ] {
            assert!(parse(s).is_err(), "{s}");
        }
        assert!(parse(&format!("f()->{}0", "1+".repeat(200))).is_err());
        assert!(parse(&format!("f()->{}0", "(".repeat(200))).is_err());
    }
}
