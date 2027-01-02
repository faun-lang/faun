//! Recognize complete clause groups in the parsed package. Each rule uses
//! f for the definition, single letters for local bindings, and r_* for a
//! callee proved by an earlier rule. Other tokens must match literally.

use super::Row;
use faun_syntax::lex::{Kind, Token, lex};
use std::collections::{BTreeMap, BTreeSet};

type Code = Vec<(Kind, u8)>;

fn words(source: &str) -> (Code, Vec<&str>) {
    let mut tokens = lex(source).unwrap();
    tokens.pop();
    let mut bindings = BTreeMap::new();
    tokens
        .iter()
        .map(|t| {
            let p = t.text(source);
            let slot = match (t.kind, p.as_bytes()) {
                (Kind::Ident, [_]) | (Kind::EffectIdent, [_, b'!']) => {
                    let next = u8::try_from(bindings.len() + 1).unwrap();
                    *bindings.entry(p).or_insert(next)
                }
                _ => 0,
            };
            ((t.kind, slot), p)
        })
        .unzip()
}

// A letter names a binding. Every other token has a literal spelling.
fn clause<const N: usize>(
    source: &str,
    body: &[Token],
    pattern: &[(Kind, u8)],
    literal: impl Fn(usize, &str, &[&str]) -> bool,
) -> bool {
    let mut names = [""; N];
    body.len() == pattern.len()
        && body.iter().enumerate().all(|(i, t)| {
            let (kind, slot) = pattern[i];
            if t.kind != kind {
                return false;
            }
            let word = t.text(source);
            if slot == 0 {
                return literal(i, word, &names);
            }
            let index = usize::from(slot - 1);
            if names[index].is_empty() && !names.contains(&word) {
                names[index] = word;
            }
            names[index] == word
        })
}

#[derive(Default)]
pub(super) struct Rules<'a> {
    pub(super) types: BTreeMap<&'static str, &'a str>,
    names: BTreeMap<&'static str, Vec<&'a str>>,
}

impl<'a> Rules<'a> {
    fn matches(&self, (code, text): &(Code, Vec<&str>), source: &str, body: &[Token]) -> bool {
        clause::<52>(source, body, code, |i, word, names| {
            let p = text[i];
            if let Some(role) = p.strip_prefix("r_") {
                return self.names.get(role).is_some_and(|ns| ns.contains(&word))
                    && (code[i - 1].0 == Kind::Dot || !names.contains(&word));
            }
            if code[i].0 == Kind::TypeIdent {
                return self.types.get(p).copied().unwrap_or(p) == word;
            }
            p == word
        })
    }

    pub(super) fn analyze(&mut self, rows: &mut [Row<'a>]) -> BTreeSet<&'static str> {
        let mut variants = BTreeSet::new();
        for &(owner, label, op, pattern) in RULES {
            variants.extend(op);
            let pat: Vec<_> = pattern.split(';').map(words).collect();
            let owner = self.types.get(owner).copied().unwrap_or(owner);
            for row in rows
                .iter_mut()
                .filter(|r| r.owner == owner && r.clauses.len() == pat.len())
            {
                let tokens = &row.file.tokens;
                let at = |offset| tokens.partition_point(|t| t.start < offset);
                if pat.iter().zip(&row.clauses).all(|(p, c)| {
                    let body = &tokens[at(c.span.start)..at(c.span.end)];
                    self.matches(p, &row.file.text, body)
                }) {
                    if !label.is_empty() {
                        self.names.entry(label).or_default().push(row.name);
                    }
                    row.op = op.or(row.op);
                }
            }
        }

        variants
    }
}

// Helpers precede their callers. A failed match leaves all dependent
// calls without that optimization.
#[rustfmt::skip]
const RULES: &[(&str, &str, Option<&str>, &str)] = &[
    ("List", "size", Some("Size"), "f([]) -> 0; f([_,*t]) -> 1+f(t)"),
    ("List", "", Some("IsEmpty"), "f([]) -> True; f([_,*]) -> False"),
    ("List", "", Some("Map"), "f([],_) -> []; f([x,*t],g) -> [g(x),*f(t,g)]"),
    ("List", "map2", Some("Map2"), "f([x,*t],[y,*u],g) -> [g(x,y),*f(t,u,g)]; f(_,_,_) -> []"),
    ("List", "", Some("KeepIf"), "f([],_) -> []; f([x,*t],p) if p(x) then [x,*f(t,p)] else f(t,p)"),
    ("List", "", Some("KeepWhile"), "f([x,*t],p) if p(x) then [x,*f(t,p)]; f(_,_) -> []"),
    ("List", "fold", Some("Fold"), "f([],s,_) -> s; f([x,*t],s,g) -> f(t,g(s,x),g)"),
    ("List", "", Some("RunningFold"), "f([],_,_) -> []; f([x,*t],s,g) -> (n=g(s,x) [n,*f(t,n,g)])"),
    ("List", "", Some("MapWithState"), "f([],s,_) -> (s,[]); f([x,*t],s,g) -> ((n,y)=g(s,x) (l,r)=f(t,n,g) (l,[y,*r]))"),
    ("List", "", Some("Any"), "f([],_) -> False; f([x,*t],p) -> p(x)|f(t,p)"),
    ("Nat", "", Some("Times"), "f(0,x,_) -> x; f(Succ(n),x,g) -> f(n,g(x),g)"),
    ("list", "grow", None, "f(_,0) -> []; f(x,Succ(n)) -> [x,*f(x+1,n)]"),
    ("list", "fill", None, "f(_,0,b) -> b; f(x,Succ(n),b) -> f(x,n,[x,*b])"),
    ("list", "head", None, "f([]) -> Error(OutOfBounds); f([x,*]) -> Ok(x)"),
    ("List", "skip", Some("Drop"), "f(x,0) -> x; f([],_) -> []; f([_,*t],Succ(n)) -> f(t,n)"),
    ("list", "reverse", None, "f([],b) -> b; f([x,*t],b) -> f(t,[x,*b])"),
    ("List", "append", Some("Concat"), "f(a,b) -> r_reverse(r_reverse(a,[]),b)"),
    ("list", "flat", None, "f([],_,b) -> b; f([x,*t],g,b) -> f(t,g,b.r_append(g(x)))"),
    ("list", "enumerate", None, "f([],_) -> []; f([x,*t],i) -> [(i,x),*f(t,i+1)]"),
    ("list", "tally", None, "f([],_,n) -> n; f([x,*t],p,n) if p(x) then f(t,p,n+1) else f(t,p,n)"),
    ("List", "", Some("Range"), "f(n) -> r_grow(0,n)"),
    ("List", "", Some("Repeat"), "f(x,n) -> r_fill(x,n,[])"),
    ("List", "get", Some("Get"), "f(x,i) -> r_head(r_skip(x,i))"),
    ("List", "", Some("First"), "f([]) -> Error(Empty); f([x,*]) -> Ok(x)"),
    ("List", "", Some("Last"), "f([]) -> Error(Empty); f([*,x]) -> Ok(x)"),
    ("List", "", Some("Replace"), "f([],_,x) -> (x,[]); f([h,*t],0,x) -> (h,[x,*t]); f([h,*t],Succ(i),x) -> ((a,b)=f(t,i,x) (a,[h,*b]))"),
    ("List", "", Some("Each"), "f!([],_) -> {}; f!([x,*t],g!) -> (g!(x) f!(t,g!))"),
    ("List", "set", Some("Set"), "f([],_,_) -> []; f([_,*t],0,x) -> [x,*t]; f([x,*t],Succ(i),y) -> [x,*f(t,i,y)]"),
    ("List", "", Some("Update"), "f(a,i,g) -> r_skip(a,i) is ([x,*] then r_set(a,i,g(x)) [] then a)"),
    ("List", "push", Some("Append"), "f(a,b) -> r_append(a,[b])"),
    ("list", "keep_into", None, "f([x,*t],Succ(n),b) -> f(t,n,[x,*b]); f(_,_,b) -> r_reverse(b,[])"),
    ("List", "keep", Some("Keep"), "f(x,n) -> r_keep_into(x,n,[])"),
    ("List", "split", Some("SplitAt"), "f(x,n) -> (r_keep(x,n), r_skip(x,n))"),
    ("List", "", Some("Slice"), "f(x,i,n) -> x.r_skip(i).r_keep(n)"),
    ("List", "", Some("StepBy"), "f(x,0) -> r_keep(x,1); f([],_) -> []; f([h,*t],n) -> [h,*f(r_skip(t,n-1),n)]"),
    ("List", "", Some("Zip"), "f(x,y) -> r_map2(x,y,|a,b| (a,b))"),
    ("list", "back", None, "f([],s,_) -> s; f([x,*t],s,g) -> f(t,g(x,s),g)"),
    ("List", "", Some("FoldRight"), "f(x,s,g) -> r_back(r_reverse(x,[]),s,g)"),
    ("List", "", Some("Swap"), "f(a,i,j) -> r_skip(a,i) is (
        [x,*] then r_skip(a,j) is ([y,*] then r_set(a,i,y).r_set(j,x) [] then a)
        [] then a)"),
    ("List", "", Some("Count"), "f(x,p) -> r_tally(x,p,0)"),
    ("List", "", Some("WithIndex"), "f(x) -> r_enumerate(x,0)"),
    ("list", "flatten", None, "f([],b) -> b; f([x,*t],b) -> f(t,b.r_append(x))"),
    ("List", "", Some("Flatten"), "f(x) -> r_flatten(x,[])"),
    ("List", "flat_map", Some("FlatMap"), "f(x,g) -> r_flat(x,g,[])"),
    ("U64", "zero", Some("Zero"), "f = U64(0)"),
    ("List", "", Some("Sum"), "f(x) -> x.r_fold(a.r_zero,|s,y|s+y)"),
    ("List", "", Some("TryFold"), "f([],s,_) -> Ok(s); f([x,*t],s,g) -> (n=g(s,x)? f(t,n,g))"),
    ("list", "collect", None, "f([],_,b) -> Ok(r_reverse(b,[])); f([x,*t],g,b) -> (y=g(x)? f(t,g,[y,*b]))"),
    ("List", "", Some("Attempt"), "f(a,g) -> r_collect(a,g,[])"),
    ("List", "", Some("TryEach"), "f!([],_) -> Ok({}); f!([x,*t],g!) -> (g!(x)? f!(t,g!))"),
    ("List", "all", Some("All"), "f([],_) -> True; f([x,*t],p) if p(x) then f(t,p); f(_,_) -> False"),
    ("Result", "", Some("TryMap"), "f(Ok(x),g) -> g(x); f(Error(e),_) -> Error(e)"),
    ("Result", "default", Some("OkOr"), "f(Ok(x),_) -> x; f(Error(_),y) -> y"),
    ("Bool", "choose", Some("Select"), "f(True,x,_) -> x; f(False,_,y) -> y"),
    ("List", "", Some("Min"), "f([]) -> Error(Empty); f([x,*t]) -> Ok(t.r_fold(x,|a,b| (b<a).r_choose(b,a)))"),
    ("List", "", Some("Max"), "f([]) -> Error(Empty); f([x,*t]) -> Ok(t.r_fold(x,|a,b| (b>a).r_choose(b,a)))"),
    ("Int", "positive", Some("OfNat"), "f(x) -> Pos(x)"),
    ("Nat", "", Some("ToNat"), "f(x) -> x"),
    ("Nat", "integer", Some("OfNat"), "f(x) -> Int.r_positive(x)"),
    ("Nat", "low", Some("Min"), "f(x,y) -> (x<=y).r_choose(x,y)"),
    ("List", "reversed", Some("Reverse"), "f(x) -> r_reverse(x,[])"),
    ("list", "copy_run", None, "f(a,b,i,n,d) -> (
        i<n & a.r_get(i) is Ok(x) else return b
        f(a,b.r_set(i+d,x),i+1,n,d))"),
    ("list", "merge_pair", None, "f(a,b,k,l,m,r,e) -> (
        l<m & a.r_get(l) is Ok(x) else return r_copy_run(a,b,r,e,0)
        r<e & a.r_get(r) is Ok(y) else return r_copy_run(a,b,l,m,e-m)
        if k(x)<=k(y) then f(a,b.r_set(l+r-m,x),k,l+1,m,r,e)
        else f(a,b.r_set(l+r-m,y),k,l,m,r+1,e))"),
    ("list", "merge_pass", None, "f(a,b,_,_,i) if i>=a.r_size() then b;
        f(a,b,k,w,i) -> (m=(i+w).r_low(a.r_size()) e=(m+w).r_low(a.r_size())
        f(a,r_merge_pair(a,b,k,i,m,m,e),k,w,e))"),
    ("list", "merge_runs", None, "f(a,_,_,w) if w>=a.r_size() then a;
        f(a,b,k,w) -> f(r_merge_pass(a,b,k,w,0),a,k,2*w)"),
    ("list", "merge_pairs", None, "f(a,b,k,i) -> (
        a.r_get(i) is Ok(x) & a.r_get(i+1) is Ok(y) else return b
        b=if k(x)>k(y) then b.r_set(i,y).r_set(i+1,x) else b f(a,b,k,i+2))"),
    ("list", "ordered", None, "f(a,k,d) -> (
        a is [x,y,*] else return True (k(x)>k(y))==d & f(a.r_skip(1),k,d))"),
    ("list", "merge_sort", None, "f(a,k) -> (a is [x,y,*] else return a d=k(x)>k(y)
        if r_ordered(a.r_skip(1),k,d) return (if d then a.r_reversed() else a)
        r_merge_runs(r_merge_pairs(a,a,k,0),a,k,2))"),
    ("List", "sort_on", Some("SortOn"), "f(a,k) -> r_merge_sort(a,k)"),
    ("List", "", Some("Sort"), "f(a) -> r_sort_on(a,|x| x)"),
    ("Nat", "high", Some("Max"), "f(x,y) -> (x<=y).r_choose(y,x)"),
    ("U64", "", Some("Min"), "f(U64(x),U64(y)) -> U64(x.r_low(y))"),
    ("U64", "", Some("Max"), "f(U64(x),U64(y)) -> U64(x.r_high(y))"),
    ("u8", "mod8", None, "f(Pos(n)) -> n%256; f(NegSucc(n)) -> 255-n%256"),
    ("u64", "mod64", None, "f(Pos(n)) -> n%18446744073709551616; f(NegSucc(n)) -> 18446744073709551615-n%18446744073709551616"),
    ("U8", "wrap_byte", Some("Wrap"), "f(x) -> U8(r_mod8(x.r_integer()))"),
    ("U64", "wrap64", Some("Wrap"), "f(x) -> U64(r_mod64(x.r_integer()))"),
    ("U8", "byte", Some("ToNat"), "f(U8(x)) -> x"),
    ("U64", "word", Some("ToNat"), "f(U64(x)) -> x"),
    ("U64", "", Some("OfNat"), "f(U64(x)) -> Int.r_positive(x)"),
    ("U16", "", Some("OfNat"), "f(U16(x)) -> Int.r_positive(x)"),
    ("U8", "", Some("OfNat"), "f(U8(x)) -> Int.r_positive(x)"),
    ("U64", "", Some("Wrap"), "f(x) -> U64(U8.r_byte(x))"),
    ("u16", "mod16", None, "f(Pos(n)) -> n%65536; f(NegSucc(n)) -> 65535-n%65536"),
    ("U16", "wrap16", Some("Wrap"), "f(x) -> U16(r_mod16(x.r_integer()))"),
    ("U16", "", Some("Wrap"), "f(x) -> U16(U8.r_byte(x))"),
    ("U16", "", Some("ToNat"), "f(U16(x)) -> x"),
    ("U16", "", Some("Min"), "f(U16(x),U16(y)) -> U16(x.r_low(y))"),
    ("U16", "", Some("Max"), "f(U16(x),U16(y)) -> U16(x.r_high(y))"),
    ("u32", "mod32", None, "f(Pos(n)) -> n%4294967296; f(NegSucc(n)) -> 4294967295-n%4294967296"),
    ("U32", "wrap32", Some("Wrap"), "f(x) -> U32(r_mod32(x.r_integer()))"),
    ("U32", "byte32", Some("Wrap"), "f(x) -> U32(U8.r_byte(x))"),
    ("U32", "dword", Some("ToNat"), "f(U32(x)) -> x"),
    ("U32", "", Some("OfNat"), "f(U32(x)) -> Int.r_positive(x)"),
    ("U32", "", Some("Min"), "f(U32(x),U32(y)) -> U32(x.r_low(y))"),
    ("U32", "", Some("Max"), "f(U32(x),U32(y)) -> U32(x.r_high(y))"),
    ("U64", "", Some("OfU32"), "f(x) -> U64(U32.r_dword(x))"),
    ("nat", "pow_into", None, "f(_,0,p) -> p; f(b,1,p) -> p*b; f(b,n,p) -> (x = (n%2==1).r_choose(p*b,p) f(b*b,n/2,x))"),
    ("Nat", "pow", None, "f(b,n) -> r_pow_into(b,n,1)"),
    ("U32", "rol", None, "f(U32(a),n) -> (x = a * 2.r_pow(n%32) U32(x%4294967296+x/4294967296))"),
    ("U32", "", Some("RotateRight"), "f(x,n) -> r_rol(x,32-n%32)"),
    ("U32", "shl32", Some("ShiftLeft"), "f(U32(a),n) if n<32 then r_wrap32(a*2.r_pow(n)); f(_,_) -> U32(0)"),
    ("U32", "shr32", Some("ShiftRight"), "f(U32(a),n) if n<32 then U32(a/2.r_pow(n)); f(_,_) -> U32(0)"),
    ("Nat", "", Some("ShiftLeft"), "f(x,n) -> x*2.r_pow(n)"),
    ("Nat", "", Some("ShiftRight"), "f(x,n) -> x/2.r_pow(n)"),
    ("U64", "", Some("ShiftLeft"), "f(U64(a),n) if n<64 then r_wrap64(a*2.r_pow(n)); f(_,_) -> U64(0)"),
    ("U64", "", Some("ShiftRight"), "f(U64(a),n) if n<64 then U64(a/2.r_pow(n)); f(_,_) -> U64(0)"),
    ("U16", "", Some("ShiftLeft"), "f(U16(a),n) if n<16 then r_wrap16(a*2.r_pow(n)); f(_,_) -> U16(0)"),
    ("U16", "", Some("ShiftRight"), "f(U16(a),n) if n<16 then U16(a/2.r_pow(n)); f(_,_) -> U16(0)"),
    ("U8", "", Some("ShiftLeft"), "f(U8(a),n) if n<8 then r_wrap_byte(a*2.r_pow(n)); f(_,_) -> U8(0)"),
    ("U8", "", Some("ShiftRight"), "f(U8(a),n) if n<8 then U8(a/2.r_pow(n)); f(_,_) -> U8(0)"),
    ("Str", "utf8", Some("ToUtf8"), "f(Str(x)) -> x"),
    ("List", "drop_while", None, "f([x,*t],p) if p(x) then f(t,p); f(x,_) -> x"),
    ("str", "between", None, "f(x,l,h) -> x.r_byte()>=l & x.r_byte()<=h"),
    ("str", "validate", None, "f([],0,_,_) -> True;
        f([0x00..0x7f,*t],0,_,_) -> f(t.r_drop_while(|x| x<0x80),0,128,191);
        f([0xc2..0xdf,*t],0,_,_) -> f(t,1,128,191);
        f([0xe0,*t],0,_,_) -> f(t,2,160,191);
        f([0xe1..0xec,*t],0,_,_) -> f(t,2,128,191);
        f([0xed,*t],0,_,_) -> f(t,2,128,159);
        f([0xee..0xef,*t],0,_,_) -> f(t,2,128,191);
        f([0xf0,*t],0,_,_) -> f(t,3,144,191);
        f([0xf1..0xf3,*t],0,_,_) -> f(t,3,128,191);
        f([0xf4,*t],0,_,_) -> f(t,3,128,143);
        f([x,*t],Succ(n),l,h) if r_between(x,l,h) then f(t,n,128,191);
        f(_,_,_,_) -> False"),
    ("Str", "is_ascii", Some("IsAscii"), "f(x) -> x.r_all(|y| y.r_byte() < 128)"),
    ("Str", "", Some("IsUtf8"), "f(x) -> r_validate(x,0,128,191)"),
    ("Str", "", Some("DecodeUtf8"), "f(x) if Str.r_is_ascii(x) then Ok(Str(x)); f(x) -> if r_validate(x,0,128,191) then Ok(Str(x)) else Error(NotUtf8)"),
    ("Str", "ascii", Some("FromAscii"), "f(x) if x.r_all(|y| y.r_byte() < 128) then Ok(Str(x)) else Error(NotAscii)"),
    ("str", "hex_digit", None, r#"f(x) -> "0123456789abcdef".r_utf8().r_get(x.r_byte()).r_default(0)"#),
    ("Str", "", Some("Hex"), "f(x) -> Str(x.r_flat_map(|b| [r_hex_digit(b/16),r_hex_digit(b%16)]))"),
    ("U8", "digit", None, "f(U8('0'..'9')) -> True; f(_) -> False"),
    ("nat", "decimal", None, "f([],n) -> Ok(n); f([x,*t],n) if x.r_digit() then f(t,n*10+(x.r_byte()-'0')); f(_,_) -> Error(Malformed)"),
    ("nat", "unsigned", None, "f([]) -> Error(Malformed); f(x) -> r_decimal(x,0)"),
    ("Nat", "", Some("FromUtf8"), "f(['+',*t]) -> r_unsigned(t); f(x) -> r_unsigned(x)"),
    ("F64", "", Some("Min"), "f(a,b) -> (a<=b).r_choose(a,b)"),
    ("F64", "", Some("Max"), "f(a,b) -> (a<=b).r_choose(b,a)"),
    ("F64", "", Some("Floor"), "f(x) -> integral64(x,Down)"),
    ("F64", "", Some("Sqrt"), "f(x) -> wrap64(sqrt_unpacked(binary64,unpack64(x)))"),
    ("F64", "", Some("Fixed"), r#"f(x,n) -> Str.r_ascii(fixed(binary64,unpack64(x),n)).r_default("")"#),
    ("F64", "float", Some("Round"), "f(n)
    if n < 0x10000000000000 then sub(wrap64(n + 0x4330000000000000), two_to_52)
    if n < 0x20000000000000 then wrap64(n + 0x4320000000000000)
    if n < 0x10000000000000000 then add(
      sub(wrap64(n / 0x100000000 + 0x4530000000000000), two_to_84),
      sub(wrap64(n % 0x100000000 + 0x4330000000000000), two_to_52),
    )
    else wrap64(round_pack(binary64, False, n, 3225))"),
    ("F64", "", Some("Round"), "f(Pos(n)) -> r_float(n); f(NegSucc(n)) -> neg(r_float(n+1))"),
    ("F64", "", Some("RoundWord"), "f(w) -> r_float(U64.r_word(w))"),
    ("F64", "", Some("RoundU32"), "f(w) -> r_float(U32.r_dword(w))"),
    ("F64", "", Some("IntegerPart"), "f(F64(w)) -> integer(binary64,U64.r_word(w),truncated64(F64(w)))"),
    ("Int", "negative", Some("IsNegative"), "f(Pos(_)) -> False; f(NegSucc(_)) -> True"),
    ("nat", "digits", None, "f(n,b) if n<10 then [U8.r_wrap_byte(n+'0'),*b] else f(n/10,[U8.r_wrap_byte(n%10+'0'),*b])"),
    ("nat", "written", None, "f(n) -> r_digits(n,[])"),
    ("Nat", "inspected", Some("Decimal"), r#"f(n) -> Str.r_ascii(r_written(n)).r_default("")"#),
    ("Int", "", Some("Decimal"), r#"f(Pos(n)) -> n.r_inspected(); f(NegSucc(n)) -> "-${n+1}""#),
    ("Int", "magnitude", Some("Abs"), "f(Pos(n)) -> n; f(NegSucc(n)) -> n+1"),
    ("Nat", "", Some("FromInt"), "f(n) -> if n.r_negative() then Error(Negative) else Ok(n.r_magnitude())"),
    ("Host", "exit!", Some("Exit"), "f!(_,s) -> system_exit!(s)"),
    ("Host", "args!", Some("Args"), "f!(_) -> arguments!(argument_count!({}),argument_byte!)"),
    ("Host", "", Some("PrintLines"), "f!(h,l) -> write_every_line!(h.stdout, [], l) is ( Ok(_) then {} Error(_) then h.r_exit!(1) )"),
    ("Host", "print!", Some("Print"), "f!(_,s) -> print_from!(s,U64.r_zero)"),
    ("Host", "", Some("Println"), "f!(h,s) -> h.r_print!(\"${s}\\n\")"),
    ("Host", "", Some("Eprintln"), "f!(h,s) -> (_=h.stderr.write!(\"${s}\\n\".r_utf8()) {})"),
    ("Host", "", Some("RunStdin"), "f!(h,g) -> (a=h.r_args!() b=h.stdin.read_all!() h.r_exit!(serve_stdin!(h.stdout,h.stderr,b,a,g)))"),
    ("Host", "", Some("TryRunStdin"), "f!(h,g) -> (a=h.r_args!() b=h.stdin.read_all!() h.r_exit!(try_serve_stdin!(h.stdout,h.stderr,b,a,g)))"),
    ("Host", "", Some("TryRun"), "f!(h,g) -> (args=h.r_args!() h.r_exit!(try_finish!(h.stdout,h.stderr,g({args}))))"),
    ("Host", "", Some("Run"), "f!(h,g) -> (args=h.r_args!() h.r_exit!(finish!(h.stdout,g({args}))))"),
    ("Str", "", Some("Size"), "f(Str(x)) -> x.r_size()"),
    ("Str", "", Some("Split"), "f(x,Str([])) -> [x]; f(Str(x),Str([y])) -> split_at_byte(x,y,[],[]); f(Str(x),Str([a,b,*t])) -> split_at_pair(x,a,b,t,[],[])"),
    ("list", "search", None, "f([],_,_) -> Error(Missing); f([x,*t],p,i) if p(x) then Ok(i) else f(t,p,i+1)"),
    ("List", "", Some("FindIndex"), "f(x,p) -> r_search(x,p,0)"),
    ("List", "some", Some("Any"), "f([],_) -> False; f([x,*t],p) -> p(x) | f(t,p)"),
    ("List", "", Some("Contains"), "f(x,y) -> x.r_some(|a| a==y)"),
    ("List", "", Some("Join"), "f(x,y) -> join_into(x,a.empty,y,False)"),
    ("Result", "is_ok", Some("IsOk"), "f(Ok(_)) -> True; f(Error(_)) -> False"),
    ("Result", "", Some("IsError"), "f(x) -> !r_is_ok(x)"),
    ("Result", "", Some("MapOk"), "f(Ok(x),g) -> Ok(g(x)); f(Error(e),_) -> Error(e)"),
    ("Result", "", Some("SetError"), "f(Ok(x),_) -> Ok(x); f(Error(_),e) -> Error(e)"),
    ("Stdin", "", Some("MapLines"), "f!(x,y,g) -> map_every_line!(x,y,g)"),
    ("Stdin", "", Some("FoldLines"), "f!(x,s,g) -> without_writing(fold_every_line!(x,s,g))"),
    ("Stdin", "", Some("ReadLines"), "f!(x) -> read_every_line!(x)"),
    ("Stdin", "", Some("ReadText"), "f!(x) -> read_everything_as_text!(x)"),
    ("Stdin", "", Some("ReadAll"), "f!(_) -> read_everything!(waiting_input,room(sized(input.size!())),longest_read,read_count)"),
    ("Stdout", "", Some("Write"), "f!(_,x) -> write_rest!(output,x,x.r_size())"),
];
