use barb::{ByteKey, CtorId, Expr, ExprId, FnId, Range, Search, SearchKey};

use super::{
    Binary, BufferPosition, BufferSlice, Class, Fact, Locals, LoweredValue, Lowering, Relation,
    ValueId,
};
use crate::ir::{
    Builder, Direction,
    block::{Block, BlockKind, Match},
};

impl Lowering<'_> {
    pub(super) fn ascii_built(&self, expr: ExprId, statics: &[Option<Fact>]) -> bool {
        if self.word_bytes < 4 {
            return false;
        }
        let Expr::Call(function, _) = self.barb.expr(expr) else {
            return false;
        };
        let ty = self.barb.function(function).result;
        if !self.is_byte_sequence(ty) {
            return false;
        }
        self.facts.writes_ascii(self.barb, expr, |seed, empty| {
            matches!(statics[seed.0.index()], Some(Fact::Ascii))
                || statics[seed.0.index()]
                    .as_ref()
                    .and_then(Fact::bytes)
                    .is_some_and(|known| self.barb.constant(known.value).constructor() == empty)
        })
    }

    // Skips the bytes before the first match of a search loop. The original
    // loop still handles the match and the end of the list, including any
    // effects there.
    pub(super) fn skip_misses(
        &self,
        b: &mut Builder,
        id: FnId,
        locals: &mut [Option<LoweredValue>],
    ) {
        let Some(&ty) = self.barb.params(id).first() else {
            return;
        };
        if self.word_bytes < 4 || !self.is_byte_sequence(ty) {
            return;
        }
        let Some(search) = self.facts.search(self.barb, id) else {
            return;
        };
        let Some((matching, key, count)) = search_operands(b, &search, locals) else {
            return;
        };
        let Some(seq) = &locals[0] else {
            return;
        };
        let (run, leaves) = (b.list_slice(seq.values()), seq.leaves());
        let shape = self.sequence_shape(b, ty);
        let at = b.buffer_at(BufferPosition::new(run.buffer, run.start), shape);
        let skip = b
            .block(Block::new(BlockKind::Find(matching)), &[at, run.len, key])
            .expect("a search returns an index");
        if let (Some(at), Some(count)) = (search.counter, count) {
            locals[at] = Some(LoweredValue::One(counted(b, count, skip)));
        }
        let start = b.binary_at(Class::Word, Binary::Add, run.start, skip);
        let len = b.binary_at(Class::Word, Binary::Sub, run.len, skip);
        locals[0] = Some(LoweredValue::list(
            leaves,
            b.list_form(run.buffer),
            BufferSlice { start, len, ..run },
        ));
    }

    pub(super) fn byte_limit_test(
        &self,
        b: &mut Builder,
        function: FnId,
        args: Range,
        locals: &Locals,
    ) -> Option<LoweredValue> {
        let &[ty] = self.barb.params(function) else {
            return None;
        };
        if self.word_bytes < 4 || !self.is_byte_sequence(ty) {
            return None;
        }
        let limit = self.facts.byte_limit(self.barb, function)?;
        let &[arg] = self.barb.atoms(args) else {
            return None;
        };
        let values = locals[arg.0.index()].as_ref()?.values();
        let run = b.list_slice(values);
        let shape = self.sequence_shape(b, ty);
        if b.constant_value(run.len) == Some(1) && self.element_classes(ty) == [Class::fixed(8)] {
            let byte = b.buffer_field(
                Class::fixed(8),
                shape,
                BufferPosition::new(run.buffer, run.start),
                0,
            );
            let bound = b.constant(Class::fixed(8), limit);
            let yes = b.compare(Relation::Less, byte, bound);
            return Some(LoweredValue::One(b.convert(Class::fixed(1), yes)));
        }
        if b.constant_value(run.len)
            .is_some_and(|n| n < self.word_bytes)
        {
            return None;
        }
        let at = b.buffer_at(BufferPosition::new(run.buffer, run.start), shape);
        let max = b.constant(Class::fixed(8), limit - 1);
        let index = b
            .block(
                Block::new(BlockKind::Find(Match::Above)),
                &[at, run.len, max],
            )
            .expect("a search returns an index");
        let yes = b.compare(Relation::Equal, index, run.len);
        Some(LoweredValue::One(b.convert(Class::fixed(1), yes)))
    }

    pub(super) fn ascii_test(
        &self,
        expr: ExprId,
        function: FnId,
        args: Range,
        statics: &[Option<Fact>],
    ) -> Option<CtorId> {
        let &[arg] = self.barb.atoms(args) else {
            return None;
        };
        self.facts.all_below_result(
            self.barb,
            function,
            expr,
            matches!(statics[arg.0.index()], Some(Fact::Ascii)),
        )
    }
}

/// Returns the search counter `count` plus the `skip` bytes that were passed
/// over, in the counter's class.
fn counted(b: &mut Builder, count: ValueId, skip: ValueId) -> ValueId {
    let class = b.class(count);
    if class == Class::Natural {
        let skip = b.convert(class, skip);
        return b.binary(Binary::Add, count, skip);
    }
    let value = b.convert(Class::Word, count);
    let total = b.binary(Binary::Add, value, skip);
    b.convert(class, total)
}

/// Returns how a search matches a byte, the byte it compares with, and the
/// counter of misses if it has one.
///
/// The byte must fit in eight bits, and the counter must be a number.
fn search_operands(
    b: &mut Builder,
    search: &Search,
    locals: &[Option<LoweredValue>],
) -> Option<(Match, ValueId, Option<ValueId>)> {
    let count = match search.counter.and_then(|at| locals[at].as_ref()) {
        None => None,
        Some(&LoweredValue::One(count))
            if b.class(count) == Class::Natural || b.class(count).fits(Class::Word, b.word()) =>
        {
            Some(count)
        }
        Some(_) => return None,
    };
    let (matching, key) = match search.key {
        SearchKey::Among(set) => {
            let (matching, byte) = Match::among(set);
            (matching, b.constant(Class::fixed(8), u64::from(byte)))
        }
        SearchKey::Parameter(at) => {
            let key = byte_key(b, ByteKey::Parameter(at), locals)?;
            (Match::Equal, key)
        }
        SearchKey::Pair([first, second]) => {
            let first = byte_key(b, first, locals)?;
            let second = byte_key(b, second, locals)?;
            let second = b.convert(Class::Word, second);
            let second = b.shift(Class::Word, Direction::Up, second, 8);
            let both = b.binary(Binary::Or, second, first);
            (Match::Pair, b.convert(Class::fixed(16), both))
        }
    };
    Some((matching, key, count))
}

/// Returns the byte that a search compares with, if its parameter is stored
/// as a byte.
fn byte_key(b: &mut Builder, key: ByteKey, locals: &[Option<LoweredValue>]) -> Option<ValueId> {
    match key {
        ByteKey::Literal(byte) => Some(b.constant(Class::fixed(8), u64::from(byte))),
        ByteKey::Parameter(at) => match locals[at] {
            Some(LoweredValue::One(key)) if b.class(key).fits(Class::fixed(8), b.word()) => {
                Some(key)
            }
            _ => None,
        },
    }
}
