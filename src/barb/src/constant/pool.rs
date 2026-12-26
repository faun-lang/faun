//! Storage for a program's constants.
//!
//! Every constant is added through this module, which checks it against its
//! type or requires a value that was already checked. The pool is private to
//! the crate, and [`crate::Program`] passes it the matching type declarations.

use rustc_hash::FxHashMap as HashMap;

use num_bigint::BigUint;

use super::{
    Constant, ConstructionError, OwnedConstant, Value, checked, encode, write_natural, write_number,
};
use crate::budget::LimitExceeded;
use crate::index::Pool;
use crate::types::TypeInfo;
use crate::{ConstId, Range, TypeId};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Entry {
    owner: TypeId,
    bytes: Range,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ConstantPool {
    entries: Pool<ConstId, Entry>,
    bytes: Vec<u8>,
    /// The ID of each constant, by type and encoding, so equal constants are
    /// stored once.
    interned: HashMap<(TypeId, Box<[u8]>), ConstId>,
}

impl ConstantPool {
    pub(crate) fn ids(&self) -> impl Iterator<Item = ConstId> {
        self.entries.ids()
    }

    pub(crate) fn bytes(&self, id: ConstId) -> &[u8] {
        &self.bytes[self.entries[id].bytes.range()]
    }

    pub(crate) fn get<'a>(&'a self, types: TypeInfo<'a>, id: ConstId) -> Constant<'a> {
        Constant::new(types, self.entries[id].owner, self.bytes(id))
    }

    pub(crate) fn intern(
        &mut self,
        types: TypeInfo<'_>,
        owner: TypeId,
        value: &Value,
    ) -> Result<ConstId, ConstructionError> {
        checked::tree(types, owner, value)?;
        Ok(self.intern_with(owner, |out| encode(types, owner, value, out)))
    }

    pub(crate) fn number(
        &mut self,
        types: TypeInfo<'_>,
        owner: TypeId,
        value: u64,
    ) -> Result<ConstId, ConstructionError> {
        checked::natural(types, owner)?;
        Ok(self.intern_with(owner, |out| write_number(value, out)))
    }

    pub(crate) fn natural(
        &mut self,
        types: TypeInfo<'_>,
        owner: TypeId,
        value: &BigUint,
    ) -> Result<ConstId, ConstructionError> {
        checked::natural(types, owner)?;
        Ok(self.intern_with(owner, |out| write_natural(value, out)))
    }

    pub(crate) fn byte_spine(
        &mut self,
        types: TypeInfo<'_>,
        owner: TypeId,
        bytes: &[u8],
    ) -> Result<ConstId, ConstructionError> {
        checked::byte_spine(types, owner)?;
        let count = u64::try_from(bytes.len()).map_err(|_| LimitExceeded::ValueSize)?;
        Ok(self.intern_with(owner, |out| {
            write_number(count, out);
            for &byte in bytes {
                write_number(u64::from(byte), out);
            }
        }))
    }

    /// Returns the constant `id` as a value of the type `owner`. The two types
    /// must have the same constructors and fields, so that the encoding is
    /// valid for both.
    pub(crate) fn retyped(&mut self, id: ConstId, owner: TypeId) -> ConstId {
        let bytes = self.bytes(id).to_vec();
        self.intern_with(owner, |out| out.extend_from_slice(&bytes))
    }

    pub(crate) fn intern_owned(&mut self, value: &OwnedConstant) -> ConstId {
        self.intern_with(value.owner(), |out| out.extend_from_slice(value.encoded()))
    }

    /// Returns the ID of `value` if it is already in the pool.
    pub(crate) fn find_owned(&self, value: &OwnedConstant) -> Option<ConstId> {
        let key = (value.owner(), Box::from(value.encoded()));
        self.interned.get(&key).copied()
    }

    fn intern_with(&mut self, owner: TypeId, write: impl FnOnce(&mut Vec<u8>)) -> ConstId {
        let start = self.bytes.len();
        write(&mut self.bytes);
        let key = (owner, Box::from(&self.bytes[start..]));
        if let Some(&id) = self.interned.get(&key) {
            self.bytes.truncate(start);
            return id;
        }
        let id = self.entries.push(Entry {
            owner,
            bytes: Range::of(start, self.bytes.len() - start),
        });
        self.interned.insert(key, id);
        id
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::model::TypeDefinition;
    use crate::{Ctor, CtorId, Symbol, Type};

    #[test]
    fn encodes_constants_from_declarations() {
        let mut types = Pool::default();
        let nat = types.push(Type {
            name: Symbol::at(0),
            display: crate::model::TypeDisplay::Declaration,
            chained: false,
            definition: TypeDefinition::Declared,
        });
        let mut ctors = Pool::default();
        // The natural's successor is declared first. The encoding must not
        // depend on names or order.
        for fields in [Range::of(0, 1), Range::EMPTY] {
            ctors.push(Ctor {
                name: Symbol::at(0),
                owner: nat,
                fields,
                details: Range::EMPTY,
            });
        }
        let fields = [nat];
        types[nat].definition =
            TypeInfo::new(&types, &ctors, &fields).definition(nat, Range::of(0, 2));
        let types = TypeInfo::new(&types, &ctors, &fields);
        let mut pool = ConstantPool::default();
        let zero = pool.number(types, nat, 0).unwrap();
        assert_eq!(pool.get(types, zero).constructor(), CtorId::at(1));
        let one = pool.number(types, nat, 1).unwrap();
        assert_eq!(pool.bytes(one), &[1]);
        assert_eq!(pool.get(types, one).constructor(), CtorId::at(0));
    }
}
