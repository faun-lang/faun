//! Reads and writes types in a snapshot of the library. A compound type is
//! written once, after its children. Later uses refer to it by its position
//! among the compound types.
//!
//! Positions belong to one snapshot. They don't depend on the order in which
//! the compiler interned its types.

use super::{Arrow, HashMap, Repr, Symbol, Ty, View};
use serde::{Deserialize, Deserializer, Serialize, Serializer};
use std::cell::RefCell;

#[derive(Default)]
struct Table {
    written: HashMap<Ty, usize>,
    read: Vec<Ty>,
}

// Serde reads and writes nested types with separate trait calls on one thread.
// The calls have no parameter for the table, so it is a thread-local.
thread_local! {
    static TABLE: RefCell<Option<Table>> = const { RefCell::new(None) };
}

impl Ty {
    pub(crate) fn in_snapshot<T>(visit: impl FnOnce() -> T) -> T {
        struct Restore(Option<Table>);

        impl Drop for Restore {
            fn drop(&mut self) {
                TABLE.set(self.0.take());
            }
        }

        let _restore = Restore(TABLE.replace(Some(Table::default())));
        visit()
    }
}

#[derive(Serialize, Deserialize)]
enum Wire {
    Var(u32),
    Rigid(u32),
    Named(Symbol, Vec<Ty>),
    Function(Vec<Ty>, Arrow, Ty),
    Variants(Vec<(Symbol, Vec<Ty>)>, Option<Ty>),
    Record(Vec<(Symbol, Ty)>, Option<Ty>),
    Tuple(Vec<Ty>),
    Earlier(usize),
}

impl Serialize for Ty {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let earlier = TABLE.with_borrow(|table| table.as_ref()?.written.get(self).copied());
        if let Some(index) = earlier {
            return Wire::Earlier(index).serialize(serializer);
        }
        let wire = match self.view() {
            View::Var(index) => Wire::Var(index),
            View::Rigid(index) => Wire::Rigid(index),
            View::Named(name, arguments) => Wire::Named(name, arguments.to_vec()),
            View::Function(parameters, result) => {
                Wire::Function(parameters.to_vec(), self.arrow(), result)
            }
            View::Variants(tags, tail) => Wire::Variants(
                tags.iter()
                    .map(|(name, fields)| (*name, fields.to_vec()))
                    .collect(),
                tail,
            ),
            View::Record(fields, tail) => Wire::Record(fields.to_vec(), tail),
            View::Tuple(members) => Wire::Tuple(members.to_vec()),
        };
        let result = wire.serialize(serializer)?;
        if let Repr::Interned(_) = self.0 {
            TABLE.with_borrow_mut(|table| {
                if let Some(table) = table {
                    let index = table.written.len();
                    table.written.insert(*self, index);
                }
            });
        }
        Ok(result)
    }
}

impl<'de> Deserialize<'de> for Ty {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let ty = match Wire::deserialize(deserializer)? {
            Wire::Earlier(index) => {
                return TABLE
                    .with_borrow(|table| table.as_ref()?.read.get(index).copied())
                    .ok_or_else(|| serde::de::Error::custom("unknown type in library snapshot"));
            }
            Wire::Var(index) => Self::var(index),
            Wire::Rigid(index) => Self::rigid(index),
            Wire::Named(name, arguments) => Self::named(name, arguments),
            Wire::Function(parameters, arrow, result) => Self::function(parameters, arrow, result),
            Wire::Variants(tags, tail) => Self::variants(tags, tail),
            Wire::Record(fields, tail) => Self::record(fields, tail),
            Wire::Tuple(members) => Self::tuple(members),
        };
        if let Repr::Interned(_) = ty.0 {
            TABLE.with_borrow_mut(|table| {
                if let Some(table) = table {
                    table.read.push(ty);
                }
            });
        }
        Ok(ty)
    }
}

#[cfg(test)]
mod tests {
    use super::{Ty, Wire};

    #[test]
    fn repeated_types_share_only_within_one_snapshot() {
        let pair = Ty::tuple(vec![Ty::var(0), Ty::var(1)]);
        let nested = Ty::tuple(vec![pair, pair]);
        let types = [nested, pair, nested];
        let plain = postcard::to_allocvec(&types).unwrap();
        let bytes = Ty::in_snapshot(|| postcard::to_allocvec(&types)).unwrap();
        assert!(bytes.len() < plain.len());
        let read: [Ty; 3] = Ty::in_snapshot(|| postcard::from_bytes(&bytes)).unwrap();
        assert_eq!(read, types);
        let missing = postcard::to_allocvec(&Wire::Earlier(0)).unwrap();
        assert!(Ty::in_snapshot(|| postcard::from_bytes::<Ty>(&missing)).is_err());
        assert_eq!(postcard::to_allocvec(&types).unwrap(), plain);
    }
}
