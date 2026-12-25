//! Parts of a library snapshot that are read only once something asks for
//! them, since a program uses little of its library.

use serde::{Deserialize, Deserializer, Serialize, Serializer, de::DeserializeOwned};
use std::cell::OnceCell;
use std::ops::{Deref, DerefMut};

use crate::check::Ty;

/// A value that a snapshot holds as bytes of its own. One that did not come
/// from a snapshot is held as it is.
#[derive(Clone)]
pub struct Deferred<T> {
    /// Empty where the value was made or changed since.
    written: &'static [u8],
    read: OnceCell<T>,
}

impl<T> Deferred<T> {
    /// Whether the value was made here, or something has asked for it.
    pub(crate) fn is_read(&self) -> bool {
        self.read.get().is_some()
    }
}

impl<T: Default> Default for Deferred<T> {
    fn default() -> Self {
        T::default().into()
    }
}

impl<T> From<T> for Deferred<T> {
    fn from(value: T) -> Self {
        Self {
            written: &[],
            read: OnceCell::from(value),
        }
    }
}

impl<T: DeserializeOwned> Deref for Deferred<T> {
    type Target = T;

    fn deref(&self) -> &T {
        self.read.get_or_init(|| {
            Ty::in_snapshot(|| postcard::from_bytes(self.written))
                .expect("the compiler that wrote a snapshot reads its parts")
        })
    }
}

impl<T: DeserializeOwned> DerefMut for Deferred<T> {
    fn deref_mut(&mut self) -> &mut T {
        let _: &T = self;
        self.written = &[];
        self.read.get_mut().expect("the value was just read")
    }
}

impl<T: DeserializeOwned + std::fmt::Debug> std::fmt::Debug for Deferred<T> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        T::fmt(self, f)
    }
}

impl<T: DeserializeOwned> Deferred<T> {
    pub fn iter<'a>(&'a self) -> <&'a T as IntoIterator>::IntoIter
    where
        &'a T: IntoIterator,
    {
        (&**self).into_iter()
    }

    pub fn iter_mut<'a>(&'a mut self) -> <&'a mut T as IntoIterator>::IntoIter
    where
        &'a mut T: IntoIterator,
    {
        (&mut **self).into_iter()
    }
}

impl<'a, T: DeserializeOwned> IntoIterator for &'a Deferred<T>
where
    &'a T: IntoIterator,
{
    type Item = <&'a T as IntoIterator>::Item;
    type IntoIter = <&'a T as IntoIterator>::IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a, T: DeserializeOwned> IntoIterator for &'a mut Deferred<T>
where
    &'a mut T: IntoIterator,
{
    type Item = <&'a mut T as IntoIterator>::Item;
    type IntoIter = <&'a mut T as IntoIterator>::IntoIter;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

impl<T: Serialize + DeserializeOwned> Serialize for Deferred<T> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        if !self.written.is_empty() {
            return serializer.serialize_bytes(self.written);
        }
        let written = Ty::in_snapshot(|| postcard::to_allocvec::<T>(self))
            .map_err(serde::ser::Error::custom)?;
        serializer.serialize_bytes(&written)
    }
}

impl<T> Deserialize<'static> for Deferred<T> {
    fn deserialize<D: Deserializer<'static>>(deserializer: D) -> Result<Self, D::Error> {
        Ok(Self {
            written: <&'static [u8]>::deserialize(deserializer)?,
            read: OnceCell::new(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::Deferred;

    #[test]
    fn a_part_is_read_when_used_and_written_again_when_changed() {
        let whole: Deferred<Vec<u32>> = vec![1, 2].into();
        let bytes: &'static [u8] = postcard::to_allocvec(&whole).unwrap().leak();
        let mut part: Deferred<Vec<u32>> = postcard::from_bytes(bytes).unwrap();
        assert!(!part.is_read());
        assert_eq!(postcard::to_allocvec(&part).unwrap(), bytes);
        assert_eq!(*part, [1, 2]);
        assert!(part.is_read());
        part.push(3);
        let changed = postcard::to_allocvec(&part).unwrap().leak();
        let part: Deferred<Vec<u32>> = postcard::from_bytes(changed).unwrap();
        assert_eq!(*part, [1, 2, 3]);
    }
}
