//! Constant objects. They have fixed addresses, so code refers to them with
//! plain numbers. Their reference counts start high enough to never matter.
use crate::ssa::{Elem, Kind};

pub(crate) const DATA: u64 = 0x2000_0000;
const FIXED: u64 = 0x4000_0000;
/// The buffer of every empty list, which is the first object.
pub(crate) const EMPTY: u64 = DATA;

pub(crate) struct Image {
    pub(crate) words: Vec<u64>,
}

impl Image {
    pub(crate) fn new() -> Self {
        Self {
            words: vec![FIXED | 0xffff << 48, 0, 0, 0],
        }
    }

    fn here(&self) -> u64 {
        DATA + 8 * self.words.len() as u64
    }

    pub(crate) fn cell(&mut self, tag: u32, fields: &[(u64, Kind)]) -> u64 {
        let at = self.here();
        let size = fields.len() as u64;
        self.words.push(FIXED | u64::from(tag) << 32 | size << 48);
        // Its fields are constants too, so releasing it has nothing to do.
        self.words.push(0);
        self.words.extend(fields.iter().map(|f| f.0));
        at
    }

    /// A list from the bytes of its elements.
    pub(crate) fn list(&mut self, elem: Elem, count: u64, bytes: &[u8]) -> u64 {
        let at = self.here();
        self.words.push(FIXED | 0xffff << 48);
        self.words.push(elem.0);
        self.words.push(count);
        self.words.push(count);
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.words.push(u64::from_le_bytes(word));
        }
        at
    }

    /// A natural of at least 2^63, as a tagged word.
    pub(crate) fn natural(&mut self, limbs: &[u64]) -> u64 {
        let at = self.here();
        self.words.push(FIXED | 0xfffe << 48);
        self.words.push(limbs.len() as u64);
        self.words.extend(limbs);
        at | 1 << 63
    }
}
