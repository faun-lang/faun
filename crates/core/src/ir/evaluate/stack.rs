//! The frame slots of the activations that have not returned.
//!
//! Each activation's slots lie below every earlier one's, and no address is
//! used twice, so a read through the address of a slot whose function has
//! returned is an error. So is a read of a byte that nothing wrote since its
//! slot's operation last ran.

use super::Error;

#[derive(Debug)]
pub(super) struct Stack {
    lowest: u64,
    activations: Vec<Activation>,
}

#[derive(Debug)]
struct Activation {
    base: u64,
    bytes: Vec<u8>,
    written: Vec<bool>,
}

/// Slots are aligned to at most a word, which is at most eight bytes.
const ALIGNMENT: u64 = 8;

impl Stack {
    /// A stack whose first activation ends at `top`.
    pub(super) const fn new(top: u64) -> Self {
        Self {
            lowest: top,
            activations: Vec::new(),
        }
    }

    /// Where the lowest slot ever reserved begins: no other memory lies at
    /// or above it.
    pub(super) const fn lowest(&self) -> u64 {
        self.lowest
    }

    /// The base of `bytes` of slots for a new activation, which must lie at
    /// or above `floor`.
    pub(super) fn push(&mut self, bytes: u32, floor: u64) -> Result<u64, Error> {
        let base = if bytes == 0 {
            self.lowest
        } else {
            self.lowest
                .checked_sub(u64::from(bytes))
                .map(|base| base & !(ALIGNMENT - 1))
                .filter(|&base| base >= floor)
                .ok_or(Error::SizeLimit)?
        };
        let len = usize::try_from(bytes).map_err(|_| Error::SizeLimit)?;
        self.lowest = base;
        self.activations.push(Activation {
            base,
            bytes: vec![0; len],
            written: vec![false; len],
        });
        Ok(base)
    }

    pub(super) fn pop(&mut self) {
        self.activations.pop();
    }

    /// Say that nothing has written the `len` bytes at `address`.
    pub(super) fn forget(&mut self, address: u64, len: usize) -> Result<(), Error> {
        let (at, range) = self.find(address, len)?;
        self.activations[at].written[range].fill(false);
        Ok(())
    }

    pub(super) fn read(&self, address: u64, len: usize) -> Result<&[u8], Error> {
        let (at, range) = self.find(address, len)?;
        let activation = &self.activations[at];
        if !activation.written[range.clone()]
            .iter()
            .all(|&written| written)
        {
            return Err(Error::InvalidMemory);
        }
        Ok(&activation.bytes[range])
    }

    pub(super) fn write(&mut self, address: u64, bytes: &[u8]) -> Result<(), Error> {
        let (at, range) = self.find(address, bytes.len())?;
        let activation = &mut self.activations[at];
        activation.bytes[range.clone()].copy_from_slice(bytes);
        activation.written[range].fill(true);
        Ok(())
    }

    /// The activation whose slots hold all `len` bytes at `address`, and
    /// where they lie among them.
    fn find(&self, address: u64, len: usize) -> Result<(usize, std::ops::Range<usize>), Error> {
        // Bases fall from the first activation to the last.
        let at = self
            .activations
            .partition_point(|activation| activation.base > address);
        let activation = self.activations.get(at).ok_or(Error::InvalidMemory)?;
        let start = usize::try_from(address - activation.base).map_err(|_| Error::InvalidMemory)?;
        let end = start
            .checked_add(len)
            .filter(|&end| end <= activation.bytes.len())
            .ok_or(Error::InvalidMemory)?;
        Ok((at, start..end))
    }
}
