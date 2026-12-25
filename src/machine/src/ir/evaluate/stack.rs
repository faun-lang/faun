//! The frame slots of the calls that have not returned.
//!
//! Each call's slots are at lower addresses than those of every earlier call,
//! and no address is used twice. Reading a slot whose function has returned is
//! therefore an error. Reading a byte that nothing has written since its slot
//! was last created is an error too.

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
    /// Creates a stack whose first activation ends at `top`.
    pub(super) const fn new(top: u64) -> Self {
        Self {
            lowest: top,
            activations: Vec::new(),
        }
    }

    /// Returns the lowest address ever used by a slot. No other memory is at or
    /// above it.
    pub(super) const fn lowest(&self) -> u64 {
        self.lowest
    }

    /// Reserves `bytes` of slots for a new activation and returns their base.
    /// Fails if that would be below `floor`.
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

    /// Marks `len` bytes at `address` as unwritten.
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

    /// Finds the activation whose slots contain all `len` bytes at `address`,
    /// and their range within its bytes.
    fn find(&self, address: u64, len: usize) -> Result<(usize, std::ops::Range<usize>), Error> {
        // Later activations have lower bases, so the list is sorted in reverse.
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
