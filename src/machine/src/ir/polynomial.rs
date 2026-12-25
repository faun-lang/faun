//! Polynomials whose coefficients are bits, which cyclic redundancy checks
//! divide by.

/// The divisor of a cyclic redundancy check that takes the lowest bit of each
/// byte first.
///
/// Its 64 bits are the coefficients below `x^64`, whose own coefficient is one.
/// The lowest bit is the coefficient of `x^63`. A register of the check holds a
/// remainder in the same order.
///
/// A shorter check has the same form. CRC-32 divides by `0xedb88320`, whose
/// upper half is zero, and the upper half of its register stays zero as well.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Polynomial(u64);

impl Polynomial {
    /// Returns `None` for zero, because dividing by `x^64` only drops bits.
    #[must_use]
    pub const fn new(bits: u64) -> Option<Self> {
        if bits == 0 { None } else { Some(Self(bits)) }
    }

    #[must_use]
    pub const fn bits(self) -> u64 {
        self.0
    }

    /// Returns the remainder of `register` times `x`.
    const fn times_x(self, register: u64) -> u64 {
        let carry = if register & 1 == 1 { self.0 } else { 0 };
        (register >> 1) ^ carry
    }

    /// Returns the register of a check after it takes `byte`.
    #[must_use]
    pub fn after(self, register: u64, byte: u8) -> u64 {
        (0..8).fold(register ^ u64::from(byte), |register, _| {
            self.times_x(register)
        })
    }

    /// Returns the remainder of `x^exponent`.
    #[must_use]
    pub fn power(self, exponent: u32) -> u64 {
        const ONE: u64 = 1 << 63;
        (0..exponent).fold(ONE, |register, _| self.times_x(register))
    }

    /// Returns the low 64 bits of the inverse of the divisor, with the
    /// coefficient of `x^64` as the lowest bit.
    ///
    /// The low 64 bits of a carryless product of this and a register are the
    /// quotient of that register times `x^64`.
    #[must_use]
    pub fn inverse(self) -> u64 {
        let divisor = self.0 << 1 | 1;
        let mut left: u64 = 1;
        let mut inverse = 0;
        for bit in 0..64 {
            if left >> bit & 1 == 1 {
                inverse |= 1 << bit;
                left ^= divisor << bit;
            }
        }
        inverse
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const CRC_32: Polynomial = Polynomial(0xedb8_8320);
    const CRC_64: Polynomial = Polynomial(0xc96c_5795_d787_0f42);

    fn check(polynomial: Polynomial, initial: u64) -> u64 {
        let digits = b"123456789".iter();
        digits.fold(initial, |register, &byte| polynomial.after(register, byte)) ^ initial
    }

    fn product(left: u64, right: u64) -> u128 {
        (0..64)
            .filter(|bit| left >> bit & 1 == 1)
            .fold(0, |sum, bit| sum ^ u128::from(right) << bit)
    }

    #[test]
    fn agrees_with_published_checks() {
        assert_eq!(check(CRC_32, 0xffff_ffff), 0xcbf4_3926);
        assert_eq!(check(CRC_64, u64::MAX), 0x995d_c9bb_df19_39fa);
    }

    #[test]
    fn a_power_moves_a_register_past_zeros() {
        for polynomial in [CRC_32, CRC_64] {
            // The register that holds x^7 becomes x^15 after a byte.
            assert_eq!(
                polynomial.after(polynomial.power(7), 0),
                polynomial.power(15)
            );
            assert_eq!(
                polynomial.after(polynomial.power(500), 0),
                polynomial.power(508)
            );
        }
    }

    #[test]
    fn the_inverse_divides_in_two_products() {
        for polynomial in [CRC_32, CRC_64] {
            let register = 0x0123_4567_89ab_cdef;
            let quotient = product(register, polynomial.inverse()) as u64;
            let remainder = (product(quotient, polynomial.bits()) >> 63) as u64;
            let expected = (0..8).fold(register, |register, _| polynomial.after(register, 0));
            assert_eq!(remainder, expected);
        }
    }
}
