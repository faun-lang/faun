//! `F32` and `F64`. A program that has none never makes one.

use super::{Entry, Slot, Types, entry, value};
use crate::program::{Float, Ty, Word};

fn a_float(types: &mut Types<'_>) -> Option<Ty> {
    let float = types.palette.floats.then(|| types.float())?;
    Some(Ty::Float(float))
}

fn unary(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    matches!(wanted, Ty::Float(_)).then(|| vec![value(wanted)])
}

fn binary(wanted: &Ty, _: &mut Types<'_>) -> Option<Vec<Slot>> {
    matches!(wanted, Ty::Float(_)).then(|| vec![value(wanted), value(wanted)])
}

/// An operand of another type, for a float of either width.
fn converted(wanted: &Ty, from: &Ty) -> Option<Vec<Slot>> {
    matches!(wanted, Ty::Float(_)).then(|| vec![value(from)])
}

/// An operand of another type, for this float alone.
fn converted_to(wanted: &Ty, to: Float, from: &Ty) -> Option<Vec<Slot>> {
    (*wanted == Ty::Float(to)).then(|| vec![value(from)])
}

/// What is asked of one float.
fn asked(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let float = (*wanted == Ty::Bool).then(|| a_float(types)).flatten()?;
    Some(vec![value(&float)])
}

fn compared(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let float = (*wanted == Ty::Bool).then(|| a_float(types)).flatten()?;
    Some(vec![value(&float), value(&float)])
}

fn written(wanted: &Ty, types: &mut Types<'_>) -> Option<Vec<Slot>> {
    let float = (*wanted == Ty::Str).then(|| a_float(types)).flatten()?;
    Some(vec![value(&float), Slot::Value(Ty::Nat)])
}

const fn bits_of(float: Float) -> Ty {
    Ty::Word(match float {
        Float::F32 => Word::U32,
        Float::F64 => Word::U64,
    })
}

pub(super) const ENTRIES: &[Entry] = &[
    entry("({0} + {1})", binary),
    entry("({0} - {1})", binary),
    entry("({0} * {1})", binary),
    entry("({0} / {1})", binary),
    entry("{0}.min({1})", binary),
    entry("{0}.max({1})", binary),
    entry("{0}.copy_sign({1})", binary),
    entry("{0}.fma({1}, {2})", |wanted, _| {
        matches!(wanted, Ty::Float(_)).then(|| vec![value(wanted), value(wanted), value(wanted)])
    }),
    entry("(-{0})", unary),
    entry("{0}.abs()", unary),
    entry("{0}.sqrt()", unary),
    entry("{0}.floor()", unary),
    entry("{0}.ceil()", unary),
    entry("{0}.truncate()", unary),
    entry("{0}.round()", unary),
    entry("{0}.round_even()", unary),
    entry("{0}.sin()", |wanted, _| {
        converted_to(wanted, Float::F64, wanted)
    }),
    entry("{0}.cos()", |wanted, _| {
        converted_to(wanted, Float::F64, wanted)
    }),
    entry("{T}.of_bits({0})", |wanted, _| match wanted {
        Ty::Float(float) => Some(vec![Slot::Value(bits_of(*float))]),
        _ => None,
    }),
    entry("{T}.round_of_nat({0})", |wanted, _| {
        converted(wanted, &Ty::Nat)
    }),
    entry("{T}.round_of_int({0})", |wanted, _| {
        converted(wanted, &Ty::Int)
    }),
    entry("{T}.of_u8({0})", |wanted, _| {
        converted(wanted, &Ty::Word(Word::U8))
    }),
    entry("{T}.of_u16({0})", |wanted, _| {
        converted(wanted, &Ty::Word(Word::U16))
    }),
    entry("{T}.round_of_u32({0})", |wanted, _| {
        converted(wanted, &Ty::Word(Word::U32))
    }),
    entry("{T}.round_of_u64({0})", |wanted, _| {
        converted(wanted, &Ty::Word(Word::U64))
    }),
    entry("{T}.from_nat({0}).ok_or({1})", |wanted, _| {
        matches!(wanted, Ty::Float(_)).then(|| vec![Slot::Value(Ty::Nat), value(wanted)])
    }),
    entry("{T}.from_str({0}).ok_or({1})", |wanted, _| {
        matches!(wanted, Ty::Float(_)).then(|| vec![Slot::Value(Ty::Str), value(wanted)])
    }),
    entry("F64.of_f32({0})", |wanted, _| {
        converted_to(wanted, Float::F64, &Ty::Float(Float::F32))
    }),
    entry("F32.round_of_f64({0})", |wanted, _| {
        converted_to(wanted, Float::F32, &Ty::Float(Float::F64))
    }),
    entry("{0}.to_bits()", |wanted, types| {
        let float = types.palette.floats.then(|| types.float())?;
        (*wanted == bits_of(float)).then(|| vec![Slot::Value(Ty::Float(float))])
    }),
    entry("{0}.integer_part().ok_or({1})", |wanted, types| {
        let float = (*wanted == Ty::Int).then(|| a_float(types)).flatten()?;
        Some(vec![value(&float), value(wanted)])
    }),
    entry("({0} < {1})", compared),
    entry("({0} >= {1})", compared),
    entry("({0} == {1})", compared),
    entry("{0}.numeric_equals({1})", compared),
    entry("({0}.partial_compare({1}) is Ok(Lt))", compared),
    entry("{0}.is_zero()", asked),
    entry("{0}.is_finite()", asked),
    entry("{0}.is_infinite()", asked),
    entry("{0}.is_nan()", asked),
    entry("{0}.is_subnormal()", asked),
    entry("{0}.sign_bit()", asked),
    entry("{0}.to_fixed({1} % 25)", written),
    entry("{0}.to_exponent({1} % 25)", written),
    entry("{0}.to_precision({1} % 25)", written),
];
