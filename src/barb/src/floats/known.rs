//! Written by `FAUN_BLESS=1 cargo nextest run -p faun --test compiler barb_recognition`
//! from the standard's float operations, as the code of each comes to after
//! canonicalizing. Do not edit by hand.

use super::Known;
use crate::float::{Float, Format, Operation, Rounding};

pub(super) const KNOWN: &[(u128, Known)] = &[
    (
        0x0763_2d75_4a41_71c3_c928_fa97_416e_3302,
        Known::Float(Float {
            operation: Operation::Integral(Rounding::Even),
            format: Format::Binary64,
        }),
    ),
    (
        0x09d7_972e_793b_319f_49a5_acd1_787c_6045,
        Known::Float(Float {
            operation: Operation::Integral(Rounding::Down),
            format: Format::Binary64,
        }),
    ),
    (
        0x2c29_0bb9_e808_78e6_802b_ac4b_3a20_e989,
        Known::Float(Float {
            operation: Operation::Sub,
            format: Format::Binary32,
        }),
    ),
    (
        0x3603_63ea_accf_145f_a9eb_405b_5179_08f6,
        Known::Float(Float {
            operation: Operation::Integral(Rounding::Toward),
            format: Format::Binary64,
        }),
    ),
    (
        0x4023_327d_19ab_8414_3651_f07b_5d9e_40bb,
        Known::Truncation(Format::Binary32),
    ),
    (
        0x40e7_0617_6113_8ee9_f3e9_791a_e744_a630,
        Known::Float(Float {
            operation: Operation::Integral(Rounding::Up),
            format: Format::Binary64,
        }),
    ),
    (
        0x4e19_9aa7_dd8a_ab9f_fcac_99b7_3f66_464f,
        Known::Float(Float {
            operation: Operation::Sqrt,
            format: Format::Binary64,
        }),
    ),
    (
        0x550a_a374_e3dc_7e0d_0d82_7a93_5b2e_8ec4,
        Known::Float(Float {
            operation: Operation::Div,
            format: Format::Binary32,
        }),
    ),
    (
        0x5513_66f0_1248_5c8d_6448_b0cc_b86b_6522,
        Known::Float(Float {
            operation: Operation::Sub,
            format: Format::Binary64,
        }),
    ),
    (
        0x577a_1622_fdda_3a74_af9a_f443_5e7a_a808,
        Known::Float(Float {
            operation: Operation::ProductError,
            format: Format::Binary64,
        }),
    ),
    (
        0x6447_2b3b_211d_6cc6_2c57_2b9f_1cad_db8d,
        Known::Float(Float {
            operation: Operation::Add,
            format: Format::Binary32,
        }),
    ),
    (
        0x6deb_3369_677a_b847_08c6_da43_0a33_b074,
        Known::Float(Float {
            operation: Operation::Mul,
            format: Format::Binary32,
        }),
    ),
    (
        0x8899_dac7_a3f0_e5e7_711e_259b_983c_3aa6,
        Known::Float(Float {
            operation: Operation::Mul,
            format: Format::Binary64,
        }),
    ),
    (
        0x8f27_e7bc_304a_d24c_723a_dd36_d372_11b1,
        Known::Float(Float {
            operation: Operation::Sqrt,
            format: Format::Binary32,
        }),
    ),
    (
        0x928f_c4a2_a738_9405_bc07_e2c6_f5bb_a964,
        Known::Float(Float {
            operation: Operation::Integral(Rounding::Even),
            format: Format::Binary32,
        }),
    ),
    (
        0xa43c_f0e5_1895_abe8_aabc_6d80_f6eb_4077,
        Known::Float(Float {
            operation: Operation::Fma,
            format: Format::Binary64,
        }),
    ),
    (
        0xb3cf_5f67_ea85_e583_89c4_094c_65f9_7959,
        Known::Truncation(Format::Binary64),
    ),
    (
        0xc457_8f26_5e9f_efcb_e675_64e2_8a3f_cb56,
        Known::Float(Float {
            operation: Operation::Integral(Rounding::Up),
            format: Format::Binary32,
        }),
    ),
    (
        0xdab7_f9e0_32f1_5e40_349d_46e6_5762_aa18,
        Known::Float(Float {
            operation: Operation::Div,
            format: Format::Binary64,
        }),
    ),
    (
        0xdc28_fe06_7e20_6a4b_71b8_e32c_b108_24e7,
        Known::Float(Float {
            operation: Operation::Integral(Rounding::Down),
            format: Format::Binary32,
        }),
    ),
    (
        0xdf49_518d_41af_86dd_1b9d_d45a_8c94_48b8,
        Known::Float(Float {
            operation: Operation::Integral(Rounding::Toward),
            format: Format::Binary32,
        }),
    ),
    (
        0xe95f_c463_73ab_2bbd_d860_e3ef_060a_05e7,
        Known::Float(Float {
            operation: Operation::Add,
            format: Format::Binary64,
        }),
    ),
    (
        0xf8a6_a5f5_8f8f_0a73_6d78_2166_0d2e_90d1,
        Known::Float(Float {
            operation: Operation::Fma,
            format: Format::Binary32,
        }),
    ),
];
