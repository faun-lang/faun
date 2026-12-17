//! Written by `FAUN_BLESS=1 cargo nextest run -p faun --test compiler barb_recognition`
//! from the standard's float operations, as the code of each comes to after
//! canonicalizing. Do not edit by hand.

use crate::float::{Float, Format, Operation};

pub(super) const KNOWN: &[(u128, Float)] = &[
    (
        0x2c29_0bb9_e808_78e6_802b_ac4b_3a20_e989,
        Float {
            operation: Operation::Sub,
            format: Format::Binary32,
        },
    ),
    (
        0x4e19_9aa7_dd8a_ab9f_fcac_99b7_3f66_464f,
        Float {
            operation: Operation::Sqrt,
            format: Format::Binary64,
        },
    ),
    (
        0x550a_a374_e3dc_7e0d_0d82_7a93_5b2e_8ec4,
        Float {
            operation: Operation::Div,
            format: Format::Binary32,
        },
    ),
    (
        0x5513_66f0_1248_5c8d_6448_b0cc_b86b_6522,
        Float {
            operation: Operation::Sub,
            format: Format::Binary64,
        },
    ),
    (
        0x5836_3aad_19ac_cd8a_cfef_c00a_8d41_9757,
        Float {
            operation: Operation::Fma,
            format: Format::Binary32,
        },
    ),
    (
        0x6447_2b3b_211d_6cc6_2c57_2b9f_1cad_db8d,
        Float {
            operation: Operation::Add,
            format: Format::Binary32,
        },
    ),
    (
        0x6deb_3369_677a_b847_08c6_da43_0a33_b074,
        Float {
            operation: Operation::Mul,
            format: Format::Binary32,
        },
    ),
    (
        0x7c8b_8632_3c2e_4022_7082_7bd5_0aba_eecc,
        Float {
            operation: Operation::ProductError,
            format: Format::Binary64,
        },
    ),
    (
        0x8899_dac7_a3f0_e5e7_711e_259b_983c_3aa6,
        Float {
            operation: Operation::Mul,
            format: Format::Binary64,
        },
    ),
    (
        0x8f27_e7bc_304a_d24c_723a_dd36_d372_11b1,
        Float {
            operation: Operation::Sqrt,
            format: Format::Binary32,
        },
    ),
    (
        0xa2ad_69b5_3961_c313_a4a1_6c51_067e_200a,
        Float {
            operation: Operation::Fma,
            format: Format::Binary64,
        },
    ),
    (
        0xdab7_f9e0_32f1_5e40_349d_46e6_5762_aa18,
        Float {
            operation: Operation::Div,
            format: Format::Binary64,
        },
    ),
    (
        0xe95f_c463_73ab_2bbd_d860_e3ef_060a_05e7,
        Float {
            operation: Operation::Add,
            format: Format::Binary64,
        },
    ),
];
