//! Written by `FAUN_BLESS=1 cargo nextest run -p faun --test compiler barb_recognition`
//! from the standard's float operations, as the code of each comes to after
//! canonicalizing. Do not edit by hand.

use crate::float::{Float, Format, Operation};

pub(super) const KNOWN: &[(u128, Float)] = &[
    (
        0x1cf9_61e7_54ff_6f4b_016f_dab9_e14e_8d51,
        Float {
            operation: Operation::Fma,
            format: Format::Binary32,
        },
    ),
    (
        0x2bd8_5f82_a4dd_42b0_5765_bbda_399f_1f08,
        Float {
            operation: Operation::Sqrt,
            format: Format::Binary64,
        },
    ),
    (
        0x2e9c_d14e_6162_9505_edf5_43a8_3cc2_5007,
        Float {
            operation: Operation::ProductError,
            format: Format::Binary64,
        },
    ),
    (
        0x30e7_596c_ffc3_2be6_c1ea_223f_82aa_405e,
        Float {
            operation: Operation::Fma,
            format: Format::Binary64,
        },
    ),
    (
        0x4f0f_bdde_b135_5de2_15ab_c265_1f1a_4735,
        Float {
            operation: Operation::Sqrt,
            format: Format::Binary32,
        },
    ),
    (
        0x5fac_550f_7ba5_f491_6dbd_221f_314e_ad1a,
        Float {
            operation: Operation::Sub,
            format: Format::Binary32,
        },
    ),
    (
        0x6a70_0f5c_62fa_c047_9428_ac52_50f1_9890,
        Float {
            operation: Operation::Add,
            format: Format::Binary32,
        },
    ),
    (
        0x9da4_df3d_becc_b24e_488a_6cb9_ee3c_8d9f,
        Float {
            operation: Operation::Mul,
            format: Format::Binary64,
        },
    ),
    (
        0xa50e_4d36_294f_4f01_4340_6126_5142_90cd,
        Float {
            operation: Operation::Div,
            format: Format::Binary64,
        },
    ),
    (
        0xb09b_c8c6_94f5_5209_9ce3_7933_b356_c74b,
        Float {
            operation: Operation::Add,
            format: Format::Binary64,
        },
    ),
    (
        0xb2da_53f9_5d08_01bf_5df9_2b45_6415_e518,
        Float {
            operation: Operation::Div,
            format: Format::Binary32,
        },
    ),
    (
        0xbace_be15_c2d1_3cb8_efdb_9e2e_6986_f10e,
        Float {
            operation: Operation::Mul,
            format: Format::Binary32,
        },
    ),
    (
        0xff8f_04a2_c664_b24c_f6c7_e071_3fac_3562,
        Float {
            operation: Operation::Sub,
            format: Format::Binary64,
        },
    ),
];
