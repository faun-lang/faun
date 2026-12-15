//! Written by `FAUN_BLESS=1 cargo nextest run -p faun --test compiler barb_recognition`
//! from the standard's float operations, as the code of each comes to after
//! canonicalizing. Do not edit by hand.

use crate::float::{Float, Format, Operation};

pub(super) const KNOWN: &[(u128, Float)] = &[
    (
        0x06ac_f20d_78d0_6641_c6e0_1652_3a6a_cb2a,
        Float {
            operation: Operation::Mul,
            format: Format::Binary32,
        },
    ),
    (
        0x0b62_455c_5827_6342_c663_bb91_ac23_1e32,
        Float {
            operation: Operation::Div,
            format: Format::Binary32,
        },
    ),
    (
        0x1ddb_5e1e_8a54_1ab5_e11a_b96d_0f28_c7b8,
        Float {
            operation: Operation::Add,
            format: Format::Binary64,
        },
    ),
    (
        0x33f4_18ad_4a08_74f5_8caf_6b4b_f325_b44b,
        Float {
            operation: Operation::Fma,
            format: Format::Binary32,
        },
    ),
    (
        0x47e7_2d27_b798_114a_af8e_d46f_c06a_620a,
        Float {
            operation: Operation::Sqrt,
            format: Format::Binary64,
        },
    ),
    (
        0x7081_23c9_b8ba_11c8_5a19_78df_7cd2_0381,
        Float {
            operation: Operation::Sqrt,
            format: Format::Binary32,
        },
    ),
    (
        0x894a_dd51_1ae1_b82c_684e_a000_9644_c621,
        Float {
            operation: Operation::ProductError,
            format: Format::Binary64,
        },
    ),
    (
        0xa414_f493_a98f_ba11_3f19_a327_ef4f_65bd,
        Float {
            operation: Operation::Add,
            format: Format::Binary32,
        },
    ),
    (
        0xb760_38ea_be71_73ce_b43c_399b_595d_8e8d,
        Float {
            operation: Operation::Mul,
            format: Format::Binary64,
        },
    ),
    (
        0xbca9_3866_a823_9fd7_bacb_4d9e_3a90_22b5,
        Float {
            operation: Operation::Div,
            format: Format::Binary64,
        },
    ),
    (
        0xe640_427b_f4bb_7041_81ca_506e_e87a_c052,
        Float {
            operation: Operation::Fma,
            format: Format::Binary64,
        },
    ),
    (
        0xfa61_1594_5021_46bb_371c_cf9d_770a_4f47,
        Float {
            operation: Operation::Sub,
            format: Format::Binary64,
        },
    ),
    (
        0xfbb9_6279_fb16_17be_fe69_962a_994f_2adb,
        Float {
            operation: Operation::Sub,
            format: Format::Binary32,
        },
    ),
];
