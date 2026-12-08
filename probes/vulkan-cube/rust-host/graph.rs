use std::io::Read;

#[derive(Debug, PartialEq, Eq)]
pub enum Pass {
    Upload {
        output: u8,
    },
    Draw {
        access: u8,
    },
    Compute {
        pipeline: u8,
        ordered_inputs: Vec<u8>,
        output: u8,
    },
    Download {
        input: u8,
    },
}

fn read<const N: usize>(pipe: &mut impl Read) -> Result<[u8; N], String> {
    let mut bytes = [0; N];
    pipe.read_exact(&mut bytes).map_err(|e| e.to_string())?;
    Ok(bytes)
}

fn buffer_bit(n: u8) -> bool {
    n.count_ones() == 1 && n & 0b1000_0001 == 0
}

pub fn decode(pipe: &mut impl Read) -> Result<Vec<Pass>, String> {
    let [count] = read(pipe)?;
    if count > 8 {
        return Err("too many passes".into());
    }
    (0..count)
        .map(|_| {
            let [op, reads, writes] = read(pipe)?;
            match op {
                b'U' if reads == 1 && buffer_bit(writes) => Ok(Pass::Upload {
                    output: writes.trailing_zeros() as u8,
                }),
                b'D' if reads & 0b1000_0001 == 0 && writes == 0 => Ok(Pass::Draw { access: reads }),
                b'C' if buffer_bit(writes) && reads & writes == 0 => {
                    let [pipeline, arity] = read(pipe)?;
                    if arity > 8 || pipeline == 0 {
                        return Err("bad pipeline header".into());
                    }
                    let mut ordered_inputs = vec![0; usize::from(arity)];
                    pipe.read_exact(&mut ordered_inputs)
                        .map_err(|e| e.to_string())?;
                    let mut expected = 0;
                    for &slot in &ordered_inputs {
                        if !(1..7).contains(&slot) {
                            return Err("bad ordered input slot".into());
                        }
                        expected |= 1 << slot;
                    }
                    if reads != expected {
                        return Err("ordered bindings do not match declared reads".into());
                    }
                    Ok(Pass::Compute {
                        pipeline,
                        ordered_inputs,
                        output: writes.trailing_zeros() as u8,
                    })
                }
                b'R' if buffer_bit(reads) && writes == 128 => Ok(Pass::Download {
                    input: reads.trailing_zeros() as u8,
                }),
                _ => Err("unrecognized pass or invalid access".into()),
            }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preserves_input_order() {
        let bytes = [1, b'C', 24, 4, 4, 2, 4, 3];
        assert_eq!(
            decode(&mut bytes.as_slice()).unwrap(),
            vec![Pass::Compute {
                pipeline: 4,
                ordered_inputs: vec![4, 3],
                output: 2
            }]
        );
    }

    #[test]
    fn decodes_terrain_upload_and_draw() {
        let bytes = [2, b'U', 1, 2, b'D', 6, 0];
        assert_eq!(
            decode(&mut bytes.as_slice()).unwrap(),
            vec![Pass::Upload { output: 1 }, Pass::Draw { access: 6 }]
        );
    }

    #[test]
    fn rejects_bindings_that_disagree_with_access() {
        let bytes = [1, b'C', 8, 4, 4, 2, 4, 3];
        assert!(decode(&mut bytes.as_slice()).is_err());
    }

    #[test]
    fn rejects_an_aliased_output() {
        let bytes = [1, b'C', 4, 4, 4, 1, 2];
        assert!(decode(&mut bytes.as_slice()).is_err());
    }
}
