//! The one experimental C ABI entry provided to native Faun binaries.

use crate::{graph::Pass, sdl, word, Gpu, Issue, Stamp};

fn submit(mut bytes: &[u8]) -> Result<u64, String> {
    let plan = crate::graph::decode(&mut bytes)?;
    if !bytes.is_empty()
        || !matches!(
            &plan[..],
            [
                Pass::Compute {
                    pipeline: 4,
                    output: 2,
                    ..
                },
                Pass::Download { input: 2 }
            ]
        )
    {
        return Err("this probe only accepts a mix and a readback".into());
    }
    let sdl = std::rc::Rc::new(sdl::Sdl::load()?);
    let mut gpu = Gpu::open(sdl)?;
    for slot in 2..=4 {
        gpu.install_buffer(slot, sdl::COMPUTE_READ | sdl::COMPUTE_WRITE, 16)?;
    }
    gpu.staging = gpu.transfer(sdl::DOWNLOAD, 16)?;
    #[cfg(target_os = "macos")]
    {
        use crate::Shader::Msl;
        gpu.register_shader(4, Msl(include_bytes!("mix.msl")), 1, [2, 16, 16])?;
        gpu.register_shader(5, Msl(include_bytes!("fill.msl")), 1, [0, 0, 16])?;
    }
    #[cfg(not(target_os = "macos"))]
    {
        use crate::spirv_words;
        let mix = include_bytes!(concat!(env!("FAUN_NOGFX_SHADER_DIR"), "/mix.spv"));
        let fill = include_bytes!(concat!(env!("FAUN_NOGFX_SHADER_DIR"), "/fill.spv"));
        gpu.register_words(4, &spirv_words(mix)?, 1, [2, 16, 16])?;
        gpu.register_words(5, &spirv_words(fill)?, 1, [0, 0, 16])?;
    }
    for (output, value) in [(3, 3), (4, 7)] {
        gpu.produce(
            &[Pass::Compute {
                pipeline: 5,
                ordered_inputs: vec![],
                output,
            }],
            [value, 0, 0, 0],
        )?;
    }
    let stamp = Stamp {
        scene: 1,
        ticket: 1,
    };
    let issued = gpu.run_readback(stamp, [stamp.scene, stamp.ticket, 0, 0], &plan)?;
    if !matches!(issued, Issue::Submitted) {
        return Err("GPU readback could not be submitted".into());
    }
    let serial = gpu.submitted;
    gpu.wait_test(serial)?;
    let bytes = gpu.take_readback(serial)?;
    if word(&bytes, 0) != stamp.scene || word(&bytes, 4) != stamp.ticket {
        return Err("GPU returned the wrong stamp".into());
    }
    Ok(u64::from(word(&bytes, 8)))
}

/// Returns a widened 32-bit shader result, or all ones on failure.
///
/// The caller lends a contiguous Faun byte list that lives until return.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn faun_nogfx_submit_probe(packet: *const u8, len: usize) -> u64 {
    #[cfg(faun_native_terrain)]
    const MAX_PACKET: usize = 6 + crate::terrain::CHUNK * crate::terrain::CHUNKS as usize;
    #[cfg(all(not(faun_native_terrain), faun_native_window))]
    const MAX_PACKET: usize = 32768;
    #[cfg(not(any(faun_native_terrain, faun_native_window)))]
    const MAX_PACKET: usize = 128;
    if packet.is_null() || len == 0 || len > MAX_PACKET {
        return u64::MAX;
    }
    // The trusted host contract in the compiler supplies this borrow.
    let bytes = unsafe { std::slice::from_raw_parts(packet, len) };
    match std::panic::catch_unwind(|| {
        #[cfg(faun_native_window)]
        if let [b'W', rest @ ..] = bytes {
            #[cfg(faun_native_terrain)]
            if crate::native_terrain::active() {
                return Ok(u64::MAX);
            }
            return crate::window::call(rest);
        }
        #[cfg(faun_native_window)]
        if crate::window::active() {
            return Ok(u64::MAX);
        }
        #[cfg(faun_native_terrain)]
        if let [b'T', rest @ ..] = bytes {
            return crate::native_terrain::call(rest);
        }
        #[cfg(faun_native_terrain)]
        if crate::native_terrain::active() {
            return Ok(u64::MAX);
        }
        if len > 128 {
            return Ok(u64::MAX);
        }
        submit(bytes)
    }) {
        Ok(Ok(value)) => value,
        Ok(Err(error)) => {
            eprintln!("NoGFX runtime: {error}");
            u64::MAX
        }
        Err(_) => u64::MAX,
    }
}
