//! SDL 3.2 render ABI used by the offscreen terrain fixture.
use crate::sdl::Handle;
use std::ffi::{c_char, c_void};
use std::ptr;

pub const RGBA8: i32 = 4;
pub const GRAPHICS_READ: u32 = 1 << 3;
pub const UPLOAD: i32 = 0;
#[cfg(faun_native_window)]
pub const D32_FLOAT: i32 = 60;
#[cfg(faun_native_window)]
pub const D16_UNORM: i32 = 58;

#[repr(C)]
pub struct ShaderInfo {
    pub code_size: usize,
    pub code: *const u8,
    pub entrypoint: *const c_char,
    pub format: u32,
    pub stage: i32,
    pub samplers: u32,
    pub storage_textures: u32,
    pub storage_buffers: u32,
    pub uniforms: u32,
    pub props: u32,
}

#[repr(C)]
pub struct TextureInfo {
    pub kind: i32,
    pub format: i32,
    pub usage: u32,
    pub width: u32,
    pub height: u32,
    pub layers: u32,
    pub levels: u32,
    pub samples: i32,
    pub props: u32,
}

#[cfg(faun_native_window)]
#[repr(C)]
pub struct VertexBufferDesc {
    pub slot: u32,
    pub pitch: u32,
    pub rate: i32,
    pub step: u32,
}

#[cfg(faun_native_window)]
#[repr(C)]
pub struct VertexAttribute {
    pub location: u32,
    pub slot: u32,
    pub format: i32,
    pub offset: u32,
}

#[cfg(faun_native_window)]
#[repr(C)]
pub struct BufferBinding {
    pub buffer: Handle,
    pub offset: u32,
}

#[repr(C)]
struct VertexInput {
    descriptions: *const c_void,
    buffers: u32,
    attributes: *const c_void,
    count: u32,
}

#[repr(C)]
#[derive(Default)]
struct Rasterizer {
    fill: i32,
    cull: i32,
    front: i32,
    bias: f32,
    clamp: f32,
    slope: f32,
    flags: [u8; 4],
}

#[repr(C)]
#[derive(Default)]
struct Multisample {
    samples: i32,
    mask: u32,
    flags: [u8; 4],
}

#[repr(C)]
#[derive(Default)]
struct Stencil {
    fail: i32,
    pass: i32,
    depth_fail: i32,
    compare: i32,
}

#[repr(C)]
#[derive(Default)]
struct DepthStencil {
    compare: i32,
    back: Stencil,
    front: Stencil,
    flags: [u8; 8],
}

#[repr(C)]
#[derive(Default)]
struct Blend {
    src_color: i32,
    dst_color: i32,
    color_op: i32,
    src_alpha: i32,
    dst_alpha: i32,
    alpha_op: i32,
    flags: [u8; 5],
}

#[repr(C)]
pub struct ColorDescription {
    format: i32,
    blend: Blend,
}

impl ColorDescription {
    #[cfg(faun_native_window)]
    pub fn with_format(format: i32) -> Self {
        Self {
            format,
            blend: Blend::default(),
        }
    }

    pub fn rgba() -> Self {
        Self {
            format: RGBA8,
            blend: Blend::default(),
        }
    }
}

#[repr(C)]
struct Targets {
    colors: *const ColorDescription,
    count: u32,
    depth_format: i32,
    flags: [u8; 4],
}

#[repr(C)]
pub struct GraphicsInfo {
    vertex: Handle,
    fragment: Handle,
    input: VertexInput,
    primitive: i32,
    rasterizer: Rasterizer,
    samples: Multisample,
    depth: DepthStencil,
    targets: Targets,
    props: u32,
}

impl GraphicsInfo {
    #[cfg(faun_native_window)]
    pub fn with_vertices(
        mut self,
        bindings: &[VertexBufferDesc],
        attrs: &[VertexAttribute],
    ) -> Self {
        self.input = VertexInput {
            descriptions: bindings.as_ptr().cast(),
            buffers: bindings.len() as u32,
            attributes: attrs.as_ptr().cast(),
            count: attrs.len() as u32,
        };
        self
    }

    #[cfg(faun_native_window)]
    pub fn with_depth(mut self) -> Self {
        self.depth.compare = 2; // SDL_GPU_COMPAREOP_LESS
        self.depth.flags[2] = 1; // enable depth test
        self.depth.flags[3] = 1; // enable depth write
        self.targets.depth_format = D32_FLOAT;
        self.targets.flags[0] = 1;
        self
    }

    #[cfg(faun_native_window)]
    pub fn depth_only(self, format: i32) -> Self {
        let mut info = self.with_depth();
        info.targets.colors = ptr::null();
        info.targets.count = 0;
        info.targets.depth_format = format;
        info
    }

    #[cfg(faun_native_window)]
    pub fn cull_back(mut self) -> Self {
        self.rasterizer.cull = 2; // BACK; default front is counter-clockwise
        self
    }

    pub fn triangles(vertex: Handle, fragment: Handle, color: &ColorDescription) -> Self {
        Self {
            vertex,
            fragment,
            input: VertexInput {
                descriptions: ptr::null(),
                buffers: 0,
                attributes: ptr::null(),
                count: 0,
            },
            primitive: 0,
            rasterizer: Rasterizer::default(),
            samples: Multisample::default(),
            depth: DepthStencil::default(),
            targets: Targets {
                colors: color,
                count: 1,
                depth_format: 0,
                flags: [0; 4],
            },
            props: 0,
        }
    }
}

#[repr(C)]
pub struct ColorTarget {
    pub texture: Handle,
    pub level: u32,
    pub layer: u32,
    pub clear: [f32; 4],
    pub load: i32,
    pub store: i32,
    pub resolve: Handle,
    pub resolve_level: u32,
    pub resolve_layer: u32,
    pub flags: [u8; 4],
}

#[cfg(faun_native_window)]
#[repr(C)]
pub struct DepthTarget {
    pub texture: Handle,
    pub clear_depth: f32,
    pub load: i32,
    pub store: i32,
    pub stencil_load: i32,
    pub stencil_store: i32,
    pub flags: [u8; 4],
}

#[repr(C)]
pub struct TextureRegion {
    pub texture: Handle,
    pub level: u32,
    pub layer: u32,
    pub x: u32,
    pub y: u32,
    pub z: u32,
    pub width: u32,
    pub height: u32,
    pub depth: u32,
}

#[repr(C)]
pub struct TextureTransfer {
    pub transfer: Handle,
    pub offset: u32,
    pub pixels_per_row: u32,
    pub rows_per_layer: u32,
}

#[cfg(faun_native_window)]
#[repr(C)]
pub struct SamplerInfo {
    pub min: i32,
    pub mag: i32,
    pub mipmap: i32,
    pub address: [i32; 3],
    pub bias: f32,
    pub anisotropy: f32,
    pub compare: i32,
    pub min_lod: f32,
    pub max_lod: f32,
    pub flags: [u8; 4],
    pub props: u32,
}

#[cfg(faun_native_window)]
#[repr(C)]
#[derive(Clone, Copy)]
pub struct SampleBinding {
    pub texture: Handle,
    pub sampler: Handle,
}

#[cfg(faun_native_window)]
const _: () = assert!(std::mem::size_of::<SamplerInfo>() == 52);
