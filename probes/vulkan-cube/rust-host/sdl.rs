//! A narrow subset of the SDL 3.2 GPU ABI for the compute-only binding probe.
use crate::render_abi::{
    ColorTarget, GraphicsInfo, ShaderInfo, TextureInfo, TextureRegion, TextureTransfer,
};
use std::ffi::{c_char, c_int, c_void, CStr};
use std::ptr;

pub type Handle = *mut c_void;
pub const SPIRV: u32 = 1 << 1;
#[cfg(all(target_os = "macos", faun_native_import))]
pub const MSL: u32 = 1 << 4;
pub const COMPUTE_READ: u32 = 1 << 4;
pub const COMPUTE_WRITE: u32 = 1 << 5;
pub const DOWNLOAD: c_int = 1;
pub const VIDEO: u32 = 0x20;

extern "C" {
    fn dlopen(path: *const c_char, mode: c_int) -> Handle;
    fn dlsym(library: Handle, name: *const c_char) -> Handle;
    fn dlclose(library: Handle) -> c_int;
    fn dlerror() -> *const c_char;
}

struct Library(Handle);

impl Drop for Library {
    fn drop(&mut self) {
        unsafe { dlclose(self.0) };
    }
}

#[repr(C)]
pub struct BufferInfo {
    pub usage: u32,
    pub size: u32,
    pub props: u32,
}

#[repr(C)]
pub struct TransferInfo {
    pub usage: c_int,
    pub size: u32,
    pub props: u32,
}

#[repr(C)]
pub struct PipelineInfo {
    pub code_size: usize,
    pub code: *const u8,
    pub entrypoint: *const c_char,
    pub format: u32,
    pub samplers: u32,
    pub read_textures: u32,
    pub read_buffers: u32,
    pub write_textures: u32,
    pub write_buffers: u32,
    pub uniforms: u32,
    pub threads_x: u32,
    pub threads_y: u32,
    pub threads_z: u32,
    pub props: u32,
}

#[repr(C)]
pub struct WriteBinding {
    pub buffer: Handle,
    pub cycle: bool,
    pub padding: [u8; 3],
}

#[repr(C)]
pub struct Region {
    pub buffer: Handle,
    pub offset: u32,
    pub size: u32,
}

#[repr(C)]
pub struct TransferLocation {
    pub buffer: Handle,
    pub offset: u32,
}

macro_rules! symbols {
    ($( $(#[$meta:meta])* $field:ident: ($($arg:ty),*) $(-> $out:ty)? = $name:literal;)*) => {
        pub struct Sdl {
            $($(#[$meta])* pub $field: unsafe extern "C" fn($($arg),*) $(-> $out)?,)*
            _library: Library,
        }

        impl Sdl {
            pub fn load() -> Result<Self, String> {
                #[cfg(all(target_os = "macos", faun_native_import))]
                let path = std::ffi::CString::new(env!("FAUN_NOGFX_SDL_DYLIB")).map_err(|e| e.to_string())?;
                #[cfg(all(target_os = "macos", faun_native_import))]
                let path = path.as_c_str();
                #[cfg(not(all(target_os = "macos", faun_native_import)))]
                let path = c"libSDL3.so.0";
                let raw = unsafe { dlopen(path.as_ptr(), 2) };
                if raw.is_null() {
                    return Err(format!("loading {}: {}", path.to_string_lossy(), unsafe { message(dlerror()) }));
                }
                let library = Library(raw);
                $(
                    $(#[$meta])*
                    let $field = {
                        let address = unsafe { dlsym(library.0, concat!($name, "\0").as_ptr().cast()) };
                        if address.is_null() {
                            return Err(format!("SDL is missing {}", $name));
                        }
                        // This declaration is transcribed from the SDL 3.2 headers.
                        unsafe {
                            std::mem::transmute::<Handle, unsafe extern "C" fn($($arg),*) $(-> $out)?>(address)
                        }
                    };
                )*
                Ok(Self { $($(#[$meta])* $field,)* _library: library })
            }
        }
    };
}

symbols! {
    error: () -> *const c_char = "SDL_GetError";
    hint: (*const c_char, *const c_char) -> bool = "SDL_SetHint";
    init: (u32) -> bool = "SDL_Init";
    quit: () = "SDL_Quit";
    create: (u32, bool, *const c_char) -> Handle = "SDL_CreateGPUDevice";
    destroy: (Handle) = "SDL_DestroyGPUDevice";
    create_buffer: (Handle, *const BufferInfo) -> Handle = "SDL_CreateGPUBuffer";
    release_buffer: (Handle, Handle) = "SDL_ReleaseGPUBuffer";
    create_transfer: (Handle, *const TransferInfo) -> Handle = "SDL_CreateGPUTransferBuffer";
    release_transfer: (Handle, Handle) = "SDL_ReleaseGPUTransferBuffer";
    create_shader: (Handle, *const ShaderInfo) -> Handle = "SDL_CreateGPUShader";
    release_shader: (Handle, Handle) = "SDL_ReleaseGPUShader";
    create_texture: (Handle, *const TextureInfo) -> Handle = "SDL_CreateGPUTexture";
    release_texture: (Handle, Handle) = "SDL_ReleaseGPUTexture";
    create_graphics: (Handle, *const GraphicsInfo) -> Handle = "SDL_CreateGPUGraphicsPipeline";
    release_graphics: (Handle, Handle) = "SDL_ReleaseGPUGraphicsPipeline";
    begin_render: (Handle, *const ColorTarget, u32, *const c_void) -> Handle = "SDL_BeginGPURenderPass";
    bind_graphics: (Handle, Handle) = "SDL_BindGPUGraphicsPipeline";
    vertex_uniform: (Handle, u32, *const c_void, u32) = "SDL_PushGPUVertexUniformData";
    bind_vertex_reads: (Handle, u32, *const Handle, u32) = "SDL_BindGPUVertexStorageBuffers";
    draw: (Handle, u32, u32, u32, u32) = "SDL_DrawGPUPrimitives";
    end_render: (Handle) = "SDL_EndGPURenderPass";
    upload: (Handle, *const TransferLocation, *const Region, bool) = "SDL_UploadToGPUBuffer";
    download_texture: (Handle, *const TextureRegion, *const TextureTransfer) = "SDL_DownloadFromGPUTexture";

    #[cfg(faun_native_window)]
    texture_supports_format: (Handle, i32, i32, u32) -> bool = "SDL_GPUTextureSupportsFormat";
    #[cfg(faun_native_window)]
    create_sampler: (Handle, *const crate::render_abi::SamplerInfo) -> Handle = "SDL_CreateGPUSampler";
    #[cfg(faun_native_window)]
    release_sampler: (Handle, Handle) = "SDL_ReleaseGPUSampler";
    #[cfg(faun_native_window)]
    bind_fragment_samples: (Handle, u32, *const crate::render_abi::SampleBinding, u32) = "SDL_BindGPUFragmentSamplers";
    #[cfg(faun_native_window)]
    fragment_uniform: (Handle, u32, *const c_void, u32) = "SDL_PushGPUFragmentUniformData";
    #[cfg(faun_native_window)]
    upload_texture: (Handle, *const TextureTransfer, *const TextureRegion, bool) = "SDL_UploadToGPUTexture";
    #[cfg(faun_native_window)]
    mipmaps: (Handle, Handle) = "SDL_GenerateMipmapsForGPUTexture";
    create_pipeline: (Handle, *const PipelineInfo) -> Handle = "SDL_CreateGPUComputePipeline";
    release_pipeline: (Handle, Handle) = "SDL_ReleaseGPUComputePipeline";
    commands: (Handle) -> Handle = "SDL_AcquireGPUCommandBuffer";
    begin_compute: (Handle, *const c_void, u32, *const WriteBinding, u32) -> Handle = "SDL_BeginGPUComputePass";
    bind_pipeline: (Handle, Handle) = "SDL_BindGPUComputePipeline";
    bind_reads: (Handle, u32, *const Handle, u32) = "SDL_BindGPUComputeStorageBuffers";
    uniform: (Handle, u32, *const c_void, u32) = "SDL_PushGPUComputeUniformData";
    dispatch: (Handle, u32, u32, u32) = "SDL_DispatchGPUCompute";
    end_compute: (Handle) = "SDL_EndGPUComputePass";
    begin_copy: (Handle) -> Handle = "SDL_BeginGPUCopyPass";
    download: (Handle, *const Region, *const TransferLocation) = "SDL_DownloadFromGPUBuffer";
    end_copy: (Handle) = "SDL_EndGPUCopyPass";
    submit_fenced: (Handle) -> Handle = "SDL_SubmitGPUCommandBufferAndAcquireFence";
    ready: (Handle, Handle) -> bool = "SDL_QueryGPUFence";
    release_fence: (Handle, Handle) = "SDL_ReleaseGPUFence";
    map: (Handle, Handle, bool) -> Handle = "SDL_MapGPUTransferBuffer";
    unmap: (Handle, Handle) = "SDL_UnmapGPUTransferBuffer";
    idle: (Handle) -> bool = "SDL_WaitForGPUIdle";
    #[cfg(faun_native_window)]
    reset_hint: (*const c_char) -> bool = "SDL_ResetHint";
    #[cfg(faun_native_window)]
    swapchain_format: (Handle, Handle) -> i32 = "SDL_GetGPUSwapchainTextureFormat";
    #[cfg(faun_native_window)]
    bind_index_buffer: (Handle, *const crate::render_abi::BufferBinding, i32) = "SDL_BindGPUIndexBuffer";
    #[cfg(faun_native_window)]
    draw_indexed: (Handle, u32, u32, u32, i32, u32) = "SDL_DrawGPUIndexedPrimitives";
    #[cfg(faun_native_window)]
    bind_vertex_buffer: (Handle, u32, *const crate::render_abi::BufferBinding, u32) = "SDL_BindGPUVertexBuffers";
    #[cfg(faun_native_window)]
    create_window: (*const c_char, c_int, c_int, u64) -> Handle = "SDL_CreateWindow";
    #[cfg(faun_native_window)]
    destroy_window: (Handle) = "SDL_DestroyWindow";
    #[cfg(faun_native_window)]
    window_id: (Handle) -> u32 = "SDL_GetWindowID";
    #[cfg(faun_native_window)]
    window_flags: (Handle) -> u64 = "SDL_GetWindowFlags";
    #[cfg(faun_native_window)]
    window_pixels: (Handle, *mut c_int, *mut c_int) -> bool = "SDL_GetWindowSizeInPixels";
    #[cfg(faun_native_window)]
    window_resize: (Handle, c_int, c_int) -> bool = "SDL_SetWindowSize";
    #[cfg(faun_native_window)]
    window_sync: (Handle) -> bool = "SDL_SyncWindow";
    #[cfg(faun_native_window)]
    window_hide: (Handle) -> bool = "SDL_HideWindow";
    #[cfg(faun_native_window)]
    window_show: (Handle) -> bool = "SDL_ShowWindow";
    #[cfg(faun_native_window)]
    window_claim: (Handle, Handle) -> bool = "SDL_ClaimWindowForGPUDevice";
    #[cfg(faun_native_window)]
    window_release: (Handle, Handle) = "SDL_ReleaseWindowFromGPUDevice";
    #[cfg(faun_native_window)]
    frames_in_flight: (Handle, u32) -> bool = "SDL_SetGPUAllowedFramesInFlight";
    #[cfg(faun_native_window)]
    acquire_swapchain: (Handle, Handle, *mut Handle, *mut u32, *mut u32) -> bool = "SDL_AcquireGPUSwapchainTexture";
    #[cfg(faun_native_window)]
    cancel_commands: (Handle) -> bool = "SDL_CancelGPUCommandBuffer";
    #[cfg(faun_native_window)]
    poll_event: (*mut c_void) -> bool = "SDL_PollEvent";
    #[cfg(faun_native_window)]
    push_event: (*mut c_void) -> bool = "SDL_PushEvent";
}

unsafe fn message(pointer: *const c_char) -> String {
    if pointer.is_null() {
        return "no error details".into();
    }
    CStr::from_ptr(pointer).to_string_lossy().into_owned()
}

impl Sdl {
    pub fn fail(&self, context: &str) -> String {
        format!("{context}: {}", unsafe { message((self.error)()) })
    }

    pub fn handle(&self, handle: Handle, context: &str) -> Result<Handle, String> {
        if handle.is_null() {
            return Err(self.fail(context));
        }
        Ok(handle)
    }
}

/// The command buffer, pipeline, and resources must be live and ABI-compatible.
pub unsafe fn compute(
    sdl: &Sdl,
    commands: Handle,
    pipeline: Handle,
    inputs: &[Handle],
    target: Handle,
    uniform: [u32; 4],
) {
    let output = WriteBinding {
        buffer: target,
        cycle: false,
        padding: [0; 3],
    };
    unsafe {
        let pass = (sdl.begin_compute)(commands, ptr::null(), 0, &output, 1);
        (sdl.uniform)(commands, 0, uniform.as_ptr().cast(), 16);
        (sdl.bind_pipeline)(pass, pipeline);
        if !inputs.is_empty() {
            (sdl.bind_reads)(pass, 0, inputs.as_ptr(), inputs.len() as u32);
        }
        (sdl.dispatch)(pass, 1, 1, 1);
        (sdl.end_compute)(pass);
    }
}
