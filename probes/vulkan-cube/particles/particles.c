#include "../controller.h"
#include <stdio.h>
#include <string.h>

enum { Count = 4096, StateBytes = Count * 16, Width = 640, Height = 480, PixelBytes = Width * Height * 4 };
static const SDL_GPUTextureFormat format = SDL_GPU_TEXTUREFORMAT_R8G8B8A8_UNORM;

typedef struct {
    Uint32 read, write, epoch;
    bool snapshot;
} Frame;

typedef struct {
    SDL_GPUFence *fence;
    Uint32 epoch;
} Snapshot;

typedef struct {
    SDL_GPUBuffer *banks[2];
    SDL_GPUTexture *target;
    SDL_GPUTransferBuffer *readback;
    SDL_GPUGraphicsPipeline *draw;
    SDL_GPUComputePipeline *step;
    Uint32 current, epoch;
    Snapshot pending;
    unsigned busy, ready;
    Uint32 completed_epoch;
} Simulation;

typedef enum { Empty, Busy, Ready, Failed } Readback;

static Uint32 word(const Uint8 *p) {
    return (Uint32)p[0] | (Uint32)p[1] << 8 | (Uint32)p[2] << 16 | (Uint32)p[3] << 24;
}

static bool get_frame(SDL_Process *controller, bool snapshot, Frame *frame) {
    Uint8 p[8];
    if (!controller_send(controller, snapshot ? 's' : 't') || !controller_read(controller, p, sizeof p))
        return false;
    if (p[0] != 'F' || p[1] > 1 || p[2] > 1 || p[3] > 1)
        return SDL_SetError("malformed particle frame");
    *frame = (Frame){.read = p[1], .write = p[2], .epoch = word(p + 4), .snapshot = p[3] != 0};
    return true;
}

static void *shader_file(const char *dir, const char *name, bool metal, size_t *size) {
    char path[4096];
    if (SDL_snprintf(path, sizeof path, "%s/%s.%s", dir, name, metal ? "msl" : "spv") >= (int)sizeof path) {
        SDL_SetError("shader path too long");
        return NULL;
    }
    return SDL_LoadFile(path, size);
}

static SDL_GPUShader *load_shader(SDL_GPUDevice *device, const char *dir, const char *name,
                                  bool metal, bool vertex) {
    size_t size = 0;
    void *bytes = shader_file(dir, name, metal, &size);
    if (!bytes) return NULL;
    SDL_GPUShader *result = SDL_CreateGPUShader(device, &(SDL_GPUShaderCreateInfo){
        .code = bytes, .code_size = size, .entrypoint = metal ? "main0" : "main",
        .stage = vertex ? SDL_GPU_SHADERSTAGE_VERTEX : SDL_GPU_SHADERSTAGE_FRAGMENT,
        .format = metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV,
        .num_storage_buffers = vertex ? 1 : 0,
    });
    SDL_free(bytes);
    return result;
}

static bool init_pipeline(SDL_GPUDevice *device, Simulation *sim, const char *dir, bool metal) {
    size_t size = 0;
    void *bytes = shader_file(dir, "particles.comp", metal, &size);
    if (!bytes) return false;
    sim->step = SDL_CreateGPUComputePipeline(device, &(SDL_GPUComputePipelineCreateInfo){
        .code = bytes, .code_size = size, .entrypoint = metal ? "main0" : "main",
        .format = metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV,
        .num_readonly_storage_buffers = 1, .num_readwrite_storage_buffers = 1,
        .threadcount_x = 64, .threadcount_y = 1, .threadcount_z = 1,
    });
    SDL_free(bytes);
    if (!sim->step) return false;
    SDL_GPUShader *vertex = load_shader(device, dir, "particles.vert", metal, true);
    if (!vertex) return false;
    SDL_GPUShader *fragment = load_shader(device, dir, "particles.frag", metal, false);
    if (fragment) {
        const SDL_GPUColorTargetDescription target = {.format = format};
        sim->draw = SDL_CreateGPUGraphicsPipeline(device, &(SDL_GPUGraphicsPipelineCreateInfo){
            .vertex_shader = vertex, .fragment_shader = fragment,
            .primitive_type = SDL_GPU_PRIMITIVETYPE_TRIANGLELIST,
            .target_info = {.color_target_descriptions = &target, .num_color_targets = 1},
        });
        SDL_ReleaseGPUShader(device, fragment);
    }
    SDL_ReleaseGPUShader(device, vertex);
    return sim->draw != NULL;
}

static bool init_storage(SDL_GPUDevice *device, Simulation *sim, const Uint8 *data) {
    for (unsigned i = 0; i < 2; ++i) {
        sim->banks[i] = SDL_CreateGPUBuffer(device, &(SDL_GPUBufferCreateInfo){
            .usage = SDL_GPU_BUFFERUSAGE_COMPUTE_STORAGE_READ | SDL_GPU_BUFFERUSAGE_COMPUTE_STORAGE_WRITE |
                     SDL_GPU_BUFFERUSAGE_GRAPHICS_STORAGE_READ,
            .size = StateBytes,
        });
        if (!sim->banks[i]) return false;
    }
    sim->target = SDL_CreateGPUTexture(device, &(SDL_GPUTextureCreateInfo){
        .type = SDL_GPU_TEXTURETYPE_2D, .format = format,
        .usage = SDL_GPU_TEXTUREUSAGE_COLOR_TARGET | SDL_GPU_TEXTUREUSAGE_SAMPLER,
        .width = Width, .height = Height, .num_levels = 1, .layer_count_or_depth = 1,
    });
    if (!sim->target) return false;
    sim->readback = SDL_CreateGPUTransferBuffer(device, &(SDL_GPUTransferBufferCreateInfo){
        .usage = SDL_GPU_TRANSFERBUFFERUSAGE_DOWNLOAD, .size = PixelBytes + StateBytes,
    });
    if (!sim->readback) return false;
    SDL_GPUTransferBuffer *upload = SDL_CreateGPUTransferBuffer(device, &(SDL_GPUTransferBufferCreateInfo){
        .usage = SDL_GPU_TRANSFERBUFFERUSAGE_UPLOAD, .size = StateBytes,
    });
    if (!upload) return false;
    void *mapped = SDL_MapGPUTransferBuffer(device, upload, false);
    bool ok = false;
    if (mapped) {
        memcpy(mapped, data, StateBytes);
        SDL_UnmapGPUTransferBuffer(device, upload);
        SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(device);
        if (commands) {
            SDL_GPUCopyPass *copy = SDL_BeginGPUCopyPass(commands);
            SDL_UploadToGPUBuffer(copy, &(SDL_GPUTransferBufferLocation){.transfer_buffer = upload},
                &(SDL_GPUBufferRegion){.buffer = sim->banks[0], .size = StateBytes}, false);
            SDL_EndGPUCopyPass(copy);
            ok = SDL_SubmitGPUCommandBuffer(commands);
        }
    }
    SDL_ReleaseGPUTransferBuffer(device, upload);
    return ok;
}

static void release_sim(SDL_GPUDevice *device, Simulation *sim) {
    if (sim->pending.fence) SDL_ReleaseGPUFence(device, sim->pending.fence);
    SDL_ReleaseGPUTransferBuffer(device, sim->readback);
    SDL_ReleaseGPUTexture(device, sim->target);
    for (unsigned i = 0; i < 2; ++i) SDL_ReleaseGPUBuffer(device, sim->banks[i]);
    if (sim->draw) SDL_ReleaseGPUGraphicsPipeline(device, sim->draw);
    if (sim->step) SDL_ReleaseGPUComputePipeline(device, sim->step);
}

static bool submit(SDL_GPUDevice *device, SDL_Window *window, Simulation *sim, const Frame *frame,
                   unsigned draws) {
    if (frame->read == frame->write) return SDL_SetError("read and write alias");
    if (frame->read > 1 || frame->write > 1 || frame->read != sim->current ||
        sim->epoch == SDL_MAX_UINT32 || frame->epoch != sim->epoch + 1)
        return SDL_SetError("stale particle frame");
    SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(device);
    if (!commands) return false;

    SDL_GPUTexture *backbuffer = NULL;
    Uint32 w = 0, h = 0;
    if (window && !SDL_WaitAndAcquireGPUSwapchainTexture(commands, window, &backbuffer, &w, &h)) {
        SDL_CancelGPUCommandBuffer(commands);
        return false;
    }

    // Keep the two physical state banks; the GPU queue orders their reuse.
    const SDL_GPUStorageBufferReadWriteBinding output = {.buffer = sim->banks[frame->write], .cycle = false};
    SDL_GPUComputePass *step = SDL_BeginGPUComputePass(commands, NULL, 0, &output, 1);
    SDL_BindGPUComputePipeline(step, sim->step);
    SDL_BindGPUComputeStorageBuffers(step, 0, &sim->banks[frame->read], 1);
    SDL_DispatchGPUCompute(step, Count / 64, 1, 1);
    SDL_EndGPUComputePass(step);

    SDL_GPURenderPass *pass = SDL_BeginGPURenderPass(commands, &(SDL_GPUColorTargetInfo){
        .texture = sim->target, .load_op = SDL_GPU_LOADOP_CLEAR, .store_op = SDL_GPU_STOREOP_STORE,
        .clear_color = {.025f, .042f, .085f, 1},
    }, 1, NULL);
    SDL_BindGPUGraphicsPipeline(pass, sim->draw);
    SDL_BindGPUVertexStorageBuffers(pass, 0, &sim->banks[frame->write], 1);
    for (unsigned i = 0; i < draws; ++i) SDL_DrawGPUPrimitives(pass, 6, Count, 0, 0);
    SDL_EndGPURenderPass(pass);

    const bool copy = frame->snapshot && !sim->pending.fence;
    if (frame->snapshot && !copy) {
        ++sim->busy;
        printf("snapshot slot busy at step %u; keeping request for step %u\n", frame->epoch, sim->pending.epoch);
    }
    if (copy) {
        SDL_GPUCopyPass *pass_copy = SDL_BeginGPUCopyPass(commands);
        SDL_DownloadFromGPUTexture(pass_copy, &(SDL_GPUTextureRegion){
            .texture = sim->target, .w = Width, .h = Height, .d = 1,
        }, &(SDL_GPUTextureTransferInfo){.transfer_buffer = sim->readback});
        SDL_DownloadFromGPUBuffer(pass_copy, &(SDL_GPUBufferRegion){
            .buffer = sim->banks[frame->write], .size = StateBytes,
        }, &(SDL_GPUTransferBufferLocation){.transfer_buffer = sim->readback, .offset = PixelBytes});
        SDL_EndGPUCopyPass(pass_copy);
    }
    if (backbuffer) SDL_BlitGPUTexture(commands, &(SDL_GPUBlitInfo){
        .source = {.texture = sim->target, .w = Width, .h = Height},
        .destination = {.texture = backbuffer, .w = w, .h = h},
        .load_op = SDL_GPU_LOADOP_DONT_CARE, .filter = SDL_GPU_FILTER_NEAREST,
    });

    if (copy) {
        SDL_GPUFence *fence = SDL_SubmitGPUCommandBufferAndAcquireFence(commands);
        if (!fence) return false;
        sim->pending = (Snapshot){.fence = fence, .epoch = frame->epoch};
    } else if (!SDL_SubmitGPUCommandBuffer(commands)) return false;
    sim->current = frame->write;
    sim->epoch = frame->epoch;
    return true;
}

static bool check_snapshot(const Uint8 *data, const Uint8 *seed, Uint32 epoch) {
    for (size_t i = 0; i < Count; ++i) {
        const Uint8 *initial = seed + i * 16;
        const Uint8 *found = data + i * 16;
        const Uint32 vx = word(initial + 8), vy = word(initial + 12);
        if (word(found) != (word(initial) + vx * epoch) % 1024 ||
            word(found + 4) != (word(initial + 4) + vy * epoch) % 1024 ||
            word(found + 8) != vx || word(found + 12) != vy)
            return SDL_SetError("snapshot step %u: wrong particle %zu", epoch, i);
    }
    return true;
}

static Readback collect(SDL_GPUDevice *device, Simulation *sim, const Uint8 *seed, const char *path) {
    if (!sim->pending.fence) return Empty;
    if (!SDL_QueryGPUFence(device, sim->pending.fence)) return Busy;
    const Uint8 *pixels = SDL_MapGPUTransferBuffer(device, sim->readback, false);
    if (!pixels) return Failed;
    bool ok = check_snapshot(pixels + PixelBytes, seed, sim->pending.epoch);
    if (ok) {
        // The surface borrows the readback storage until it is destroyed.
        SDL_Surface *surface = SDL_CreateSurfaceFrom(Width, Height, SDL_PIXELFORMAT_RGBA32,
                                                      (void *)pixels, Width * 4);
        ok = surface && SDL_SaveBMP(surface, path);
        if (surface) SDL_DestroySurface(surface);
    }
    SDL_UnmapGPUTransferBuffer(device, sim->readback);
    if (!ok) return Failed;
    SDL_ReleaseGPUFence(device, sim->pending.fence);
    ++sim->ready;
    sim->completed_epoch = sim->pending.epoch;
    sim->pending = (Snapshot){0};
    printf("saved step %u at step %u: all %u particles match\n", sim->completed_epoch, sim->epoch, Count);
    return Ready;
}

static bool scripted(SDL_GPUDevice *device, SDL_Process *controller, Simulation *sim,
                      const Uint8 *seed, const char *path) {
    enum { Frames = 16 };
    Frame frames[Frames];
    for (unsigned i = 0; i < Frames; ++i)
        if (!get_frame(controller, i == 7 || i == 8, &frames[i])) return false;

    Frame bad = frames[0];
    bad.write = bad.read;
    if (submit(device, NULL, sim, &bad, 1)) return SDL_SetError("accepted an aliased step");
    if (!strstr(SDL_GetError(), "alias")) return false;
    SDL_ClearError();
    puts("aliased step rejected before recording");

    bool observed_pending = false;
    for (unsigned i = 0; i < Frames; ++i) {
        if (i == 8) {
            observed_pending = !SDL_QueryGPUFence(device, sim->pending.fence);
            printf("before submitting step 9: snapshot fence %s\n",
                   observed_pending ? "pending" : "complete, not collected");
        }
        // Extra raster work on the snapshot frame makes overlap observable on a CPU driver.
        if (!submit(device, NULL, sim, &frames[i], i == 7 ? 48 : 1)) return false;
        if (i >= 9) {
            const Readback state = collect(device, sim, seed, path);
            if (state == Failed) return false;
            if (state == Busy) printf("step %u submitted while snapshot still pending\n", sim->epoch);
        }
    }

    const Uint64 deadline = SDL_GetTicks() + 2000;
    while (sim->pending.fence) {
        const Readback state = collect(device, sim, seed, path);
        if (state == Failed) return false;
        if (SDL_GetTicks() >= deadline) return SDL_SetError("snapshot did not become ready");
        if (state == Busy) SDL_Delay(1);
    }
    if (sim->busy != 1 || sim->ready != 1 || sim->completed_epoch != 8 || sim->epoch != Frames)
        return SDL_SetError("snapshot slot or simulation sequence was wrong");
    if (!observed_pending) puts("not a concurrent workload on this driver; ordering was still checked");
    printf("simulation reached step %u with no device-wide wait\n", sim->epoch);
    return true;
}

static bool interactive(SDL_GPUDevice *device, SDL_Window *window, SDL_Process *controller,
                         Simulation *sim, const Uint8 *seed, const char *path) {
    for (;;) {
        SDL_Event event;
        bool request = false;
        while (SDL_PollEvent(&event)) {
            if (event.type == SDL_EVENT_QUIT || event.type == SDL_EVENT_WINDOW_CLOSE_REQUESTED ||
                (event.type == SDL_EVENT_KEY_DOWN && event.key.key == SDLK_ESCAPE)) return true;
            if (event.type == SDL_EVENT_KEY_DOWN && event.key.key == SDLK_S) request = true;
        }
        // A poll doesn't wait. While pending, the snapshot keeps its own staging slot.
        if (collect(device, sim, seed, path) == Failed) return false;
        Frame frame;
        if (!get_frame(controller, request, &frame) || !submit(device, window, sim, &frame, 1))
            return false;
        SDL_Delay(8);
    }
}

int main(int argc, char **argv) {
    if (argc != 6 || (strcmp(argv[1], "vulkan") && strcmp(argv[1], "metal")) ||
        (strcmp(argv[4], "window") && strcmp(argv[4], "test"))) {
        fprintf(stderr, "Usage: particles BACKEND SHADERS CONTROLLER (window|test) SNAPSHOT.bmp\n");
        return 2;
    }
    const bool metal = strcmp(argv[1], "metal") == 0, windowed = strcmp(argv[4], "window") == 0;
    if (!metal && !windowed) SDL_SetHint(SDL_HINT_VIDEO_DRIVER, "offscreen");
    if (!SDL_Init(SDL_INIT_VIDEO)) {
        fprintf(stderr, "SDL: %s\n", SDL_GetError());
        return 1;
    }
    SDL_GPUDevice *device = SDL_CreateGPUDevice(metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV,
                                                true, argv[1]);
    SDL_Window *window = NULL;
    SDL_Process *controller = NULL;
    Simulation sim = {0};
    bool claimed = false, ok = false;
    if (device && init_pipeline(device, &sim, argv[2], metal)) {
        const char *args[] = {argv[3], NULL};
        controller = SDL_CreateProcess(args, true);
        Uint8 seed[StateBytes + 4];
        if (controller && controller_read(controller, seed, sizeof seed)) {
            if (memcmp(seed, "NGP2", 4)) SDL_SetError("invalid particle seed");
            else if (init_storage(device, &sim, seed + 4)) {
                if (windowed) {
                    window = SDL_CreateWindow("Faun Particles", Width, Height, SDL_WINDOW_RESIZABLE);
                    claimed = window && SDL_ClaimWindowForGPUDevice(device, window);
                    if (claimed) ok = interactive(device, window, controller, &sim, seed + 4, argv[5]);
                } else {
                    ok = scripted(device, controller, &sim, seed + 4, argv[5]);
                }
            }
        }
    }
    if (!ok) fprintf(stderr, "particles: %s\n", SDL_GetError());
    if (controller) controller_stop(controller);
    if (device) {
        SDL_WaitForGPUIdle(device); // Teardown only.
        release_sim(device, &sim);
        if (claimed) SDL_ReleaseWindowFromGPUDevice(device, window);
        SDL_DestroyGPUDevice(device);
    }
    if (window) SDL_DestroyWindow(window);
    SDL_Quit();
    return ok ? 0 : 1;
}
