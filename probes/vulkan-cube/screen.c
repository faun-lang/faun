#include <SDL3/SDL.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

enum { Width = 640, Height = 480, MaxDraws = 64, MaxPasses = 16, MaxOutputs = 4 };
static const SDL_GPUTextureFormat color_format = SDL_GPU_TEXTUREFORMAT_R8G8B8A8_UNORM;
static const SDL_GPUTextureFormat depth_format = SDL_GPU_TEXTUREFORMAT_D32_FLOAT;

typedef struct {
    unsigned shape;
    float yaw, pitch, x, y, scale;
} Draw;

typedef enum { Cull, DrawIndirect } PassKind;

typedef struct {
    PassKind kind;
    unsigned slot, candidates, phase;
} Pass;

typedef struct {
    SDL_FColor clear;
    size_t count;
    bool computed;
    unsigned outputs;
    union {
        Draw draws[MaxDraws];
        Pass passes[MaxPasses];
    };
} Frame;

typedef enum { FrameReady, StreamEnded, StreamInvalid } FrameRead;

static float read_f32(const unsigned char *data) {
    uint32_t bits = (uint32_t)data[0] | (uint32_t)data[1] << 8 |
                    (uint32_t)data[2] << 16 | (uint32_t)data[3] << 24;
    float value;
    _Static_assert(sizeof value == sizeof bits, "the packet requires binary32");
    memcpy(&value, &bits, sizeof value);
    return value;
}

static FrameRead read_passes(Frame *frame) {
    unsigned outputs = 0;
    for (size_t i = 0; i < frame->count; ++i) {
        unsigned char op[4];
        if (fread(op, 1, sizeof op, stdin) != sizeof op) {
            SDL_SetError("truncated NGP1 pass");
            return StreamInvalid;
        }
        if (op[0] == Cull && op[1] == outputs && outputs < MaxOutputs && op[2] <= MaxDraws) {
            frame->passes[i] = (Pass){Cull, outputs++, op[2], op[3]};
        } else if (op[0] == DrawIndirect && op[1] < outputs && op[2] == 0 && op[3] == 0) {
            frame->passes[i] = (Pass){DrawIndirect, op[1], 0, 0};
        } else {
            SDL_SetError("invalid NGP1 dependency at pass %zu", i);
            return StreamInvalid;
        }
    }
    frame->outputs = outputs;
    return FrameReady;
}

static FrameRead read_frame(Frame *frame) {
    unsigned char header[8];
    const size_t size = fread(header, 1, sizeof header, stdin);
    if (size == 0 && feof(stdin) && !ferror(stdin)) return StreamEnded;
    if (size != sizeof header || header[7] > MaxDraws ||
        (memcmp(header, "NGF1", 4) != 0 && memcmp(header, "NGP1", 4) != 0)) {
        SDL_SetError("invalid NoGFX frame header");
        return StreamInvalid;
    }
    frame->clear = (SDL_FColor){header[4] / 255.0f, header[5] / 255.0f, header[6] / 255.0f, 1};
    frame->count = header[7];
    frame->computed = header[2] == 'P';
    if (frame->computed) {
        if (frame->count <= MaxPasses) return read_passes(frame);
        SDL_SetError("too many NGP1 passes");
        return StreamInvalid;
    }
    for (size_t i = 0; i < frame->count; ++i) {
        unsigned char bytes[21];
        if (fread(bytes, 1, sizeof bytes, stdin) != sizeof bytes || bytes[0] > 1) {
            SDL_SetError("invalid NGF1 draw packet");
            return StreamInvalid;
        }
        Draw draw = {bytes[0], read_f32(bytes + 1), read_f32(bytes + 5),
                     read_f32(bytes + 9), read_f32(bytes + 13), read_f32(bytes + 17)};
        if (!isfinite(draw.yaw) || !isfinite(draw.pitch) || !isfinite(draw.x) ||
            !isfinite(draw.y) || !isfinite(draw.scale) || draw.scale <= 0) {
            SDL_SetError("invalid NGF1 draw transform");
            return StreamInvalid;
        }
        frame->draws[i] = draw;
    }
    return FrameReady;
}

static void *load_file(const char *directory, const char *name, size_t *size) {
    char path[4096];
    if (SDL_snprintf(path, sizeof path, "%s/%s", directory, name) >= (int)sizeof path) {
        SDL_SetError("shader path is too long");
        return NULL;
    }
    return SDL_LoadFile(path, size);
}

static SDL_GPUShader *load_shader(SDL_GPUDevice *device, const char *directory,
                                  const char *name, SDL_GPUShaderStage stage,
                                  bool metal, bool grid) {
    size_t size = 0;
    void *bytes = load_file(directory, name, &size);
    if (!bytes) return NULL;
    SDL_GPUShader *shader = SDL_CreateGPUShader(device, &(SDL_GPUShaderCreateInfo){
        .code = bytes, .code_size = size, .entrypoint = metal ? "main0" : "main",
        .format = metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV, .stage = stage,
        .num_uniform_buffers = stage == SDL_GPU_SHADERSTAGE_VERTEX && !grid ? 1 : 0,
        .num_storage_buffers = grid ? 1 : 0,
    });
    SDL_free(bytes);
    return shader;
}

static SDL_GPUGraphicsPipeline *graphics_pipeline(SDL_GPUDevice *device, SDL_GPUShader *vertex,
                                                   SDL_GPUShader *fragment) {
    const SDL_GPUColorTargetDescription output = {.format = color_format};
    return SDL_CreateGPUGraphicsPipeline(device, &(SDL_GPUGraphicsPipelineCreateInfo){
        .vertex_shader = vertex, .fragment_shader = fragment,
        .primitive_type = SDL_GPU_PRIMITIVETYPE_TRIANGLELIST,
        .depth_stencil_state = {
            .compare_op = SDL_GPU_COMPAREOP_LESS, .enable_depth_test = true, .enable_depth_write = true,
        },
        .target_info = {
            .color_target_descriptions = &output, .num_color_targets = 1,
            .has_depth_stencil_target = true, .depth_stencil_format = depth_format,
        },
    });
}

typedef struct {
    SDL_GPUBuffer *visible;
    SDL_GPUBuffer *indirect;
} GridOutput;

typedef struct {
    SDL_GPUComputePipeline *compute;
    SDL_GPUGraphicsPipeline *draw;
    GridOutput outputs[MaxOutputs];
} Grid;

static bool init_grid(Grid *grid, SDL_GPUDevice *device, SDL_GPUShader *fragment,
                      const char *directory, bool metal) {
    size_t size = 0;
    void *bytes = load_file(directory, metal ? "grid.comp.msl" : "grid.comp.spv", &size);
    if (!bytes) return false;
    grid->compute = SDL_CreateGPUComputePipeline(device, &(SDL_GPUComputePipelineCreateInfo){
        .code = bytes, .code_size = size, .entrypoint = metal ? "main0" : "main",
        .format = metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV,
        .num_readwrite_storage_buffers = 2, .num_uniform_buffers = 1,
        .threadcount_x = MaxDraws, .threadcount_y = 1, .threadcount_z = 1,
    });
    SDL_free(bytes);
    if (!grid->compute) return false;
    SDL_GPUShader *vertex = load_shader(device, directory, metal ? "grid.vert.msl" : "grid.vert.spv",
                                       SDL_GPU_SHADERSTAGE_VERTEX, metal, true);
    if (!vertex) return false;
    grid->draw = graphics_pipeline(device, vertex, fragment);
    SDL_ReleaseGPUShader(device, vertex);
    return grid->draw != NULL;
}

static bool ensure_outputs(Grid *grid, SDL_GPUDevice *device, unsigned count) {
    for (unsigned i = 0; i < count; ++i) {
        GridOutput *output = &grid->outputs[i];
        if (output->indirect) continue;
        output->visible = SDL_CreateGPUBuffer(device, &(SDL_GPUBufferCreateInfo){
            .usage = SDL_GPU_BUFFERUSAGE_COMPUTE_STORAGE_WRITE | SDL_GPU_BUFFERUSAGE_GRAPHICS_STORAGE_READ,
            .size = MaxDraws * sizeof(Uint32),
        });
        if (!output->visible) return false;
        output->indirect = SDL_CreateGPUBuffer(device, &(SDL_GPUBufferCreateInfo){
            .usage = SDL_GPU_BUFFERUSAGE_COMPUTE_STORAGE_WRITE | SDL_GPU_BUFFERUSAGE_INDIRECT,
            .size = sizeof(SDL_GPUIndirectDrawCommand),
        });
        if (!output->indirect) return false;
    }
    return true;
}

static void release_grid(const Grid *grid, SDL_GPUDevice *device) {
    if (grid->compute) SDL_ReleaseGPUComputePipeline(device, grid->compute);
    if (grid->draw) SDL_ReleaseGPUGraphicsPipeline(device, grid->draw);
    for (unsigned i = 0; i < MaxOutputs; ++i) {
        const GridOutput *output = &grid->outputs[i];
        if (output->visible) SDL_ReleaseGPUBuffer(device, output->visible);
        if (output->indirect) SDL_ReleaseGPUBuffer(device, output->indirect);
    }
}

static void cull(SDL_GPUCommandBuffer *commands, const Grid *grid, const Pass *op) {
    const GridOutput *output = &grid->outputs[op->slot];
    const Uint32 job[4] = {op->candidates, op->phase, 0, 0};
    SDL_PushGPUComputeUniformData(commands, 0, job, sizeof job);
    const SDL_GPUStorageBufferReadWriteBinding buffers[2] = {
        {.buffer = output->visible, .cycle = true},
        {.buffer = output->indirect, .cycle = true},
    };
    SDL_GPUComputePass *pass = SDL_BeginGPUComputePass(commands, NULL, 0, buffers, 2);
    SDL_BindGPUComputePipeline(pass, grid->compute);
    SDL_DispatchGPUCompute(pass, 1, 1, 1);
    SDL_EndGPUComputePass(pass);
}

static SDL_GPUTexture *target(SDL_GPUDevice *device, SDL_GPUTextureFormat format,
                              SDL_GPUTextureUsageFlags usage) {
    return SDL_CreateGPUTexture(device, &(SDL_GPUTextureCreateInfo){
        .type = SDL_GPU_TEXTURETYPE_2D, .format = format, .usage = usage,
        .width = Width, .height = Height, .layer_count_or_depth = 1, .num_levels = 1,
    });
}

static SDL_GPURenderPass *begin_render(SDL_GPUCommandBuffer *commands, SDL_GPUTexture *color,
                                      SDL_GPUTexture *depth, SDL_FColor clear, bool load, bool keep_depth) {
    const SDL_GPULoadOp load_op = load ? SDL_GPU_LOADOP_LOAD : SDL_GPU_LOADOP_CLEAR;
    return SDL_BeginGPURenderPass(commands, &(SDL_GPUColorTargetInfo){
        .texture = color, .clear_color = clear,
        .load_op = load_op, .store_op = SDL_GPU_STOREOP_STORE,
    }, 1, &(SDL_GPUDepthStencilTargetInfo){
        .texture = depth, .clear_depth = 1.0f, .load_op = load_op,
        .store_op = keep_depth ? SDL_GPU_STOREOP_STORE : SDL_GPU_STOREOP_DONT_CARE,
        .stencil_load_op = SDL_GPU_LOADOP_DONT_CARE, .stencil_store_op = SDL_GPU_STOREOP_DONT_CARE,
    });
}

static void run_plan(SDL_GPUCommandBuffer *commands, SDL_GPUTexture *color,
                     SDL_GPUTexture *depth, const Frame *frame, const Grid *grid) {
    SDL_GPURenderPass *pass = NULL;
    bool drawn = false;
    for (size_t i = 0; i < frame->count; ++i) {
        const Pass *op = &frame->passes[i];
        if (op->kind == Cull) {
            if (pass) {
                SDL_EndGPURenderPass(pass);
                pass = NULL;
            }
            cull(commands, grid, op);
        } else {
            if (!pass) {
                pass = begin_render(commands, color, depth, frame->clear, drawn, true);
                SDL_BindGPUGraphicsPipeline(pass, grid->draw);
                drawn = true;
            }
            const GridOutput *output = &grid->outputs[op->slot];
            SDL_BindGPUVertexStorageBuffers(pass, 0, &output->visible, 1);
            SDL_DrawGPUPrimitivesIndirect(pass, output->indirect, 0, 1);
        }
    }
    if (!drawn) pass = begin_render(commands, color, depth, frame->clear, false, false);
    if (pass) SDL_EndGPURenderPass(pass);
}

static void render(SDL_GPUCommandBuffer *commands, SDL_GPUGraphicsPipeline *pipeline,
                   SDL_GPUTexture *color, SDL_GPUTexture *depth, const Frame *frame) {
    SDL_GPURenderPass *pass = begin_render(commands, color, depth, frame->clear, false, false);
    SDL_BindGPUGraphicsPipeline(pass, pipeline);
    for (size_t i = 0; i < frame->count; ++i) {
        const Draw *draw = &frame->draws[i];
        const float args[8] = {draw->yaw, draw->pitch, (float)Width / Height, (float)draw->shape,
                               draw->x, draw->y, draw->scale, 0.0f};
        SDL_PushGPUVertexUniformData(commands, 0, args, sizeof args);
        SDL_DrawGPUPrimitives(pass, draw->shape == 0 ? 3 : 36, 1, 0, 0);
    }
    SDL_EndGPURenderPass(pass);
}

static bool present(SDL_GPUCommandBuffer *commands, SDL_Window *window, SDL_GPUTexture *color, int *presented) {
    SDL_GPUTexture *image = NULL;
    Uint32 width = 0, height = 0;
    if (!SDL_WaitAndAcquireGPUSwapchainTexture(commands, window, &image, &width, &height))
        return false;
    if (image) {
        (*presented)++;
        SDL_BlitGPUTexture(commands, &(SDL_GPUBlitInfo){
            .source = {.texture = color, .w = Width, .h = Height},
            .destination = {.texture = image, .w = width, .h = height},
            .load_op = SDL_GPU_LOADOP_DONT_CARE, .filter = SDL_GPU_FILTER_LINEAR,
        });
    }
    return true;
}

static bool close_requested(void) {
    SDL_Event event;
    while (SDL_PollEvent(&event))
        if (event.type == SDL_EVENT_QUIT || event.type == SDL_EVENT_WINDOW_CLOSE_REQUESTED)
            return true;
    return false;
}

static void show_last_frame(void) {
    const Uint64 until = SDL_GetTicks() + 1500;
    while (SDL_GetTicks() < until && !close_requested())
        SDL_Delay(15);
}

static bool capture(SDL_GPUDevice *device, SDL_GPUTexture *color, const char *path) {
    SDL_GPUTransferBuffer *buffer = SDL_CreateGPUTransferBuffer(device, &(SDL_GPUTransferBufferCreateInfo){
        .usage = SDL_GPU_TRANSFERBUFFERUSAGE_DOWNLOAD, .size = Width * Height * 4,
    });
    if (!buffer) return false;
    bool saved = false;
    SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(device);
    if (commands) {
        SDL_GPUCopyPass *copy = SDL_BeginGPUCopyPass(commands);
        SDL_DownloadFromGPUTexture(copy, &(SDL_GPUTextureRegion){
            .texture = color, .w = Width, .h = Height, .d = 1,
        }, &(SDL_GPUTextureTransferInfo){.transfer_buffer = buffer});
        SDL_EndGPUCopyPass(copy);
        if (SDL_SubmitGPUCommandBuffer(commands) && SDL_WaitForGPUIdle(device)) {
            void *pixels = SDL_MapGPUTransferBuffer(device, buffer, false);
            if (pixels) {
                SDL_Surface *surface = SDL_CreateSurfaceFrom(Width, Height, SDL_PIXELFORMAT_RGBA32,
                                                             pixels, Width * 4);
                if (surface) {
                    saved = SDL_SaveBMP(surface, path);
                    SDL_DestroySurface(surface);
                }
                SDL_UnmapGPUTransferBuffer(device, buffer);
            }
        }
    }
    SDL_ReleaseGPUTransferBuffer(device, buffer);
    return saved;
}

int main(int argc, char **argv) {
    if (argc != 5 || (strcmp(argv[1], "--offscreen") != 0 && strcmp(argv[1], "--window") != 0) ||
        (strcmp(argv[4], "vulkan") != 0 && strcmp(argv[4], "metal") != 0)) {
        fprintf(stderr, "Usage: screen (--offscreen|--window) SHADER_DIRECTORY CAPTURE.bmp (vulkan|metal)\n");
        return 2;
    }
#ifdef _WIN32
    if (_setmode(_fileno(stdin), _O_BINARY) == -1) {
        perror("stdin");
        return 1;
    }
#endif
    bool windowed = strcmp(argv[1], "--window") == 0;
    bool closed = false;
    const bool metal = strcmp(argv[4], "metal") == 0;
    int result = 1, frames = 0, presented = 0;
    SDL_Window *window = NULL;
    SDL_GPUDevice *device = NULL;
    SDL_GPUShader *vertex = NULL, *fragment = NULL;
    SDL_GPUGraphicsPipeline *pipeline = NULL;
    SDL_GPUTexture *color = NULL, *depth = NULL;
    bool claimed = false;
    Grid grid = {0};

    if (!windowed && !metal) SDL_SetHint(SDL_HINT_VIDEO_DRIVER, "offscreen");
    if (!SDL_Init(SDL_INIT_VIDEO)) goto done;
    device = SDL_CreateGPUDevice(metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV, true, argv[4]);
    if (!device) goto done;
    if (windowed) {
        window = SDL_CreateWindow("Faun NoGFX", Width, Height, SDL_WINDOW_RESIZABLE);
        if (!window || !SDL_ClaimWindowForGPUDevice(device, window)) goto done;
        claimed = true;
    }
    vertex = load_shader(device, argv[2], metal ? "cube.vert.msl" : "cube.vert.spv", SDL_GPU_SHADERSTAGE_VERTEX, metal, false);
    fragment = load_shader(device, argv[2], metal ? "cube.frag.msl" : "cube.frag.spv", SDL_GPU_SHADERSTAGE_FRAGMENT, metal, false);
    if (!vertex || !fragment) goto done;

    pipeline = graphics_pipeline(device, vertex, fragment);
    color = target(device, color_format, SDL_GPU_TEXTUREUSAGE_COLOR_TARGET | SDL_GPU_TEXTUREUSAGE_SAMPLER);
    depth = target(device, depth_format, SDL_GPU_TEXTUREUSAGE_DEPTH_STENCIL_TARGET);
    if (!pipeline || !color || !depth) goto done;

    for (;;) {
        Frame frame;
        const FrameRead read = read_frame(&frame);
        if (read == StreamEnded) break;
        if (read == StreamInvalid) goto done;

        if (window && close_requested()) {
            closed = true;
            break;
        }

        if (frame.computed && frame.outputs > 0) {
            if (!grid.compute && !init_grid(&grid, device, fragment, argv[2], metal))
                goto done;
            if (!ensure_outputs(&grid, device, frame.outputs)) goto done;
        }
        SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(device);
        if (!commands) goto done;
        if (frame.computed) run_plan(commands, color, depth, &frame, &grid);
        else render(commands, pipeline, color, depth, &frame);
        if (windowed && !present(commands, window, color, &presented)) {
            SDL_CancelGPUCommandBuffer(commands);
            goto done;
        }
        if (!SDL_SubmitGPUCommandBuffer(commands)) goto done;
        frames++;
    }
    if (frames == 0) {
        SDL_SetError("no frames in stream");
        goto done;
    }
    if (!capture(device, color, argv[3])) goto done;
    if (windowed && !closed) show_last_frame();
    printf("Rendered %d frames using %s; recorded %d for presentation; captured %s\n",
           frames, SDL_GetGPUDeviceDriver(device), presented, argv[3]);
    result = 0;

done:
    if (result) fprintf(stderr, "NoGFX after %d frames: %s\n", frames, SDL_GetError());
    if (device) {
        SDL_WaitForGPUIdle(device);
        release_grid(&grid, device);
        if (pipeline) SDL_ReleaseGPUGraphicsPipeline(device, pipeline);
        if (vertex) SDL_ReleaseGPUShader(device, vertex);
        if (fragment) SDL_ReleaseGPUShader(device, fragment);
        if (color) SDL_ReleaseGPUTexture(device, color);
        if (depth) SDL_ReleaseGPUTexture(device, depth);
        if (claimed) SDL_ReleaseWindowFromGPUDevice(device, window);
        SDL_DestroyGPUDevice(device);
    }
    if (window) SDL_DestroyWindow(window);
    SDL_Quit();
    return result;
}
