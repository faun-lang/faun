#include <SDL3/SDL.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

enum { Width = 640, Height = 480, MaxDraws = 64 };
static const SDL_GPUTextureFormat color_format = SDL_GPU_TEXTUREFORMAT_R8G8B8A8_UNORM;
static const SDL_GPUTextureFormat depth_format = SDL_GPU_TEXTUREFORMAT_D32_FLOAT;

typedef struct {
    unsigned shape;
    float yaw, pitch, x, y, scale;
} Draw;

typedef struct {
    SDL_FColor clear;
    size_t count;
    Draw draws[MaxDraws];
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

static FrameRead read_frame(Frame *frame) {
    unsigned char header[8];
    const size_t size = fread(header, 1, sizeof header, stdin);
    if (size == 0 && feof(stdin) && !ferror(stdin)) return StreamEnded;
    if (size != sizeof header || memcmp(header, "NGF1", 4) != 0 || header[7] > MaxDraws) {
        SDL_SetError("invalid NGF1 frame header");
        return StreamInvalid;
    }
    frame->clear = (SDL_FColor){header[4] / 255.0f, header[5] / 255.0f, header[6] / 255.0f, 1};
    frame->count = header[7];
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

static SDL_GPUShader *load_shader(SDL_GPUDevice *device, const char *directory,
                                  const char *name, SDL_GPUShaderStage stage, bool metal) {
    char path[4096];
    if (SDL_snprintf(path, sizeof path, "%s/%s", directory, name) >= (int)sizeof path) {
        SDL_SetError("shader path is too long");
        return NULL;
    }
    size_t size = 0;
    void *bytes = SDL_LoadFile(path, &size);
    if (!bytes) return NULL;
    SDL_GPUShader *shader = SDL_CreateGPUShader(device, &(SDL_GPUShaderCreateInfo){
        .code = bytes, .code_size = size, .entrypoint = metal ? "main0" : "main",
        .format = metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV, .stage = stage,
        .num_uniform_buffers = stage == SDL_GPU_SHADERSTAGE_VERTEX ? 1 : 0,
    });
    SDL_free(bytes);
    return shader;
}

static SDL_GPUTexture *target(SDL_GPUDevice *device, SDL_GPUTextureFormat format,
                              SDL_GPUTextureUsageFlags usage) {
    return SDL_CreateGPUTexture(device, &(SDL_GPUTextureCreateInfo){
        .type = SDL_GPU_TEXTURETYPE_2D, .format = format, .usage = usage,
        .width = Width, .height = Height, .layer_count_or_depth = 1, .num_levels = 1,
    });
}

static void render(SDL_GPUCommandBuffer *commands, SDL_GPUGraphicsPipeline *pipeline,
                   SDL_GPUTexture *color, SDL_GPUTexture *depth, const Frame *frame) {
    SDL_GPURenderPass *pass = SDL_BeginGPURenderPass(commands, &(SDL_GPUColorTargetInfo){
        .texture = color, .clear_color = frame->clear,
        .load_op = SDL_GPU_LOADOP_CLEAR, .store_op = SDL_GPU_STOREOP_STORE,
    }, 1, &(SDL_GPUDepthStencilTargetInfo){
        .texture = depth, .clear_depth = 1.0f,
        .load_op = SDL_GPU_LOADOP_CLEAR, .store_op = SDL_GPU_STOREOP_DONT_CARE,
        .stencil_load_op = SDL_GPU_LOADOP_DONT_CARE, .stencil_store_op = SDL_GPU_STOREOP_DONT_CARE,
    });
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

    if (!windowed && !metal) SDL_SetHint(SDL_HINT_VIDEO_DRIVER, "offscreen");
    if (!SDL_Init(SDL_INIT_VIDEO)) goto done;
    device = SDL_CreateGPUDevice(metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV, true, argv[4]);
    if (!device) goto done;
    if (windowed) {
        window = SDL_CreateWindow("Faun NoGFX", Width, Height, SDL_WINDOW_RESIZABLE);
        if (!window || !SDL_ClaimWindowForGPUDevice(device, window)) goto done;
        claimed = true;
    }
    vertex = load_shader(device, argv[2], metal ? "cube.vert.msl" : "cube.vert.spv", SDL_GPU_SHADERSTAGE_VERTEX, metal);
    fragment = load_shader(device, argv[2], metal ? "cube.frag.msl" : "cube.frag.spv", SDL_GPU_SHADERSTAGE_FRAGMENT, metal);
    if (!vertex || !fragment) goto done;

    const SDL_GPUColorTargetDescription output = {.format = color_format};
    pipeline = SDL_CreateGPUGraphicsPipeline(device, &(SDL_GPUGraphicsPipelineCreateInfo){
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

        SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(device);
        if (!commands) goto done;
        render(commands, pipeline, color, depth, &frame);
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
