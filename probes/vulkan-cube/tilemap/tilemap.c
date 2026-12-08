#include "../controller.h"
#include <stdio.h>
#include <string.h>

enum { Width = 600, Height = 400, Tile = 25, Pages = 4, MapBytes = 64 * 48 * 2, Texels = 8 * 8 * 4 };
static const SDL_GPUTextureFormat format = SDL_GPU_TEXTUREFORMAT_R8G8B8A8_UNORM;

typedef struct {
    SDL_GPUBuffer *map;
    SDL_GPUTexture *target, *pages[Pages];
    SDL_GPUSampler *sampler;
    SDL_GPUGraphicsPipeline *pipeline;
    Uint32 page_count;
} Map;

typedef struct { Uint32 width, height, offset; } UploadPage;
typedef struct { Uint32 x, y, layer, pad; } View;

static SDL_GPUTexture *texture(SDL_GPUDevice *device, Uint32 w, Uint32 h, Uint32 layers,
                               SDL_GPUTextureUsageFlags usage) {
    return SDL_CreateGPUTexture(device, &(SDL_GPUTextureCreateInfo){
        .type = layers == 1 ? SDL_GPU_TEXTURETYPE_2D : SDL_GPU_TEXTURETYPE_2D_ARRAY,
        .format = format, .usage = usage, .width = w, .height = h,
        .layer_count_or_depth = layers, .num_levels = 1,
    });
}

static bool upload(SDL_GPUDevice *device, Map *map, const Uint8 *packet, bool mixed) {
    for (size_t i = 0; i < MapBytes; ++i)
        if (packet[i] >= Pages) return SDL_SetError("invalid tile page at index %zu", i);
    const Uint32 widths[Pages] = {8, 16, 24, 16}, heights[Pages] = {8, 8, 16, 24};
    UploadPage layout[Pages];
    Uint32 total = MapBytes;
    for (unsigned i = 0; i < Pages; ++i) {
        const Uint32 w = mixed ? widths[i] : 8, h = mixed ? heights[i] : 8;
        layout[i] = (UploadPage){w, h, total};
        total += w * h * 4;
    }
    map->page_count = mixed ? Pages : 1;
    for (Uint32 i = 0; i < map->page_count; ++i) {
        map->pages[i] = texture(device, layout[i].width, layout[i].height, mixed ? 1 : Pages,
                                SDL_GPU_TEXTUREUSAGE_SAMPLER);
        if (!map->pages[i]) return false;
    }
    map->map = SDL_CreateGPUBuffer(device, &(SDL_GPUBufferCreateInfo){
        .usage = SDL_GPU_BUFFERUSAGE_GRAPHICS_STORAGE_READ, .size = MapBytes,
    });
    if (!map->map) return false;

    SDL_GPUTransferBuffer *staging = SDL_CreateGPUTransferBuffer(device, &(SDL_GPUTransferBufferCreateInfo){
        .usage = SDL_GPU_TRANSFERBUFFERUSAGE_UPLOAD, .size = total,
    });
    if (!staging) return false;
    bool ok = false;
    Uint8 *mapped = SDL_MapGPUTransferBuffer(device, staging, false);
    if (mapped) {
        memcpy(mapped, packet, MapBytes);
        for (unsigned i = 0; i < Pages; ++i) {
            const UploadPage page = layout[i];
            const Uint8 *art = packet + MapBytes + i * Texels;
            for (Uint32 y = 0; y < page.height; ++y)
                for (Uint32 x = 0; x < page.width; ++x)
                    memcpy(mapped + page.offset + (y * page.width + x) * 4,
                           art + (y * 8 / page.height * 8 + x * 8 / page.width) * 4, 4);
        }
        SDL_UnmapGPUTransferBuffer(device, staging);
        SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(device);
        if (commands) {
            SDL_GPUCopyPass *copy = SDL_BeginGPUCopyPass(commands);
            SDL_UploadToGPUBuffer(copy, &(SDL_GPUTransferBufferLocation){.transfer_buffer = staging},
                &(SDL_GPUBufferRegion){.buffer = map->map, .size = MapBytes}, false);
            for (unsigned i = 0; i < Pages; ++i) {
                const UploadPage page = layout[i];
                SDL_UploadToGPUTexture(copy, &(SDL_GPUTextureTransferInfo){
                    .transfer_buffer = staging, .offset = page.offset,
                }, &(SDL_GPUTextureRegion){
                    .texture = map->pages[mixed ? i : 0], .layer = mixed ? 0 : i,
                    .w = page.width, .h = page.height, .d = 1,
                }, false);
            }
            SDL_EndGPUCopyPass(copy);
            ok = SDL_SubmitGPUCommandBuffer(commands);
        }
    }
    SDL_ReleaseGPUTransferBuffer(device, staging);
    if (ok) printf("one scene upload: %u bytes; %u texture bindings\n", total, map->page_count);
    return ok;
}

static SDL_GPUShader *load_shader(SDL_GPUDevice *device, const char *dir, const char *name,
                                  bool metal, bool vertex, Uint32 samplers) {
    char path[4096];
    if (SDL_snprintf(path, sizeof path, "%s/%s.%s", dir, name, metal ? "msl" : "spv") >= (int)sizeof path) {
        SDL_SetError("shader path is too long");
        return NULL;
    }
    size_t size;
    void *bytes = SDL_LoadFile(path, &size);
    if (!bytes) return NULL;
    SDL_GPUShader *shader = SDL_CreateGPUShader(device, &(SDL_GPUShaderCreateInfo){
        .code = bytes, .code_size = size, .entrypoint = metal ? "main0" : "main",
        .format = metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV,
        .stage = vertex ? SDL_GPU_SHADERSTAGE_VERTEX : SDL_GPU_SHADERSTAGE_FRAGMENT,
        .num_samplers = vertex ? 0 : samplers, .num_storage_buffers = vertex ? 1 : 0,
        .num_uniform_buffers = vertex ? 1 : 0,
    });
    SDL_free(bytes);
    return shader;
}

static bool setup_pipeline(SDL_GPUDevice *device, Map *map, const char *dir, bool metal, bool mixed) {
    SDL_GPUShader *vertex = load_shader(device, dir, "tile.vert", metal, true, 0);
    if (!vertex) return false;
    SDL_GPUShader *fragment = load_shader(device, dir, mixed ? "mixed.frag" : "tile.frag",
                                          metal, false, map->page_count);
    if (fragment) {
        const SDL_GPUColorTargetDescription color = {.format = format};
        map->pipeline = SDL_CreateGPUGraphicsPipeline(device, &(SDL_GPUGraphicsPipelineCreateInfo){
            .vertex_shader = vertex, .fragment_shader = fragment,
            .primitive_type = SDL_GPU_PRIMITIVETYPE_TRIANGLELIST,
            .target_info = {.color_target_descriptions = &color, .num_color_targets = 1},
        });
        SDL_ReleaseGPUShader(device, fragment);
    }
    SDL_ReleaseGPUShader(device, vertex);
    if (!map->pipeline) return false;
    map->sampler = SDL_CreateGPUSampler(device, &(SDL_GPUSamplerCreateInfo){
        .min_filter = SDL_GPU_FILTER_NEAREST, .mag_filter = SDL_GPU_FILTER_NEAREST,
    });
    map->target = texture(device, Width, Height, 1, SDL_GPU_TEXTUREUSAGE_COLOR_TARGET | SDL_GPU_TEXTUREUSAGE_SAMPLER);
    return map->sampler && map->target;
}

static bool get_view(SDL_Process *controller, Uint8 key, View *view) {
    Uint8 bytes[5];
    if (!controller_send(controller, key) || !controller_read(controller, bytes, sizeof bytes)) return false;
    *view = (View){bytes[0] + 256u * bytes[1], bytes[2] + 256u * bytes[3], bytes[4], 0};
    if (view->x > 1000 || view->y > 800 || view->layer > 1)
        return SDL_SetError("invalid view packet");
    return true;
}

static void draw(SDL_GPUCommandBuffer *commands, const Map *map, const View *view) {
    SDL_PushGPUVertexUniformData(commands, 0, view, sizeof *view);
    SDL_GPURenderPass *pass = SDL_BeginGPURenderPass(commands, &(SDL_GPUColorTargetInfo){
        .texture = map->target, .load_op = SDL_GPU_LOADOP_CLEAR, .store_op = SDL_GPU_STOREOP_STORE,
    }, 1, NULL);
    SDL_GPUTextureSamplerBinding pages[Pages];
    for (Uint32 i = 0; i < map->page_count; ++i)
        pages[i] = (SDL_GPUTextureSamplerBinding){.texture = map->pages[i], .sampler = map->sampler};
    SDL_BindGPUGraphicsPipeline(pass, map->pipeline);
    SDL_BindGPUVertexStorageBuffers(pass, 0, &map->map, 1);
    SDL_BindGPUFragmentSamplers(pass, 0, pages, map->page_count);
    SDL_DrawGPUPrimitives(pass, 6, (Width / Tile + 1) * (Height / Tile + 1), 0, 0);
    SDL_EndGPURenderPass(pass);
}

static bool capture(SDL_GPUDevice *device, const Map *map, const View *view, const char *path) {
    SDL_GPUTransferBuffer *buffer = SDL_CreateGPUTransferBuffer(device, &(SDL_GPUTransferBufferCreateInfo){
        .usage = SDL_GPU_TRANSFERBUFFERUSAGE_DOWNLOAD, .size = Width * Height * 4,
    });
    if (!buffer) return false;
    bool ok = false;
    SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(device);
    if (commands) {
        draw(commands, map, view);
        SDL_GPUCopyPass *copy = SDL_BeginGPUCopyPass(commands);
        SDL_DownloadFromGPUTexture(copy, &(SDL_GPUTextureRegion){
            .texture = map->target, .w = Width, .h = Height, .d = 1,
        }, &(SDL_GPUTextureTransferInfo){.transfer_buffer = buffer});
        SDL_EndGPUCopyPass(copy);
        SDL_GPUFence *fence = SDL_SubmitGPUCommandBufferAndAcquireFence(commands);
        if (fence) {
            if (SDL_WaitForGPUFences(device, true, &fence, 1)) {
                void *pixels = SDL_MapGPUTransferBuffer(device, buffer, false);
                if (pixels) {
                    SDL_Surface *surface = SDL_CreateSurfaceFrom(Width, Height, SDL_PIXELFORMAT_RGBA32,
                                                                 pixels, Width * 4);
                    if (surface) {
                        ok = SDL_SaveBMP(surface, path);
                        SDL_DestroySurface(surface);
                    }
                    SDL_UnmapGPUTransferBuffer(device, buffer);
                }
            }
            SDL_ReleaseGPUFence(device, fence);
        }
    }
    SDL_ReleaseGPUTransferBuffer(device, buffer);
    return ok;
}

static bool scripted(SDL_GPUDevice *device, const Map *map, SDL_Process *controller, const char *prefix) {
    const char *events[] = {"?", "RRRRDD", "T"};
    const char *names[] = {"initial", "scrolled", "survey"};
    View view;
    for (unsigned i = 0; i < SDL_arraysize(events); ++i) {
        for (const char *event = events[i]; *event; ++event)
            if (!get_view(controller, (Uint8)*event, &view)) return false;
        char path[4096];
        if (SDL_snprintf(path, sizeof path, "%s-%s.bmp", prefix, names[i]) >= (int)sizeof path)
            return SDL_SetError("capture path is too long");
        if (!capture(device, map, &view, path)) return false;
        printf("%s: camera (%u, %u), layer %u\n", names[i], view.x, view.y, view.layer);
    }
    return true;
}

static Uint8 control(SDL_Keycode key) {
    switch (key) {
    case SDLK_LEFT: return 'L';
    case SDLK_RIGHT: return 'R';
    case SDLK_UP: return 'U';
    case SDLK_DOWN: return 'D';
    case SDLK_TAB: return 'T';
    case SDLK_HOME: return '0';
    default: return 0;
    }
}

static bool present(SDL_GPUDevice *device, SDL_Window *window, const Map *map, const View *view) {
    SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(device);
    if (!commands) return false;
    SDL_GPUTexture *image;
    Uint32 w, h;
    if (!SDL_WaitAndAcquireGPUSwapchainTexture(commands, window, &image, &w, &h)) {
        SDL_CancelGPUCommandBuffer(commands);
        return false;
    }
    if (image) {
        draw(commands, map, view);
        Uint32 fit_w = w, fit_h = h;
        if ((Uint64)w * Height > (Uint64)h * Width)
            fit_w = (Uint32)SDL_max(1, (Uint64)h * Width / Height);
        else
            fit_h = (Uint32)SDL_max(1, (Uint64)w * Height / Width);
        SDL_BlitGPUTexture(commands, &(SDL_GPUBlitInfo){
            .source = {.texture = map->target, .w = Width, .h = Height},
            .destination = {.texture = image, .x = (w - fit_w) / 2, .y = (h - fit_h) / 2,
                            .w = fit_w, .h = fit_h},
            .load_op = SDL_GPU_LOADOP_CLEAR, .clear_color = {0.035f, 0.055f, 0.085f, 1.0f},
            .filter = SDL_GPU_FILTER_NEAREST,
        });
    }
    return SDL_SubmitGPUCommandBuffer(commands);
}

static bool interactive(SDL_GPUDevice *device, SDL_Window *window, const Map *map, SDL_Process *controller) {
    View view;
    if (!get_view(controller, '?', &view) || !present(device, window, map, &view)) return false;
    for (;;) {
        SDL_Event event;
        if (!SDL_WaitEvent(&event)) return false;
        if (event.type == SDL_EVENT_QUIT || event.type == SDL_EVENT_WINDOW_CLOSE_REQUESTED) return true;
        if (event.type == SDL_EVENT_KEY_DOWN) {
            if (event.key.key == SDLK_ESCAPE) return true;
            const Uint8 key = control(event.key.key);
            if (key && (!get_view(controller, key, &view) || !present(device, window, map, &view)))
                return false;
        }
        if (event.type == SDL_EVENT_WINDOW_PIXEL_SIZE_CHANGED || event.type == SDL_EVENT_WINDOW_EXPOSED ||
            event.type == SDL_EVENT_WINDOW_RESTORED)
            if (!present(device, window, map, &view)) return false;
    }
}

int main(int argc, char **argv) {
    if (argc != 6 || (strcmp(argv[1], "array") && strcmp(argv[1], "mixed")) ||
        (strcmp(argv[2], "vulkan") && strcmp(argv[2], "metal"))) {
        fprintf(stderr, "Usage: tilemap (array|mixed) (vulkan|metal) SHADERS CONTROLLER (window|CAPTURE_PREFIX)\n");
        return 2;
    }
    const bool mixed = strcmp(argv[1], "mixed") == 0, metal = strcmp(argv[2], "metal") == 0;
    const bool windowed = strcmp(argv[5], "window") == 0;
    if (!metal && !windowed) SDL_SetHint(SDL_HINT_VIDEO_DRIVER, "offscreen");
    if (!SDL_Init(SDL_INIT_VIDEO)) {
        fprintf(stderr, "SDL: %s\n", SDL_GetError());
        return 1;
    }
    SDL_GPUDevice *device = SDL_CreateGPUDevice(metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV,
                                                true, argv[2]);
    SDL_Window *window = NULL;
    SDL_Process *controller = NULL;
    Map map = {0};
    bool claimed = false, ok = false;
    if (device) {
        const char *args[] = {argv[4], NULL};
        controller = SDL_CreateProcess(args, true);
        Uint8 packet[4 + MapBytes + Pages * Texels];
        if (controller && controller_read(controller, packet, sizeof packet)) {
            if (memcmp(packet, "NGM1", 4)) SDL_SetError("invalid map packet");
            else if (upload(device, &map, packet + 4, mixed) && setup_pipeline(device, &map, argv[3], metal, mixed)) {
                if (windowed) {
                    window = SDL_CreateWindow("Faun Tile Map", Width, Height, SDL_WINDOW_RESIZABLE);
                    claimed = window && SDL_ClaimWindowForGPUDevice(device, window);
                    if (claimed) ok = interactive(device, window, &map, controller);
                } else {
                    ok = scripted(device, &map, controller, argv[5]);
                }
            }
        }
    }
    if (!ok) fprintf(stderr, "tile map: %s\n", SDL_GetError());
    if (controller) controller_stop(controller);
    if (device) {
        SDL_WaitForGPUIdle(device);
        if (map.pipeline) SDL_ReleaseGPUGraphicsPipeline(device, map.pipeline);
        if (map.sampler) SDL_ReleaseGPUSampler(device, map.sampler);
        for (unsigned i = 0; i < Pages; ++i) SDL_ReleaseGPUTexture(device, map.pages[i]);
        SDL_ReleaseGPUTexture(device, map.target);
        SDL_ReleaseGPUBuffer(device, map.map);
        if (claimed) SDL_ReleaseWindowFromGPUDevice(device, window);
        SDL_DestroyGPUDevice(device);
    }
    if (window) SDL_DestroyWindow(window);
    SDL_Quit();
    return ok ? 0 : 1;
}
