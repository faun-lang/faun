#include "../controller.h"
#include <stdio.h>

enum { Chunks = 8, Tiles = 1024, ChunkBytes = Tiles * 4, Slots = 2,
       Queue = 8, Width = 640, Height = 384, ImageBytes = Width * Height * 4 };
static const SDL_GPUTextureFormat format = SDL_GPU_TEXTUREFORMAT_R8G8B8A8_UNORM;
static const SDL_FColor background = {0.035f, 0.047f, 0.065f, 1};

typedef struct { unsigned left, right, offset; } View;
typedef struct {
    SDL_GPUBuffer *buffer;
    int chunk;
    Uint64 last_use;
} Slot;

typedef struct {
    SDL_GPUDevice *device;
    SDL_GPUTexture *target;
    SDL_GPUGraphicsPipeline *draw;
    SDL_GPUTransferBuffer *upload;
    SDL_GPUFence *fences[Queue];
    Slot slots[Slots];
    Uint64 submitted, completed, staging_use;
    unsigned uploads;
} Terrain;

typedef struct { View view; Uint8 retire, slot, chunk, draws; } Frame;

static bool view_from(SDL_Process *controller, Uint8 key, View *view) {
    Uint8 p[4];
    if (!controller_send(controller, key) || !controller_read(controller, p, sizeof p)) return false;
    if (p[0] != 'F' || p[2] >= Chunks || p[2] != p[1] + 1 || p[3] >= 16)
        return SDL_SetError("invalid terrain view");
    *view = (View){.left = p[1], .right = p[2], .offset = p[3]};
    return true;
}

static SDL_GPUShader *shader(SDL_GPUDevice *device, const char *dir, bool metal, bool vertex) {
    char path[4096];
    if (SDL_snprintf(path, sizeof path, "%s/terrain.%s.%s", dir, vertex ? "vert" : "frag",
                     metal ? "msl" : "spv") >= (int)sizeof path) {
        SDL_SetError("shader path too long");
        return NULL;
    }
    size_t size;
    void *bytes = SDL_LoadFile(path, &size);
    if (!bytes) return NULL;
    SDL_GPUShader *result = SDL_CreateGPUShader(device, &(SDL_GPUShaderCreateInfo){
        .code = bytes, .code_size = size, .entrypoint = metal ? "main0" : "main",
        .stage = vertex ? SDL_GPU_SHADERSTAGE_VERTEX : SDL_GPU_SHADERSTAGE_FRAGMENT,
        .format = metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV,
        .num_storage_buffers = vertex ? 1 : 0, .num_uniform_buffers = vertex ? 1 : 0,
    });
    SDL_free(bytes);
    return result;
}

static bool init(Terrain *terrain, const char *dir, bool metal) {
    SDL_GPUDevice *device = terrain->device;
    SDL_GPUShader *vertex = shader(device, dir, metal, true);
    if (!vertex) return false;
    SDL_GPUShader *fragment = shader(device, dir, metal, false);
    if (fragment) {
        const SDL_GPUColorTargetDescription target = {.format = format};
        terrain->draw = SDL_CreateGPUGraphicsPipeline(device, &(SDL_GPUGraphicsPipelineCreateInfo){
            .vertex_shader = vertex, .fragment_shader = fragment,
            .primitive_type = SDL_GPU_PRIMITIVETYPE_TRIANGLELIST,
            .target_info = {.color_target_descriptions = &target, .num_color_targets = 1},
        });
        SDL_ReleaseGPUShader(device, fragment);
    }
    SDL_ReleaseGPUShader(device, vertex);
    if (!terrain->draw) return false;
    terrain->target = SDL_CreateGPUTexture(device, &(SDL_GPUTextureCreateInfo){
        .type = SDL_GPU_TEXTURETYPE_2D, .format = format,
        .usage = SDL_GPU_TEXTUREUSAGE_COLOR_TARGET | SDL_GPU_TEXTUREUSAGE_SAMPLER,
        .width = Width, .height = Height, .num_levels = 1, .layer_count_or_depth = 1,
    });
    if (!terrain->target) return false;
    terrain->upload = SDL_CreateGPUTransferBuffer(device, &(SDL_GPUTransferBufferCreateInfo){
        .usage = SDL_GPU_TRANSFERBUFFERUSAGE_UPLOAD, .size = ChunkBytes,
    });
    if (!terrain->upload) return false;
    for (unsigned i = 0; i < Slots; ++i) {
        terrain->slots[i] = (Slot){.chunk = -1, .buffer = SDL_CreateGPUBuffer(device, &(SDL_GPUBufferCreateInfo){
            .usage = SDL_GPU_BUFFERUSAGE_GRAPHICS_STORAGE_READ, .size = ChunkBytes,
        })};
        if (!terrain->slots[i].buffer) return false;
    }
    return true;
}

static void release(Terrain *terrain) {
    SDL_GPUDevice *device = terrain->device;
    for (unsigned i = 0; i < Queue; ++i)
        if (terrain->fences[i]) SDL_ReleaseGPUFence(device, terrain->fences[i]);
    for (unsigned i = 0; i < Slots; ++i)
        if (terrain->slots[i].buffer) SDL_ReleaseGPUBuffer(device, terrain->slots[i].buffer);
    if (terrain->upload) SDL_ReleaseGPUTransferBuffer(device, terrain->upload);
    if (terrain->target) SDL_ReleaseGPUTexture(device, terrain->target);
    if (terrain->draw) SDL_ReleaseGPUGraphicsPipeline(device, terrain->draw);
}

static bool queue_full(const Terrain *terrain) {
    return terrain->submitted - terrain->completed == Queue;
}

static bool submit(Terrain *terrain, SDL_GPUCommandBuffer *commands) {
    SDL_GPUFence *fence = SDL_SubmitGPUCommandBufferAndAcquireFence(commands);
    if (!fence) return false;
    terrain->fences[terrain->submitted++ % Queue] = fence;
    return true;
}

static void collect_through(Terrain *terrain, Uint64 limit) {
    while (terrain->completed < limit) {
        SDL_GPUFence **fence = &terrain->fences[terrain->completed % Queue];
        if (!SDL_QueryGPUFence(terrain->device, *fence)) break;
        SDL_ReleaseGPUFence(terrain->device, *fence);
        *fence = NULL;
        ++terrain->completed;
    }
}

static Slot *resident(Terrain *terrain, unsigned chunk) {
    for (unsigned i = 0; i < Slots; ++i)
        if (terrain->slots[i].chunk == (int)chunk) return &terrain->slots[i];
    return NULL;
}

static bool upload(Terrain *terrain, Slot *slot, unsigned chunk, const Uint8 *chunks) {
    if (terrain->staging_use > terrain->completed || slot->chunk >= 0 ||
        slot->last_use > terrain->completed || queue_full(terrain))
        return SDL_SetError("Faun scheduled an upload without available storage");
    void *mapped = SDL_MapGPUTransferBuffer(terrain->device, terrain->upload, false);
    if (!mapped) return false;
    SDL_memcpy(mapped, chunks + chunk * ChunkBytes, ChunkBytes);
    SDL_UnmapGPUTransferBuffer(terrain->device, terrain->upload);
    SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(terrain->device);
    if (!commands) return false;
    SDL_GPUCopyPass *copy = SDL_BeginGPUCopyPass(commands);
    SDL_UploadToGPUBuffer(copy, &(SDL_GPUTransferBufferLocation){.transfer_buffer = terrain->upload},
        &(SDL_GPUBufferRegion){.buffer = slot->buffer, .size = ChunkBytes}, false);
    SDL_EndGPUCopyPass(copy);
    if (!submit(terrain, commands)) return false;
    // The draw can consume this upload on the same queue without a CPU wait.
    slot->chunk = (int)chunk;
    slot->last_use = terrain->staging_use = terrain->submitted;
    ++terrain->uploads;
    return true;
}

static bool frame_from(Terrain *terrain, SDL_Process *controller, Frame *frame) {
    const bool staging = terrain->staging_use <= terrain->completed && !queue_full(terrain);
    Uint8 ready = 0;
    for (unsigned i = 0; i < Slots; ++i)
        if (terrain->slots[i].last_use <= terrain->completed) ready |= (Uint8)(1u << i);
    const Uint8 input[] = {'g', (Uint8)terrain->slots[0].chunk, (Uint8)terrain->slots[1].chunk, ready, staging};
    SDL_IOStream *pipe = SDL_GetProcessInput(controller);
    Uint8 head[7], passes[6];
    if (!pipe || SDL_WriteIO(pipe, input, sizeof input) != sizeof input ||
        !controller_read(controller, head, sizeof head)) return false;
    if (head[1] >= Chunks || head[1] != head[0] + 1 || head[2] >= 16 || head[3] > 3 ||
        !(head[6] == 1 || head[6] == 2))
        return SDL_SetError("malformed terrain plan header");
    if (!controller_read(controller, passes, head[6] * 3)) return false;
    const bool uploads = head[6] == 2;
    const Uint8 *draw = passes + (uploads ? 3 : 0);
    if (draw[0] != 'D' || draw[1] & ~6u || draw[2] != 0)
        return SDL_SetError("invalid terrain draw access");
    if (uploads && (head[4] >= Slots || head[5] >= Chunks || passes[0] != 'U' ||
        passes[1] != 1 || passes[2] != (2u << head[4]) || !(draw[1] & passes[2])))
        return SDL_SetError("invalid terrain upload access");
    if (!uploads && (head[4] != 255 || head[5] != 255))
        return SDL_SetError("terrain plan names an upload that is not present");
    *frame = (Frame){.view = {.left = head[0], .right = head[1], .offset = head[2]},
                     .retire = head[3], .slot = head[4], .chunk = head[5], .draws = draw[1]};
    return true;
}

static bool apply(Terrain *terrain, Frame frame, const Uint8 *chunks) {
    for (unsigned i = 0; i < Slots; ++i)
        if (frame.retire & (1u << i)) terrain->slots[i].chunk = -1;
    if (frame.slot != 255 && !upload(terrain, &terrain->slots[frame.slot], frame.chunk, chunks)) return false;
    for (unsigned i = 0; i < Slots; ++i) {
        if (!(frame.draws & (2u << i))) continue;
        const int chunk = terrain->slots[i].chunk;
        if (chunk != (int)frame.view.left && chunk != (int)frame.view.right)
            return SDL_SetError("Faun draw names an unbound terrain slot");
    }
    return true;
}

typedef enum { Drawn, Skipped, DrawFailed } Render;
typedef struct { SDL_GPUTransferBuffer *readback; unsigned repeats; } Capture;

static Render render(Terrain *terrain, SDL_Window *window, Frame frame, Capture capture) {
    const View view = frame.view;
    if (queue_full(terrain)) return Skipped;
    SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(terrain->device);
    if (!commands) return DrawFailed;
    SDL_GPUTexture *backbuffer = NULL;
    Uint32 w = 0, h = 0;
    if (window && !SDL_AcquireGPUSwapchainTexture(commands, window, &backbuffer, &w, &h)) {
        SDL_CancelGPUCommandBuffer(commands);
        return DrawFailed;
    }
    if (window && !backbuffer) {
        return SDL_CancelGPUCommandBuffer(commands) ? Skipped : DrawFailed;
    }
    SDL_GPURenderPass *pass = SDL_BeginGPURenderPass(commands, &(SDL_GPUColorTargetInfo){
        .texture = terrain->target, .load_op = SDL_GPU_LOADOP_CLEAR,
        .store_op = SDL_GPU_STOREOP_STORE, .clear_color = background,
    }, 1, NULL);
    SDL_BindGPUGraphicsPipeline(pass, terrain->draw);
    Slot *drawn[2] = {0};
    for (unsigned i = 0; i < Slots; ++i) {
        if (frame.draws & (2u << i)) {
            Slot *slot = &terrain->slots[i];
            drawn[slot->chunk == (int)view.right] = slot;
        }
    }
    for (unsigned i = 0; i < 2; ++i) {
        if (!drawn[i]) continue;
        const struct { float pane, offset; Uint32 chunk, pad; } uniform = {
            .pane = (float)i, .offset = (float)view.offset / 16, .chunk = (Uint32)drawn[i]->chunk,
        };
        SDL_PushGPUVertexUniformData(commands, 0, &uniform, sizeof uniform);
        SDL_BindGPUVertexStorageBuffers(pass, 0, &drawn[i]->buffer, 1);
        for (unsigned r = 0; r <= capture.repeats; ++r) SDL_DrawGPUPrimitives(pass, 6, Tiles, 0, 0);
    }
    SDL_EndGPURenderPass(pass);
    if (capture.readback) {
        SDL_GPUCopyPass *copy = SDL_BeginGPUCopyPass(commands);
        SDL_DownloadFromGPUTexture(copy, &(SDL_GPUTextureRegion){.texture = terrain->target,
            .w = Width, .h = Height, .d = 1},
            &(SDL_GPUTextureTransferInfo){.transfer_buffer = capture.readback});
        SDL_EndGPUCopyPass(copy);
    }
    if (backbuffer) SDL_BlitGPUTexture(commands, &(SDL_GPUBlitInfo){
        .source = {.texture = terrain->target, .w = Width, .h = Height},
        .destination = {.texture = backbuffer, .w = w, .h = h},
        .load_op = SDL_GPU_LOADOP_DONT_CARE, .filter = SDL_GPU_FILTER_NEAREST,
    });
    if (!submit(terrain, commands)) return DrawFailed;
    for (unsigned i = 0; i < 2; ++i)
        if (drawn[i]) drawn[i]->last_use = terrain->submitted;
    return Drawn;
}

static bool until(Terrain *terrain, Uint64 serial) {
    const Uint64 deadline = SDL_GetTicks() + 5000;
    while (terrain->completed < serial) {
        collect_through(terrain, serial);
        if (terrain->completed >= serial) return true;
        if (SDL_GetTicks() >= deadline) return SDL_SetError("terrain fence did not complete");
        SDL_Delay(1);
    }
    return true;
}

static bool image(SDL_GPUDevice *device, SDL_GPUTransferBuffer *capture, const Uint8 *chunks,
                  int left, int right, const char *path) {
    const Uint8 *pixels = SDL_MapGPUTransferBuffer(device, capture, false);
    if (!pixels) return false;
    const float colors[][3] = {{0.16f, 0.78f, 0.35f}, {0.95f, 0.62f, 0.18f}, {0.2f, 0.56f, 0.95f}};
    const int names[] = {left, right};
    bool ok = true;
    for (unsigned y = 0; y < 32 && ok; ++y) {
        for (unsigned x = 0; x < 32 && ok; ++x) {
            const int chunk = names[x / 16];
            const unsigned local_x = (x + 16) % 32;
            const unsigned px = x * (Width / 32) + Width / 64;
            const unsigned py = y * (Height / 32) + Height / 64;
            const Uint8 *pixel = pixels + (py * Width + px) * 4;
            const Uint8 height = chunk < 0 ? 0 : chunks[(chunk * Tiles + y * 32 + local_x) * 4];
            const float shade = (0.42f + (float)height / 510) * (height % 44 < 4 ? 0.70f : 1);
            const float clear[] = {background.r, background.g, background.b};
            for (unsigned c = 0; c < 3; ++c) {
                const float expected = 255 * (chunk < 0 ? clear[c] : shade * colors[chunk % 3][c]);
                if (SDL_fabsf((float)pixel[c] - expected) > 1.5f) {
                    ok = SDL_SetError("terrain %d/%d, tile %u,%u: channel %u is %u, expected %.1f",
                                      left, right, x, y, c, pixel[c], expected);
                    break;
                }
            }
        }
    }
    if (ok && path) {
        SDL_Surface *surface = SDL_CreateSurfaceFrom(Width, Height, SDL_PIXELFORMAT_RGBA32,
                                                     (void *)pixels, Width * 4);
        ok = surface && SDL_SaveBMP(surface, path);
        if (surface) SDL_DestroySurface(surface);
    }
    SDL_UnmapGPUTransferBuffer(device, capture);
    return ok;
}

static bool verify(Terrain *terrain, SDL_Process *controller, const Uint8 *chunks,
                   SDL_GPUTransferBuffer *captures[3], const char *path) {
    Frame first, blocked, old, partial, settled;
    if (!frame_from(terrain, controller, &first) || first.slot != 0 ||
        !apply(terrain, first, chunks) || !frame_from(terrain, controller, &blocked) ||
        blocked.slot != 255 || blocked.draws != 2)
        return SDL_SetError("Faun did not defer a second upload while staging was occupied");
    puts("Faun deferred a second upload with a resident slot free");
    if (!until(terrain, terrain->submitted) ||
        !frame_from(terrain, controller, &old) || old.slot != 1 || !apply(terrain, old, chunks) ||
        render(terrain, NULL, old, (Capture){.readback = captures[0], .repeats = 96}) != Drawn)
        return false;

    const Uint64 old_draw = terrain->submitted;
    const bool pending = !SDL_QueryGPUFence(terrain->device, terrain->fences[(old_draw - 1) % Queue]);
    View stepped;
    if (!view_from(controller, 'R', &stepped) || stepped.left != 1 ||
        !until(terrain, terrain->staging_use) || !frame_from(terrain, controller, &partial) ||
        partial.slot != 255 || partial.retire != 1 || partial.draws != 4 || !apply(terrain, partial, chunks))
        return SDL_SetError("Faun did not retire and defer the slot whose draw was still in flight");
    if (resident(terrain, old.view.left)) return SDL_SetError("retired mapping still present");
    printf("Faun planned partial frame; old draw fence %s at camera move\n",
           pending ? "observed pending" : "not observed pending");
    if (render(terrain, NULL, partial, (Capture){.readback = captures[1]}) != Drawn)
        return false;
    if (!until(terrain, old_draw) ||
        !frame_from(terrain, controller, &settled) || settled.slot != 0 || settled.chunk != 2 ||
        !apply(terrain, settled, chunks) || terrain->uploads != 3 ||
        render(terrain, NULL, settled, (Capture){.readback = captures[2]}) != Drawn ||
        !until(terrain, terrain->submitted)) return false;
    if (!image(terrain->device, captures[0], chunks, 0, 1, NULL) ||
        !image(terrain->device, captures[1], chunks, 1, -1, NULL) ||
        !image(terrain->device, captures[2], chunks, 1, 2, path)) return false;
    puts("3,072 tile-center samples match: old 0/1, scrolled 1/missing, settled 1/2");
    return true;
}

static bool scripted(Terrain *terrain, SDL_Process *controller, const Uint8 *chunks, const char *path) {
    SDL_GPUTransferBuffer *captures[3] = {0};
    bool ok = true;
    for (unsigned i = 0; i < 3; ++i) {
        captures[i] = SDL_CreateGPUTransferBuffer(terrain->device, &(SDL_GPUTransferBufferCreateInfo){
            .usage = SDL_GPU_TRANSFERBUFFERUSAGE_DOWNLOAD, .size = ImageBytes,
        });
        if (!captures[i]) { ok = false; break; }
    }
    if (ok) ok = verify(terrain, controller, chunks, captures, path);
    for (unsigned i = 0; i < 3; ++i)
        if (captures[i]) SDL_ReleaseGPUTransferBuffer(terrain->device, captures[i]);
    return ok;
}

static bool interactive(Terrain *terrain, SDL_Window *window, SDL_Process *controller, const Uint8 *chunks) {
    View view;
    if (!view_from(controller, 't', &view)) return false;
    for (;;) {
        SDL_Event event;
        while (SDL_PollEvent(&event)) {
            if (event.type == SDL_EVENT_QUIT || event.type == SDL_EVENT_WINDOW_CLOSE_REQUESTED) return true;
            if (event.type != SDL_EVENT_KEY_DOWN) continue;
            if (event.key.key == SDLK_ESCAPE) return true;
            const Uint8 key = event.key.key == SDLK_LEFT ? 'l' : event.key.key == SDLK_RIGHT ? 'r' :
                event.key.key == SDLK_PAGEUP ? 'L' : event.key.key == SDLK_PAGEDOWN ? 'R' : 0;
            if (key && !view_from(controller, key, &view)) return false;
        }
        collect_through(terrain, terrain->submitted);
        Frame frame;
        if (!frame_from(terrain, controller, &frame) || !apply(terrain, frame, chunks) ||
            render(terrain, window, frame, (Capture){0}) == DrawFailed) return false;
        SDL_Delay(8);
    }
}

int main(int argc, char **argv) {
    if (argc != 6 || (SDL_strcmp(argv[1], "vulkan") && SDL_strcmp(argv[1], "metal")) ||
        (SDL_strcmp(argv[4], "window") && SDL_strcmp(argv[4], "test"))) {
        fprintf(stderr, "Usage: terrain BACKEND SHADERS CONTROLLER (window|test) OUTPUT.bmp\n");
        return 2;
    }
    const bool metal = SDL_strcmp(argv[1], "metal") == 0, windowed = SDL_strcmp(argv[4], "window") == 0;
    if (!metal && !windowed) SDL_SetHint(SDL_HINT_VIDEO_DRIVER, "offscreen");
    if (!SDL_Init(SDL_INIT_VIDEO)) { fprintf(stderr, "SDL: %s\n", SDL_GetError()); return 1; }
    Terrain terrain = {.device = SDL_CreateGPUDevice(metal ? SDL_GPU_SHADERFORMAT_MSL :
                                                     SDL_GPU_SHADERFORMAT_SPIRV, true, argv[1])};
    SDL_Window *window = NULL;
    SDL_Process *controller = NULL;
    bool claimed = false, ok = false;
    if (terrain.device && init(&terrain, argv[2], metal)) {
        const char *args[] = {argv[3], NULL};
        controller = SDL_CreateProcess(args, true);
        Uint8 seed[4 + Chunks * ChunkBytes];
        if (controller && controller_read(controller, seed, sizeof seed)) {
            if (SDL_memcmp(seed, "NGT1", 4)) SDL_SetError("invalid terrain seed");
            else if (windowed) {
                window = SDL_CreateWindow("Faun Terrain", Width, Height, SDL_WINDOW_RESIZABLE);
                claimed = window && SDL_ClaimWindowForGPUDevice(terrain.device, window);
                if (claimed) ok = interactive(&terrain, window, controller, seed + 4);
            } else ok = scripted(&terrain, controller, seed + 4, argv[5]);
        }
    }
    if (!ok) fprintf(stderr, "terrain: %s\n", SDL_GetError());
    if (controller) controller_stop(controller);
    if (terrain.device) {
        SDL_WaitForGPUIdle(terrain.device); // Teardown only.
        release(&terrain);
        if (claimed) SDL_ReleaseWindowFromGPUDevice(terrain.device, window);
        SDL_DestroyGPUDevice(terrain.device);
    }
    if (window) SDL_DestroyWindow(window);
    SDL_Quit();
    return ok ? 0 : 1;
}
