#include <SDL3/SDL.h>
#include <stdio.h>
#include <string.h>
#ifdef _WIN32
#include <fcntl.h>
#include <io.h>
#endif

enum { CaptureSize = 512, MaxImage = 4096, Samples = 3 };
static const SDL_GPUTextureFormat format = SDL_GPU_TEXTUREFORMAT_R8G8B8A8_UNORM;

typedef struct {
    SDL_GPUTexture *texture;
    Uint32 width, height;
} Image;

typedef struct {
    Image image;
    Uint32 generation;
} TextureSlot;

typedef struct {
    Uint8 x, y, span;
} Crop;

typedef struct {
    SDL_GPUTexture *target;
    SDL_GPUTransferBuffer *transfer;
    SDL_GPUFence *fence;
} Capture;

static SDL_GPUTexture *new_texture(SDL_GPUDevice *device, Uint32 width, Uint32 height,
                                   SDL_GPUTextureUsageFlags usage) {
    return SDL_CreateGPUTexture(device, &(SDL_GPUTextureCreateInfo){
        .type = SDL_GPU_TEXTURETYPE_2D, .format = format, .usage = usage,
        .width = width, .height = height, .layer_count_or_depth = 1, .num_levels = 1,
    });
}

static bool upload(SDL_GPUDevice *device, SDL_Surface *pixels, Image *image) {
    if (pixels->w < 1 || pixels->h < 1 || pixels->w > MaxImage || pixels->h > MaxImage)
        return SDL_SetError("viewer accepts images up to %dx%d", MaxImage, MaxImage);
    const Uint32 width = (Uint32)pixels->w, height = (Uint32)pixels->h;
    SDL_GPUTexture *texture = new_texture(device, width, height, SDL_GPU_TEXTUREUSAGE_SAMPLER);
    if (!texture) return false;
    bool ok = false;
    SDL_GPUTransferBuffer *transfer = SDL_CreateGPUTransferBuffer(device, &(SDL_GPUTransferBufferCreateInfo){
        .usage = SDL_GPU_TRANSFERBUFFERUSAGE_UPLOAD, .size = width * height * 4,
    });
    if (transfer) {
        Uint8 *data = SDL_MapGPUTransferBuffer(device, transfer, false);
        if (data) {
            for (Uint32 y = 0; y < height; ++y)
                memcpy(data + y * width * 4, (const Uint8 *)pixels->pixels + y * pixels->pitch, width * 4);
            SDL_UnmapGPUTransferBuffer(device, transfer);
            SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(device);
            if (commands) {
                SDL_GPUCopyPass *pass = SDL_BeginGPUCopyPass(commands);
                SDL_UploadToGPUTexture(pass, &(SDL_GPUTextureTransferInfo){.transfer_buffer = transfer},
                    &(SDL_GPUTextureRegion){.texture = texture, .w = width, .h = height, .d = 1}, false);
                SDL_EndGPUCopyPass(pass);
                ok = SDL_SubmitGPUCommandBuffer(commands);
            }
        }
        SDL_ReleaseGPUTransferBuffer(device, transfer);
    }
    if (!ok) {
        SDL_ReleaseGPUTexture(device, texture);
        return false;
    }
    *image = (Image){texture, width, height};
    return true;
}

static bool replace(SDL_GPUDevice *device, TextureSlot *slot, Image next) {
    if (slot->generation == SDL_MAX_UINT32) {
        SDL_ReleaseGPUTexture(device, next.texture);
        return SDL_SetError("texture generations exhausted");
    }
    SDL_GPUTexture *old = slot->image.texture;
    slot->image = next;
    ++slot->generation;
    // SDL retains native storage for commands that already reference it.
    SDL_ReleaseGPUTexture(device, old);
    return true;
}

static bool get_image(const TextureSlot *slot, Uint32 generation, Image *image) {
    if (!slot->image.texture || slot->generation != generation)
        return SDL_SetError("stale texture generation %u", (unsigned)generation);
    *image = slot->image;
    return true;
}

static void draw(SDL_GPUCommandBuffer *commands, Image image, Crop crop,
                 SDL_GPUTexture *target, Uint32 width, Uint32 height, bool fit) {
    const Uint32 w = SDL_max(1, image.width * crop.span / 255);
    const Uint32 h = SDL_max(1, image.height * crop.span / 255);
    Uint32 dw = width, dh = height;
    if (fit) {
        if ((Uint64)w * height > (Uint64)h * width) dh = (Uint32)SDL_max(1, (Uint64)h * width / w);
        else dw = (Uint32)SDL_max(1, (Uint64)w * height / h);
    }
    SDL_BlitGPUTexture(commands, &(SDL_GPUBlitInfo){
        .source = {.texture = image.texture,
                   .x = SDL_min(image.width - w, image.width * crop.x / 255),
                   .y = SDL_min(image.height - h, image.height * crop.y / 255), .w = w, .h = h},
        .destination = {.texture = target, .x = (width - dw) / 2, .y = (height - dh) / 2,
                        .w = dw, .h = dh},
        .load_op = SDL_GPU_LOADOP_CLEAR, .clear_color = {0.035f, 0.055f, 0.085f, 1.0f},
        .filter = SDL_GPU_FILTER_NEAREST,
    });
}

static bool prepare_capture(SDL_GPUDevice *device, Capture *capture) {
    capture->target = new_texture(device, CaptureSize, CaptureSize, SDL_GPU_TEXTUREUSAGE_COLOR_TARGET);
    if (!capture->target) return false;
    capture->transfer = SDL_CreateGPUTransferBuffer(device, &(SDL_GPUTransferBufferCreateInfo){
        .usage = SDL_GPU_TRANSFERBUFFERUSAGE_DOWNLOAD, .size = CaptureSize * CaptureSize * 4,
    });
    return capture->transfer != NULL;
}

static bool sample(SDL_GPUDevice *device, const TextureSlot *slot, Uint32 generation,
                   Capture *capture, unsigned repeat) {
    Image image;
    if (!get_image(slot, generation, &image)) return false;
    if (capture->fence) return SDL_SetError("capture slot is already in use");
    SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(device);
    if (!commands) return false;
    for (unsigned i = 0; i < repeat; ++i)
        draw(commands, image, (Crop){0, 0, 255}, capture->target, CaptureSize, CaptureSize, false);
    SDL_GPUCopyPass *pass = SDL_BeginGPUCopyPass(commands);
    SDL_DownloadFromGPUTexture(pass, &(SDL_GPUTextureRegion){
        .texture = capture->target, .w = CaptureSize, .h = CaptureSize, .d = 1,
    }, &(SDL_GPUTextureTransferInfo){.transfer_buffer = capture->transfer});
    SDL_EndGPUCopyPass(pass);
    capture->fence = SDL_SubmitGPUCommandBufferAndAcquireFence(commands);
    return capture->fence != NULL;
}

static bool check(SDL_GPUDevice *device, const Capture *capture, bool blue) {
    if (!capture->fence) return SDL_SetError("no submitted capture to check");
    if (!SDL_WaitForGPUFences(device, true, &capture->fence, 1)) return false;
    const Uint8 *pixels = SDL_MapGPUTransferBuffer(device, capture->transfer, false);
    if (!pixels) return false;
    const Uint8 *center = pixels + (CaptureSize / 2 * CaptureSize + CaptureSize / 2) * 4;
    const Uint8 expected[4] = {blue ? 0 : 255, 0, blue ? 255 : 0, 255};
    bool ok = memcmp(center, expected, sizeof expected) == 0;
    if (ok) printf("capture: %s\n", blue ? "blue" : "red");
    else SDL_SetError("expected %s; got RGBA %d %d %d %d", blue ? "blue" : "red",
                      center[0], center[1], center[2], center[3]);
    SDL_UnmapGPUTransferBuffer(device, capture->transfer);
    return ok;
}

static bool solid(SDL_GPUDevice *device, bool blue, Image *image) {
    SDL_Surface *surface = SDL_CreateSurface(blue ? 37 : 64, blue ? 53 : 64, SDL_PIXELFORMAT_RGBA32);
    if (!surface) return false;
    bool ok = SDL_FillSurfaceRect(surface, NULL, SDL_MapSurfaceRGB(surface, blue ? 0 : 255, 0, blue ? 255 : 0))
              && upload(device, surface, image);
    SDL_DestroySurface(surface);
    return ok;
}

static bool test_replacement(SDL_GPUDevice *device, TextureSlot *slot, Capture captures[Samples],
                             Image *prepared) {
#ifdef _WIN32
    if (_setmode(_fileno(stdin), _O_BINARY) == -1) return SDL_SetError("could not open binary fixture stream");
#endif
    unsigned char header[4];
    if (fread(header, 1, sizeof header, stdin) != sizeof header || memcmp(header, "NGT1", 4))
        return SDL_SetError("invalid texture test stream");
    for (unsigned i = 0; i < Samples; ++i)
        if (!prepare_capture(device, &captures[i])) return false;
    unsigned char step[3];
    unsigned checked = 0;
    bool stale_rejected = false, overlap = false;
    size_t bytes = 0;
    while ((bytes = fread(step, 1, sizeof step, stdin)) == sizeof step) {
        const unsigned a = step[1], b = step[2];
        switch (step[0]) {
        case 'R':
        case 'B': {
            const bool blue = step[0] == 'B';
            Image next;
            if (blue) {
                if (!prepared->texture) return SDL_SetError("no replacement staged");
                next = *prepared;
                *prepared = (Image){0};
            } else {
                if (!solid(device, true, prepared) || !solid(device, false, &next)) return false;
            }
            if (blue && captures[0].fence && captures[1].fence) {
                const bool pending_a = !SDL_QueryGPUFence(device, captures[0].fence);
                const bool pending_b = !SDL_QueryGPUFence(device, captures[1].fence);
                printf("at replacement: A %s, B %s\n", pending_a ? "pending" : "complete",
                       pending_b ? "pending" : "complete");
                overlap = pending_a && pending_b;
            }
            if (!replace(device, slot, next)) return false;
            break;
        }
        case 'D':
            // Keep the two old draws busy long enough to observe overlap on a CPU driver.
            if (b >= Samples || !sample(device, slot, a, &captures[b], b == 0 ? 512 : 1)) return false;
            break;
        case 'X': {
            Image unused;
            if (get_image(slot, a, &unused)) return SDL_SetError("stale generation resolved");
            SDL_ClearError();
            stale_rejected = true;
            puts("stale generation rejected");
            break;
        }
        case 'C':
            if (a >= Samples || (b != 'B' && b != 'R') || !check(device, &captures[a], b == 'B')) return false;
            ++checked;
            break;
        default:
            return SDL_SetError("invalid texture test command");
        }
    }
    if (ferror(stdin) || bytes != 0 || checked != Samples || !stale_rejected)
        return SDL_SetError("incomplete texture lifetime test");
    if (!overlap)
        puts("note: could not observe both old GPU fences outstanding; colors alone do not prove overlap");
    return true;
}

static bool crop_from(SDL_Process *controller, Uint8 key, Crop *crop) {
    SDL_IOStream *input = SDL_GetProcessInput(controller);
    SDL_IOStream *output = SDL_GetProcessOutput(controller);
    if (!input || !output || SDL_WriteIO(input, &key, 1) != 1) return false;
    Uint8 bytes[3];
    size_t ready = 0;
    const Uint64 deadline = SDL_GetTicks() + 1000;
    while (ready < sizeof bytes) {
        ready += SDL_ReadIO(output, bytes + ready, sizeof bytes - ready);
        if (ready == sizeof bytes) break;
        if (SDL_GetIOStatus(output) != SDL_IO_STATUS_NOT_READY || SDL_GetTicks() >= deadline)
            return SDL_SetError("Faun controller did not return a crop");
        SDL_Delay(1);
    }
    if (bytes[2] == 0 || (unsigned)bytes[0] + bytes[2] > 255 || (unsigned)bytes[1] + bytes[2] > 255)
        return SDL_SetError("invalid crop from Faun controller");
    *crop = (Crop){bytes[0], bytes[1], bytes[2]};
    return true;
}

static void stop_controller(SDL_Process *controller) {
    SDL_IOStream *input = SDL_GetProcessInput(controller);
    const char stop = 'q';
    if (input) SDL_WriteIO(input, &stop, 1);
    const Uint64 until = SDL_GetTicks() + 100;
    while (!SDL_WaitProcess(controller, false, NULL)) {
        if (SDL_GetTicks() >= until) {
            SDL_KillProcess(controller, true);
            SDL_WaitProcess(controller, true, NULL);
            break;
        }
        SDL_Delay(1);
    }
    SDL_DestroyProcess(controller);
}

static bool load_bmp(SDL_GPUDevice *device, const char *path, TextureSlot *slot) {
    SDL_Surface *bmp = SDL_LoadBMP(path);
    if (!bmp) return false;
    SDL_Surface *rgba = SDL_ConvertSurface(bmp, SDL_PIXELFORMAT_RGBA32);
    SDL_DestroySurface(bmp);
    if (!rgba) return false;
    Image next;
    const bool loaded = upload(device, rgba, &next);
    SDL_DestroySurface(rgba);
    return loaded && replace(device, slot, next);
}

static Uint8 control_key(SDL_Keycode key) {
    switch (key) {
    case SDLK_LEFT: return 'L';
    case SDLK_RIGHT: return 'R';
    case SDLK_UP: return 'U';
    case SDLK_DOWN: return 'D';
    case SDLK_EQUALS: case SDLK_PLUS: case SDLK_KP_PLUS: return '+';
    case SDLK_MINUS: case SDLK_KP_MINUS: return '-';
    case SDLK_0: case SDLK_HOME: return '0';
    default: return 0;
    }
}

static bool present(SDL_GPUDevice *device, SDL_Window *window, const TextureSlot *slot, Crop crop) {
    Image image;
    if (!get_image(slot, slot->generation, &image)) return false;
    SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(device);
    if (!commands) return false;
    SDL_GPUTexture *target = NULL;
    Uint32 width = 0, height = 0;
    if (!SDL_WaitAndAcquireGPUSwapchainTexture(commands, window, &target, &width, &height)) {
        SDL_CancelGPUCommandBuffer(commands);
        return false;
    }
    if (target) draw(commands, image, crop, target, width, height, true);
    return SDL_SubmitGPUCommandBuffer(commands);
}

static bool browse(SDL_GPUDevice *device, SDL_Window *window, SDL_Process *controller,
                   TextureSlot *slot, const char *path) {
    Crop crop;
    if (!crop_from(controller, '?', &crop) || !load_bmp(device, path, slot)) return false;
    SDL_PathInfo loaded = {0};
    SDL_GetPathInfo(path, &loaded);
    Uint64 next_check = 0;
    bool redraw = true, reload = false, warned = false;
    for (;;) {
        SDL_Event event;
        const bool got_event = SDL_WaitEventTimeout(&event, redraw ? 0 : 50);
        if (got_event) {
            switch (event.type) {
            case SDL_EVENT_QUIT:
            case SDL_EVENT_WINDOW_CLOSE_REQUESTED:
                return true;
            case SDL_EVENT_WINDOW_PIXEL_SIZE_CHANGED:
            case SDL_EVENT_WINDOW_EXPOSED:
            case SDL_EVENT_WINDOW_RESTORED:
                redraw = true;
                break;
            case SDL_EVENT_KEY_DOWN: {
                const SDL_Keycode key = event.key.key;
                if (key == SDLK_ESCAPE || key == SDLK_Q) return true;
                if (key == SDLK_R) reload = true;
                const Uint8 control = control_key(key);
                if (control) {
                    if (!crop_from(controller, control, &crop)) return false;
                    redraw = true;
                }
                break;
            }
            case SDL_EVENT_MOUSE_WHEEL:
                if (event.wheel.y != 0) {
                    if (!crop_from(controller, event.wheel.y > 0 ? '+' : '-', &crop)) return false;
                    redraw = true;
                }
                break;
            }
        }
        const Uint64 now = SDL_GetTicks();
        if (reload || now >= next_check) {
            SDL_PathInfo current;
            if (SDL_GetPathInfo(path, &current) &&
                (reload || current.modify_time != loaded.modify_time || current.size != loaded.size)) {
                if (load_bmp(device, path, slot)) {
                    loaded = current;
                    warned = false;
                    redraw = true;
                    SDL_Log("texture generation %u: %ux%u", (unsigned)slot->generation,
                            (unsigned)slot->image.width, (unsigned)slot->image.height);
                } else if (!warned) {
                    SDL_LogWarn(SDL_LOG_CATEGORY_APPLICATION, "keeping previous image: %s", SDL_GetError());
                    warned = true;
                }
            }
            reload = false;
            next_check = now + 250;
        }
        if (redraw) {
            if (!present(device, window, slot, crop)) return false;
            redraw = false;
        }
    }
}

int main(int argc, char **argv) {
    const bool testing = argc == 3 && strcmp(argv[1], "--test") == 0;
    if ((!testing && argc != 4) || (strcmp(argv[argc - 1], "vulkan") && strcmp(argv[argc - 1], "metal"))) {
        fprintf(stderr, "Usage: viewer --test BACKEND < fixture | viewer BMP FAUN_CONTROLLER BACKEND\n");
        return 2;
    }
    const char *backend = argv[argc - 1];
    const bool metal = strcmp(backend, "metal") == 0;
    if (testing && !metal) SDL_SetHint(SDL_HINT_VIDEO_DRIVER, "offscreen");
    if (!SDL_Init(SDL_INIT_VIDEO)) {
        fprintf(stderr, "SDL: %s\n", SDL_GetError());
        return 1;
    }

    SDL_GPUDevice *device = SDL_CreateGPUDevice(
        metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV, true, backend);
    SDL_Window *window = NULL;
    SDL_Process *controller = NULL;
    TextureSlot slot = {0};
    Capture captures[Samples] = {0};
    Image prepared = {0};
    bool claimed = false, ok = false;
    if (device && testing) {
        ok = test_replacement(device, &slot, captures, &prepared);
    } else if (device) {
        window = SDL_CreateWindow("Faun Texture Viewer", 720, 520, SDL_WINDOW_RESIZABLE);
        claimed = window && SDL_ClaimWindowForGPUDevice(device, window);
        if (claimed) {
            const char *args[] = {argv[2], NULL};
            controller = SDL_CreateProcess(args, true);
            if (controller) ok = browse(device, window, controller, &slot, argv[1]);
        }
    }

    if (!ok) fprintf(stderr, "viewer: %s\n", SDL_GetError());
    if (controller) stop_controller(controller);
    if (device) {
        SDL_WaitForGPUIdle(device);
        for (unsigned i = 0; i < Samples; ++i) {
            if (captures[i].fence) SDL_ReleaseGPUFence(device, captures[i].fence);
            SDL_ReleaseGPUTransferBuffer(device, captures[i].transfer);
            SDL_ReleaseGPUTexture(device, captures[i].target);
        }
        SDL_ReleaseGPUTexture(device, prepared.texture);
        SDL_ReleaseGPUTexture(device, slot.image.texture);
        if (claimed) SDL_ReleaseWindowFromGPUDevice(device, window);
        SDL_DestroyGPUDevice(device);
    }
    if (window) SDL_DestroyWindow(window);
    SDL_Quit();
    return ok ? 0 : 1;
}
