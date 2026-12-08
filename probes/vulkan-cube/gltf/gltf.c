#include "../controller.h"
#include "import.h"

enum { Width = 800, Height = 720 };
static const SDL_GPUTextureFormat format = SDL_GPU_TEXTUREFORMAT_R8G8B8A8_UNORM;
static const SDL_GPUTextureFormat depth_format = SDL_GPU_TEXTUREFORMAT_D32_FLOAT;

typedef struct { Uint8 yaw, pitch, zoom; } View;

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
        .num_samplers = samplers, .num_uniform_buffers = samplers == MaterialSlots ? 0 : 1,
        .num_storage_buffers = samplers == MaterialSlots ? 1 : 0,
    });
    SDL_free(bytes);
    return shader;
}

static SDL_GPUComputePipeline *load_cull(SDL_GPUDevice *device, const char *dir, bool metal) {
    char path[4096];
    if (SDL_snprintf(path, sizeof path, "%s/scene.comp.%s", dir, metal ? "msl" : "spv") >= (int)sizeof path) {
        SDL_SetError("shader path is too long");
        return NULL;
    }
    size_t size;
    void *bytes = SDL_LoadFile(path, &size);
    if (!bytes) return NULL;
    SDL_GPUComputePipeline *pipeline = SDL_CreateGPUComputePipeline(device, &(SDL_GPUComputePipelineCreateInfo){
        .code = bytes, .code_size = size, .entrypoint = metal ? "main0" : "main",
        .format = metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV,
        .num_readonly_storage_buffers = 1, .num_readwrite_storage_buffers = 1,
        .num_uniform_buffers = 1, .threadcount_x = 64, .threadcount_y = 1, .threadcount_z = 1,
    });
    SDL_free(bytes);
    return pipeline;
}

static bool setup_pipeline(SDL_GPUDevice *device, Scene *scene, const char *dir, bool metal, bool indirect) {
    if (indirect) {
        scene->cull = load_cull(device, dir, metal);
        if (!scene->cull) return false;
    }
    SDL_GPUShader *vertex = load_shader(device, dir, indirect ? "indirect.vert" : "scene.vert", metal, true, 0);
    if (!vertex) return false;
    SDL_GPUShader *fragment = load_shader(device, dir, indirect ? "indirect.frag" : "scene.frag", metal, false,
                                         indirect ? MaterialSlots : 1);
    if (!fragment) {
        SDL_ReleaseGPUShader(device, vertex);
        return false;
    }
    const SDL_GPUVertexBufferDescription vertices = {.slot = 0, .pitch = indirect ? PackedSize : VertexSize};
    const SDL_GPUVertexAttribute attributes[] = {
        {.location = 0, .buffer_slot = 0, .format = SDL_GPU_VERTEXELEMENTFORMAT_FLOAT3},
        {.location = 1, .buffer_slot = 0, .format = SDL_GPU_VERTEXELEMENTFORMAT_FLOAT2, .offset = 12},
        {.location = 2, .buffer_slot = 0, .format = SDL_GPU_VERTEXELEMENTFORMAT_UINT, .offset = 20},
    };
    const SDL_GPUColorTargetDescription color = {.format = format};
    for (unsigned two_sided = 0; two_sided < 2; ++two_sided) {
        scene->pipelines[two_sided] = SDL_CreateGPUGraphicsPipeline(device, &(SDL_GPUGraphicsPipelineCreateInfo){
            .vertex_shader = vertex, .fragment_shader = fragment,
            .vertex_input_state = {
                .vertex_buffer_descriptions = &vertices, .num_vertex_buffers = 1,
                .vertex_attributes = attributes, .num_vertex_attributes = indirect ? 3 : 2,
            },
            .primitive_type = SDL_GPU_PRIMITIVETYPE_TRIANGLELIST,
            .rasterizer_state = {
                .cull_mode = two_sided ? SDL_GPU_CULLMODE_NONE : SDL_GPU_CULLMODE_BACK,
                .front_face = SDL_GPU_FRONTFACE_COUNTER_CLOCKWISE,
            },
            .depth_stencil_state = {
                .compare_op = SDL_GPU_COMPAREOP_LESS, .enable_depth_test = true, .enable_depth_write = true,
            },
            .target_info = {
                .color_target_descriptions = &color, .num_color_targets = 1,
                .has_depth_stencil_target = true, .depth_stencil_format = depth_format,
            },
        });
        if (!scene->pipelines[two_sided]) break;
    }
    SDL_ReleaseGPUShader(device, fragment);
    SDL_ReleaseGPUShader(device, vertex);
    if (!scene->pipelines[0] || !scene->pipelines[1]) return false;
    scene->target = SDL_CreateGPUTexture(device, &(SDL_GPUTextureCreateInfo){
        .type = SDL_GPU_TEXTURETYPE_2D, .format = format,
        .usage = SDL_GPU_TEXTUREUSAGE_COLOR_TARGET | SDL_GPU_TEXTUREUSAGE_SAMPLER,
        .width = Width, .height = Height, .num_levels = 1, .layer_count_or_depth = 1,
    });
    if (!scene->target) return false;
    scene->depth = SDL_CreateGPUTexture(device, &(SDL_GPUTextureCreateInfo){
        .type = SDL_GPU_TEXTURETYPE_2D, .format = depth_format,
        .usage = SDL_GPU_TEXTUREUSAGE_DEPTH_STENCIL_TARGET,
        .width = Width, .height = Height, .num_levels = 1, .layer_count_or_depth = 1,
    });
    return scene->depth != NULL;
}

static bool get_view(SDL_Process *controller, Uint8 key, View *view) {
    Uint8 bytes[3];
    if (!controller_send(controller, key) || !controller_read(controller, bytes, sizeof bytes)) return false;
    *view = (View){bytes[0], bytes[1], bytes[2]};
    return view->pitch >= 64 && view->pitch <= 192 && view->zoom >= 32 && view->zoom <= 240;
}

static void cull(SDL_GPUCommandBuffer *commands, const Scene *scene, const float camera[8]) {
    SDL_PushGPUComputeUniformData(commands, 0, camera, sizeof(float) * 8);
    const SDL_GPUStorageBufferReadWriteBinding output = {.buffer = scene->commands, .cycle = true};
    SDL_GPUComputePass *pass = SDL_BeginGPUComputePass(commands, NULL, 0, &output, 1);
    SDL_BindGPUComputePipeline(pass, scene->cull);
    SDL_BindGPUComputeStorageBuffers(pass, 0, &scene->jobs, 1);
    SDL_DispatchGPUCompute(pass, 1, 1, 1);
    SDL_EndGPUComputePass(pass);
}

static Uint32 group_count(const Scene *scene) {
    Uint32 total = 0;
    for (unsigned page = 0; page < MaterialPages; ++page)
        for (unsigned sided = 0; sided < 2; ++sided)
            total += scene->groups[page][sided] != 0;
    return total;
}

static void draw_groups(SDL_GPURenderPass *pass, const Scene *scene) {
    SDL_BindGPUVertexBuffers(pass, 0, &(SDL_GPUBufferBinding){.buffer = scene->vertex_pool}, 1);
    SDL_BindGPUIndexBuffer(pass, &(SDL_GPUBufferBinding){.buffer = scene->index_pool},
                           SDL_GPU_INDEXELEMENTSIZE_16BIT);
    Uint32 first = 0;
    for (Uint32 page = 0; page < MaterialPages; ++page) {
        if (!scene->factors[page]) continue;
        SDL_GPUTextureSamplerBinding materials[MaterialSlots];
        for (unsigned i = 0; i < MaterialSlots; ++i) {
            const Uint32 id = SDL_min(page * MaterialSlots + i, scene->material_count - 1);
            const Material *m = &scene->materials[id];
            materials[i] = (SDL_GPUTextureSamplerBinding){.texture = scene->images[m->image], .sampler = m->sampler};
        }
        SDL_BindGPUFragmentSamplers(pass, 0, materials, MaterialSlots);
        SDL_BindGPUFragmentStorageBuffers(pass, 0, &scene->factors[page], 1);
        for (unsigned sided = 0; sided < 2; ++sided) {
            const Uint32 count = scene->groups[page][sided];
            if (!count) continue;
            SDL_BindGPUGraphicsPipeline(pass, scene->pipelines[sided]);
            SDL_DrawGPUIndexedPrimitivesIndirect(pass, scene->commands,
                first * sizeof(SDL_GPUIndexedIndirectDrawCommand), count);
            first += count;
        }
    }
}

static void draw(SDL_GPUCommandBuffer *commands, const Scene *scene, const View *view) {
    const float aspect = (float)Width / Height;
    const float x = (scene->hi[0] - scene->lo[0]) / aspect;
    const float y = scene->hi[1] - scene->lo[1], z = scene->hi[2] - scene->lo[2];
    const float width = SDL_max(SDL_max(x, y), SDL_max(z, 0.001f));
    const float camera[8] = {
        (scene->hi[0] + scene->lo[0]) * 0.5f,
        (scene->hi[1] + scene->lo[1]) * 0.5f,
        (scene->hi[2] + scene->lo[2]) * 0.5f,
        (1.8f / width) * ((float)view->zoom / 128.0f),
        ((float)view->yaw - 128.0f) * 0.024543693f,
        ((float)view->pitch - 128.0f) * 0.012271846f, aspect, (float)scene->draw_count,
    };
    if (scene->cull) cull(commands, scene, camera);
    SDL_PushGPUVertexUniformData(commands, 0, camera, sizeof camera);
    SDL_GPURenderPass *pass = SDL_BeginGPURenderPass(commands, &(SDL_GPUColorTargetInfo){
        .texture = scene->target, .load_op = SDL_GPU_LOADOP_CLEAR,
        .store_op = SDL_GPU_STOREOP_STORE, .clear_color = {0.07f, 0.09f, 0.13f, 1},
    }, 1, &(SDL_GPUDepthStencilTargetInfo){
        .texture = scene->depth, .clear_depth = 1.0f, .load_op = SDL_GPU_LOADOP_CLEAR,
        .store_op = SDL_GPU_STOREOP_DONT_CARE, .stencil_load_op = SDL_GPU_LOADOP_DONT_CARE,
        .stencil_store_op = SDL_GPU_STOREOP_DONT_CARE,
    });
    if (scene->cull) {
        draw_groups(pass, scene);
        SDL_EndGPURenderPass(pass);
        return;
    }
    SDL_GPUGraphicsPipeline *previous = NULL;
    for (Uint32 i = 0; i < scene->draw_count; ++i) {
        const Batch *batch = &scene->batches[i];
        const Material *m = &scene->materials[batch->material];
        SDL_GPUGraphicsPipeline *pipeline = scene->pipelines[m->sided];
        if (previous != pipeline) {
            SDL_BindGPUGraphicsPipeline(pass, pipeline);
            previous = pipeline;
        }
        SDL_PushGPUFragmentUniformData(commands, 0, m->factor, sizeof m->factor);
        SDL_BindGPUFragmentSamplers(pass, 0, &(SDL_GPUTextureSamplerBinding){
            .texture = scene->images[m->image], .sampler = m->sampler,
        }, 1);
        SDL_BindGPUVertexBuffers(pass, 0, &(SDL_GPUBufferBinding){.buffer = batch->vertices}, 1);
        SDL_BindGPUIndexBuffer(pass, &(SDL_GPUBufferBinding){.buffer = batch->indices}, SDL_GPU_INDEXELEMENTSIZE_16BIT);
        SDL_DrawGPUIndexedPrimitives(pass, batch->count, 1, 0, 0, 0);
    }
    SDL_EndGPURenderPass(pass);
}

static bool capture(SDL_GPUDevice *device, const Scene *scene, const View *view, const char *path) {
    const Uint32 pixels_size = Width * Height * 4;
    const Uint32 stats_size = scene->cull ? scene->draw_count * sizeof(SDL_GPUIndexedIndirectDrawCommand) : 0;
    SDL_GPUTransferBuffer *buffer = SDL_CreateGPUTransferBuffer(device, &(SDL_GPUTransferBufferCreateInfo){
        .usage = SDL_GPU_TRANSFERBUFFERUSAGE_DOWNLOAD, .size = pixels_size + stats_size,
    });
    if (!buffer) return false;
    bool ok = false;
    SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(device);
    if (commands) {
        draw(commands, scene, view);
        SDL_GPUCopyPass *copy = SDL_BeginGPUCopyPass(commands);
        SDL_DownloadFromGPUTexture(copy, &(SDL_GPUTextureRegion){
            .texture = scene->target, .w = Width, .h = Height, .d = 1,
        }, &(SDL_GPUTextureTransferInfo){.transfer_buffer = buffer});
        if (stats_size) {
            SDL_DownloadFromGPUBuffer(copy, &(SDL_GPUBufferRegion){.buffer = scene->commands, .size = stats_size},
                &(SDL_GPUTransferBufferLocation){.transfer_buffer = buffer, .offset = pixels_size});
        }
        SDL_EndGPUCopyPass(copy);
        SDL_GPUFence *fence = SDL_SubmitGPUCommandBufferAndAcquireFence(commands);
        if (fence) {
            if (SDL_WaitForGPUFences(device, true, &fence, 1)) {
                void *pixels = SDL_MapGPUTransferBuffer(device, buffer, false);
                if (pixels) {
                    if (stats_size) {
                        const Uint8 *records = (const Uint8 *)pixels + pixels_size;
                        unsigned visible = 0;
                        for (Uint32 i = 0; i < scene->draw_count; ++i)
                            visible += word(records + i * sizeof(SDL_GPUIndexedIndirectDrawCommand) + 4) != 0;
                        printf("%s: %u/%u commands visible\n", path, visible, scene->draw_count);
                    }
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

static bool scripted(SDL_GPUDevice *device, const Scene *scene, SDL_Process *controller, const char *prefix) {
    const char *events[] = {"?", "RRU", "0++++++++++"};
    const char *names[] = {"front", "orbit", "zoom"};
    View view;
    for (unsigned i = 0; i < SDL_arraysize(events); ++i) {
        for (const char *event = events[i]; *event; ++event)
            if (!get_view(controller, (Uint8)*event, &view)) return false;
        char path[4096];
        if (SDL_snprintf(path, sizeof path, "%s-%s.bmp", prefix, names[i]) >= (int)sizeof path)
            return SDL_SetError("capture path is too long");
        if (!capture(device, scene, &view, path)) return false;
        const Uint32 draws = scene->cull ? group_count(scene) : scene->draw_count;
        printf("%s: %u SDL indexed draw calls\n", names[i], draws);
    }
    return true;
}

static Uint8 control(SDL_Keycode key) {
    switch (key) {
    case SDLK_LEFT: return 'L';
    case SDLK_RIGHT: return 'R';
    case SDLK_UP: return 'U';
    case SDLK_DOWN: return 'D';
    case SDLK_EQUALS: case SDLK_KP_PLUS: return '+';
    case SDLK_MINUS: case SDLK_KP_MINUS: return '-';
    case SDLK_HOME: return '0';
    default: return 0;
    }
}

static bool present(SDL_GPUDevice *device, SDL_Window *window, const Scene *scene, const View *view) {
    SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(device);
    if (!commands) return false;
    SDL_GPUTexture *image;
    Uint32 w, h;
    if (!SDL_WaitAndAcquireGPUSwapchainTexture(commands, window, &image, &w, &h)) {
        SDL_CancelGPUCommandBuffer(commands);
        return false;
    }
    if (image) {
        draw(commands, scene, view);
        Uint32 fit_w = w, fit_h = h;
        if ((Uint64)w * Height > (Uint64)h * Width)
            fit_w = (Uint32)SDL_max(1, (Uint64)h * Width / Height);
        else
            fit_h = (Uint32)SDL_max(1, (Uint64)w * Height / Width);
        SDL_BlitGPUTexture(commands, &(SDL_GPUBlitInfo){
            .source = {.texture = scene->target, .w = Width, .h = Height},
            .destination = {.texture = image, .x = (w - fit_w) / 2, .y = (h - fit_h) / 2,
                            .w = fit_w, .h = fit_h},
            .load_op = SDL_GPU_LOADOP_CLEAR, .clear_color = {0.035f, 0.055f, 0.085f, 1.0f},
            .filter = SDL_GPU_FILTER_NEAREST,
        });
    }
    return SDL_SubmitGPUCommandBuffer(commands);
}

static bool interactive(SDL_GPUDevice *device, SDL_Window *window, const Scene *scene, SDL_Process *controller) {
    View view;
    if (!get_view(controller, '?', &view) || !present(device, window, scene, &view)) return false;
    for (;;) {
        SDL_Event event;
        if (!SDL_WaitEvent(&event)) return false;
        if (event.type == SDL_EVENT_QUIT || event.type == SDL_EVENT_WINDOW_CLOSE_REQUESTED) return true;
        if (event.type == SDL_EVENT_KEY_DOWN) {
            if (event.key.key == SDLK_ESCAPE) return true;
            const Uint8 key = control(event.key.key);
            if (key && (!get_view(controller, key, &view) || !present(device, window, scene, &view)))
                return false;
        }
        if (event.type == SDL_EVENT_WINDOW_PIXEL_SIZE_CHANGED || event.type == SDL_EVENT_WINDOW_EXPOSED ||
            event.type == SDL_EVENT_WINDOW_RESTORED)
            if (!present(device, window, scene, &view)) return false;
    }
}

int main(int argc, char **argv) {
    if (argc != 7 || (strcmp(argv[1], "vulkan") && strcmp(argv[1], "metal")) ||
        (strcmp(argv[6], "direct") && strcmp(argv[6], "gpu"))) {
        fprintf(stderr, "Usage: gltf (vulkan|metal) SHADERS CONTROLLER SCENE (window|CAPTURE_PREFIX) (direct|gpu)\n");
        return 2;
    }
    const bool metal = strcmp(argv[1], "metal") == 0, windowed = strcmp(argv[5], "window") == 0;
    const bool indirect = strcmp(argv[6], "gpu") == 0;
    if (!metal && !windowed) SDL_SetHint(SDL_HINT_VIDEO_DRIVER, "offscreen");
    if (!SDL_Init(SDL_INIT_VIDEO)) {
        fprintf(stderr, "SDL: %s\n", SDL_GetError());
        return 1;
    }
    SDL_GPUDevice *device = SDL_CreateGPUDevice(metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV,
                                                true, argv[1]);
    SDL_Window *window = NULL;
    SDL_Process *controller = NULL;
    Scene scene = {0};
    bool claimed = false, ok = false;
    if (device && load_scene(&scene, device, argv[4], indirect) && setup_pipeline(device, &scene, argv[2], metal, indirect)) {
        if (indirect) printf("%u indirect slots across %u table/raster groups\n",
                             scene.draw_count, group_count(&scene));
        const char *args[] = {argv[3], NULL};
        controller = SDL_CreateProcess(args, true);
        if (controller) {
            if (windowed) {
                window = SDL_CreateWindow("Faun glTF Viewer", Width, Height, SDL_WINDOW_RESIZABLE);
                claimed = window && SDL_ClaimWindowForGPUDevice(device, window);
                if (claimed) ok = interactive(device, window, &scene, controller);
            } else {
                ok = scripted(device, &scene, controller, argv[5]);
            }
        }
    }
    if (!ok) fprintf(stderr, "glTF: %s\n", SDL_GetError());
    if (controller) controller_stop(controller);
    if (device) {
        SDL_WaitForGPUIdle(device);
        release_scene(&scene, device);
        if (claimed) SDL_ReleaseWindowFromGPUDevice(device, window);
        SDL_DestroyGPUDevice(device);
    }
    if (window) SDL_DestroyWindow(window);
    SDL_Quit();
    return ok ? 0 : 1;
}
