#include "../controller.h"
#include <stdio.h>

enum { Side = 128, Objects = 64, Size = 640 };
static const SDL_GPUTextureFormat format = SDL_GPU_TEXTUREFORMAT_R8G8B8A8_UNORM;

typedef struct { Uint32 scene, ticket, selected; } Plan;
typedef struct { Uint32 x, y; } Point;
typedef struct { Uint32 scene, ticket, hit, visited; } Answer;
typedef struct { SDL_GPUFence *fence; Uint32 scene, ticket; } Pending;

typedef struct {
    SDL_GPUDevice *device;
    SDL_GPUBuffer *tree, *answer;
    SDL_GPUTransferBuffer *download;
    SDL_GPUTexture *target;
    SDL_GPUComputePipeline *build, *query;
    SDL_GPUGraphicsPipeline *draw;
    Uint32 scene;
    Pending pending;
} Picker;

static Uint32 word(const Uint8 *p) {
    return (Uint32)p[0] | (Uint32)p[1] << 8 | (Uint32)p[2] << 16 | (Uint32)p[3] << 24;
}

static void put(Uint8 *p, Uint32 n) {
    for (unsigned i = 0; i < 4; ++i) p[i] = (Uint8)(n >> (8 * i));
}

static bool exchange(SDL_Process *controller, const Uint8 input[13], Plan *plan) {
    SDL_IOStream *stream = SDL_GetProcessInput(controller);
    Uint8 output[12];
    if (!stream || SDL_WriteIO(stream, input, 13) != 13 || !controller_read(controller, output, sizeof output))
        return SDL_SetError("failed to exchange a picking command with Faun");
    *plan = (Plan){.scene = word(output), .ticket = word(output + 4), .selected = word(output + 8)};
    return plan->scene && plan->selected <= Objects ? true : SDL_SetError("invalid picking plan");
}

static bool tell_result(SDL_Process *controller, const Answer *answer, Plan *plan) {
    Uint8 message[13] = {'d'};
    put(message + 1, answer->scene);
    put(message + 5, answer->ticket);
    put(message + 9, answer->hit);
    return exchange(controller, message, plan);
}

static void *shader_code(const char *dir, const char *name, bool metal, size_t *size) {
    char path[4096];
    if (SDL_snprintf(path, sizeof path, "%s/%s.%s", dir, name, metal ? "msl" : "spv") >= (int)sizeof path) {
        SDL_SetError("shader path too long");
        return NULL;
    }
    return SDL_LoadFile(path, size);
}

static SDL_GPUComputePipeline *compute(SDL_GPUDevice *device, const char *dir, bool metal, bool build) {
    size_t size;
    void *code = shader_code(dir, build ? "build.comp" : "query.comp", metal, &size);
    if (!code) return NULL;
    SDL_GPUComputePipeline *pipeline = SDL_CreateGPUComputePipeline(device, &(SDL_GPUComputePipelineCreateInfo){
        .code = code, .code_size = size, .entrypoint = metal ? "main0" : "main",
        .format = metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV,
        .num_readonly_storage_buffers = build ? 0 : 1, .num_readwrite_storage_buffers = 1,
        .num_uniform_buffers = 1, .threadcount_x = build ? 64 : 1, .threadcount_y = 1, .threadcount_z = 1,
    });
    SDL_free(code);
    return pipeline;
}

static SDL_GPUShader *graphics(SDL_GPUDevice *device, const char *dir, bool metal, bool vertex) {
    size_t size;
    void *code = shader_code(dir, vertex ? "picking.vert" : "picking.frag", metal, &size);
    if (!code) return NULL;
    SDL_GPUShader *shader = SDL_CreateGPUShader(device, &(SDL_GPUShaderCreateInfo){
        .code = code, .code_size = size, .entrypoint = metal ? "main0" : "main",
        .format = metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV,
        .stage = vertex ? SDL_GPU_SHADERSTAGE_VERTEX : SDL_GPU_SHADERSTAGE_FRAGMENT,
        .num_storage_buffers = vertex ? 1 : 0, .num_uniform_buffers = vertex ? 1 : 0,
    });
    SDL_free(code);
    return shader;
}

static bool init(Picker *picker, const char *dir, bool metal) {
    SDL_GPUDevice *device = picker->device;
    picker->build = compute(device, dir, metal, true);
    if (!picker->build) return false;
    picker->query = compute(device, dir, metal, false);
    if (!picker->query) return false;
    SDL_GPUShader *vert = graphics(device, dir, metal, true);
    if (!vert) return false;
    SDL_GPUShader *frag = graphics(device, dir, metal, false);
    if (frag) {
        const SDL_GPUColorTargetDescription target = {.format = format};
        picker->draw = SDL_CreateGPUGraphicsPipeline(device, &(SDL_GPUGraphicsPipelineCreateInfo){
            .vertex_shader = vert, .fragment_shader = frag, .primitive_type = SDL_GPU_PRIMITIVETYPE_TRIANGLELIST,
            .target_info = {.color_target_descriptions = &target, .num_color_targets = 1},
        });
        SDL_ReleaseGPUShader(device, frag);
    }
    SDL_ReleaseGPUShader(device, vert);
    if (!picker->draw) return false;
    picker->tree = SDL_CreateGPUBuffer(device, &(SDL_GPUBufferCreateInfo){
        .usage = SDL_GPU_BUFFERUSAGE_COMPUTE_STORAGE_WRITE | SDL_GPU_BUFFERUSAGE_COMPUTE_STORAGE_READ |
                 SDL_GPU_BUFFERUSAGE_GRAPHICS_STORAGE_READ, .size = Objects * 2 * 16,
    });
    if (!picker->tree) return false;
    picker->answer = SDL_CreateGPUBuffer(device, &(SDL_GPUBufferCreateInfo){
        .usage = SDL_GPU_BUFFERUSAGE_COMPUTE_STORAGE_WRITE, .size = 16,
    });
    if (!picker->answer) return false;
    picker->download = SDL_CreateGPUTransferBuffer(device, &(SDL_GPUTransferBufferCreateInfo){
        .usage = SDL_GPU_TRANSFERBUFFERUSAGE_DOWNLOAD, .size = 16,
    });
    if (!picker->download) return false;
    picker->target = SDL_CreateGPUTexture(device, &(SDL_GPUTextureCreateInfo){
        .type = SDL_GPU_TEXTURETYPE_2D, .usage = SDL_GPU_TEXTUREUSAGE_COLOR_TARGET | SDL_GPU_TEXTUREUSAGE_SAMPLER,
        .format = format, .width = Size, .height = Size, .num_levels = 1, .layer_count_or_depth = 1,
    });
    return picker->target != NULL;
}

static void release(Picker *picker) {
    SDL_GPUDevice *device = picker->device;
    if (picker->pending.fence) SDL_ReleaseGPUFence(device, picker->pending.fence);
    if (picker->target) SDL_ReleaseGPUTexture(device, picker->target);
    if (picker->download) SDL_ReleaseGPUTransferBuffer(device, picker->download);
    if (picker->answer) SDL_ReleaseGPUBuffer(device, picker->answer);
    if (picker->tree) SDL_ReleaseGPUBuffer(device, picker->tree);
    if (picker->draw) SDL_ReleaseGPUGraphicsPipeline(device, picker->draw);
    if (picker->query) SDL_ReleaseGPUComputePipeline(device, picker->query);
    if (picker->build) SDL_ReleaseGPUComputePipeline(device, picker->build);
}

static bool build_tree(Picker *picker, Uint32 scene) {
    if (picker->scene == scene) return true;
    SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(picker->device);
    if (!commands) return false;
    const SDL_GPUStorageBufferReadWriteBinding out = {.buffer = picker->tree};
    SDL_GPUComputePass *pass = SDL_BeginGPUComputePass(commands, NULL, 0, &out, 1);
    const Uint32 uniform[4] = {scene};
    SDL_PushGPUComputeUniformData(commands, 0, uniform, sizeof uniform);
    SDL_BindGPUComputePipeline(pass, picker->build);
    SDL_DispatchGPUCompute(pass, 1, 1, 1);
    SDL_EndGPUComputePass(pass);
    if (!SDL_SubmitGPUCommandBuffer(commands)) return false;
    picker->scene = scene;
    return true;
}

typedef enum { Issued, Busy, IssueFailed } Issue;

static Issue query(Picker *picker, Plan plan, Point point) {
    if (picker->pending.fence) return Busy;
    if (!build_tree(picker, plan.scene)) return IssueFailed;
    SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(picker->device);
    if (!commands) return IssueFailed;
    const SDL_GPUStorageBufferReadWriteBinding out = {.buffer = picker->answer};
    SDL_GPUComputePass *pass = SDL_BeginGPUComputePass(commands, NULL, 0, &out, 1);
    const Uint32 uniform[4] = {plan.scene, plan.ticket, point.x, point.y};
    SDL_PushGPUComputeUniformData(commands, 0, uniform, sizeof uniform);
    SDL_BindGPUComputePipeline(pass, picker->query);
    SDL_BindGPUComputeStorageBuffers(pass, 0, &picker->tree, 1);
    SDL_DispatchGPUCompute(pass, 1, 1, 1);
    SDL_EndGPUComputePass(pass);
    SDL_GPUCopyPass *copy = SDL_BeginGPUCopyPass(commands);
    SDL_DownloadFromGPUBuffer(copy, &(SDL_GPUBufferRegion){.buffer = picker->answer, .size = 16},
                              &(SDL_GPUTransferBufferLocation){.transfer_buffer = picker->download});
    SDL_EndGPUCopyPass(copy);
    SDL_GPUFence *fence = SDL_SubmitGPUCommandBufferAndAcquireFence(commands);
    if (!fence) return IssueFailed;
    picker->pending = (Pending){.fence = fence, .scene = plan.scene, .ticket = plan.ticket};
    return Issued;
}

typedef enum { Waiting, Ready, ReadFailed } Readback;

static Readback collect(Picker *picker, Answer *answer) {
    Pending pending = picker->pending;
    if (!pending.fence || !SDL_QueryGPUFence(picker->device, pending.fence)) return Waiting;
    const Uint8 *data = SDL_MapGPUTransferBuffer(picker->device, picker->download, false);
    if (!data) return ReadFailed;
    *answer = (Answer){.scene = word(data), .ticket = word(data + 4), .hit = word(data + 8),
                       .visited = word(data + 12)};
    SDL_UnmapGPUTransferBuffer(picker->device, picker->download);
    SDL_ReleaseGPUFence(picker->device, pending.fence);
    picker->pending = (Pending){0};
    if (answer->scene != pending.scene || answer->ticket != pending.ticket ||
        answer->hit > Objects || answer->visited == 0 || answer->visited >= Objects * 2) {
        SDL_SetError("malformed GPU answer or readback stamp mismatch");
        return ReadFailed;
    }
    return Ready;
}

static bool draw(Picker *picker, SDL_Window *window, Plan plan, unsigned repeats) {
    if (!build_tree(picker, plan.scene)) return false;
    SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(picker->device);
    if (!commands) return false;
    SDL_GPUTexture *back = NULL;
    Uint32 w = 0, h = 0;
    if (window && !SDL_AcquireGPUSwapchainTexture(commands, window, &back, &w, &h)) {
        SDL_CancelGPUCommandBuffer(commands);
        return false;
    }
    if (window && !back) return SDL_CancelGPUCommandBuffer(commands);
    SDL_GPURenderPass *pass = SDL_BeginGPURenderPass(commands, &(SDL_GPUColorTargetInfo){
        .texture = picker->target, .load_op = SDL_GPU_LOADOP_CLEAR, .store_op = SDL_GPU_STOREOP_STORE,
        .clear_color = {.045f, .055f, .095f, 1},
    }, 1, NULL);
    const Uint32 uniform[4] = {plan.selected};
    SDL_PushGPUVertexUniformData(commands, 0, uniform, sizeof uniform);
    SDL_BindGPUGraphicsPipeline(pass, picker->draw);
    SDL_BindGPUVertexStorageBuffers(pass, 0, &picker->tree, 1);
    for (unsigned i = 0; i < repeats; ++i) SDL_DrawGPUPrimitives(pass, 6, Objects, 0, 0);
    SDL_EndGPURenderPass(pass);
    if (back) SDL_BlitGPUTexture(commands, &(SDL_GPUBlitInfo){
        .source = {.texture = picker->target, .w = Size, .h = Size},
        .destination = {.texture = back, .w = w, .h = h},
        .load_op = SDL_GPU_LOADOP_DONT_CARE, .filter = SDL_GPU_FILTER_NEAREST,
    });
    return SDL_SubmitGPUCommandBuffer(commands);
}

static bool click(SDL_Process *controller, Point point, Plan *plan) {
    const Uint8 input[13] = {'p', (Uint8)point.x, (Uint8)point.y};
    return exchange(controller, input, plan);
}

static Uint32 full_scan(Uint32 scene, Point point) {
    Uint32 best = Objects;
    for (Uint32 i = 0; i < Objects; ++i) {
        const Uint32 cell = i / 2, layer = i % 2;
        const Uint32 x = 3 + (cell % 8) * 16 + layer * 3;
        const Uint32 y = 8 + (cell / 8) * 30 + layer * 2 + (scene % 2) * 3;
        if (point.x >= x && point.x < x + 9 && point.y >= y && point.y < y + 12)
            best = i;
    }
    return best;
}

static bool poll_test(Picker *picker, Answer *answer) {
    const Uint64 deadline = SDL_GetTicks() + 5000;
    for (;;) {
        const Readback status = collect(picker, answer);
        if (status == Ready) return true;
        if (status == ReadFailed) return false;
        if (SDL_GetTicks() >= deadline) return SDL_SetError("picking result did not complete");
        SDL_Delay(1);
    }
}

static bool verify(Picker *picker, SDL_Process *controller) {
    Plan plan;
    Answer answer;
    const Point overlap = {7, 14};
    if (!click(controller, overlap, &plan) || !draw(picker, NULL, plan, 96) ||
        query(picker, plan, overlap) != Issued) return false;
    if (query(picker, plan, overlap) != Busy) return SDL_SetError("readback reuse was not blocked");
    if (!exchange(controller, (const Uint8[13]){'m'}, &plan)) return false;
    const bool pending = !SDL_QueryGPUFence(picker->device, picker->pending.fence);
    if (!draw(picker, NULL, plan, 1) || !poll_test(picker, &answer)) return false;
    if (answer.scene != 1 || answer.hit != 1 || !tell_result(controller, &answer, &plan) ||
        plan.scene != 2 || plan.selected != Objects) return SDL_SetError("Faun applied a stale result");
    printf("scene 2 submitted before collecting scene 1's hit; old fence %s at scene change\n",
           pending ? "observed pending" : "already signaled");
    puts("occupied readback returned Busy; Faun ignored scene 1's overlapping hit");

    unsigned hits = 0, misses = 0, max_visited = 0, total = 0;
    enum { Samples = 256 };
    const Point offsets[] = {{1, 0}, {3, 2}, {12, 3}, {10, 12}};
    for (unsigned i = 0; i < Samples; ++i) {
        if (i == Samples / 2 && !exchange(controller, (const Uint8[13]){'m'}, &plan)) return false;
        const unsigned cell = i % 32;
        const Point offset = offsets[(i / 32) % SDL_arraysize(offsets)];
        const Point point = {.x = 3 + cell % 8 * 16 + offset.x,
                             .y = 8 + cell / 8 * 30 + (plan.scene % 2) * 3 + offset.y};
        const Uint32 expected = full_scan(plan.scene, point);
        if (!click(controller, point, &plan) || query(picker, plan, point) != Issued ||
            !poll_test(picker, &answer)) return false;
        if (answer.hit != expected || !tell_result(controller, &answer, &plan) || plan.selected != expected)
            return SDL_SetError("point %u,%u in scene %u: got %u, expected %u",
                                point.x, point.y, plan.scene, answer.hit, expected);
        if (expected == Objects) ++misses;
        else ++hits;
        total += answer.visited;
        if (answer.visited > max_visited) max_visited = answer.visited;
    }
    if (!hits || !misses || max_visited >= Objects) return SDL_SetError("fixture did not exercise pruning and misses");
    printf("%u queries match full scan (%u hits, %u misses); %.1f node tests average, %u max, vs %u object tests\n",
           Samples, hits, misses, total / (double)Samples, max_visited, Objects);
    return true;
}

static Uint32 coordinate(float value, int size) {
    return value <= 0 ? 0 : value >= (float)size ? Side - 1 : (Uint32)(value * Side / (float)size);
}

static bool interactive(Picker *picker, SDL_Window *window, SDL_Process *controller) {
    Plan plan;
    if (!exchange(controller, (const Uint8[13]){'t'}, &plan)) return false;
    for (;;) {
        SDL_Event event;
        while (SDL_PollEvent(&event)) {
            if (event.type == SDL_EVENT_QUIT || event.type == SDL_EVENT_WINDOW_CLOSE_REQUESTED) return true;
            if (event.type == SDL_EVENT_KEY_DOWN && event.key.key == SDLK_ESCAPE) return true;
            if (event.type == SDL_EVENT_KEY_DOWN && event.key.key == SDLK_SPACE &&
                !exchange(controller, (const Uint8[13]){'m'}, &plan)) return false;
            if (event.type == SDL_EVENT_MOUSE_BUTTON_DOWN && event.button.button == SDL_BUTTON_LEFT &&
                !picker->pending.fence) {
                int w, h;
                if (!SDL_GetWindowSize(window, &w, &h)) return false;
                if (w > 0 && h > 0) {
                    const Point point = {coordinate(event.button.x, w), coordinate(event.button.y, h)};
                    if (!click(controller, point, &plan) || query(picker, plan, point) != Issued) return false;
                }
            }
        }
        Answer answer;
        const Readback status = collect(picker, &answer);
        if (status == ReadFailed) return false;
        if (status == Ready && !tell_result(controller, &answer, &plan)) return false;
        if (!draw(picker, window, plan, 1)) return false;
        SDL_Delay(8);
    }
}

int main(int argc, char **argv) {
    if (argc != 5 || (SDL_strcmp(argv[1], "vulkan") && SDL_strcmp(argv[1], "metal")) ||
        (SDL_strcmp(argv[4], "window") && SDL_strcmp(argv[4], "test"))) {
        fprintf(stderr, "Usage: picking BACKEND SHADERS CONTROLLER (window|test)\n");
        return 2;
    }
    const bool metal = !SDL_strcmp(argv[1], "metal"), windowed = !SDL_strcmp(argv[4], "window");
    if (!metal && !windowed) SDL_SetHint(SDL_HINT_VIDEO_DRIVER, "offscreen");
    if (!SDL_Init(SDL_INIT_VIDEO)) { fprintf(stderr, "SDL: %s\n", SDL_GetError()); return 1; }
    Picker picker = {.device = SDL_CreateGPUDevice(metal ? SDL_GPU_SHADERFORMAT_MSL :
                                                   SDL_GPU_SHADERFORMAT_SPIRV, true, argv[1])};
    SDL_Window *window = NULL;
    SDL_Process *controller = NULL;
    bool claimed = false, ok = false;
    if (picker.device && init(&picker, argv[2], metal)) {
        const char *args[] = {argv[3], NULL};
        controller = SDL_CreateProcess(args, true);
        if (controller && windowed) {
            window = SDL_CreateWindow("Faun GPU Picking", Size, Size, SDL_WINDOW_RESIZABLE);
            claimed = window && SDL_ClaimWindowForGPUDevice(picker.device, window);
            if (claimed) ok = interactive(&picker, window, controller);
        } else if (controller) ok = verify(&picker, controller);
    }
    if (!ok) fprintf(stderr, "picking: %s\n", SDL_GetError());
    if (controller) controller_stop(controller);
    if (picker.device) {
        SDL_WaitForGPUIdle(picker.device); // Teardown only.
        release(&picker);
        if (claimed) SDL_ReleaseWindowFromGPUDevice(picker.device, window);
        SDL_DestroyGPUDevice(picker.device);
    }
    if (window) SDL_DestroyWindow(window);
    SDL_Quit();
    return ok ? 0 : 1;
}
