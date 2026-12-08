#include "../controller.h"
#include <stdio.h>

enum { Side = 512, Pixels = Side * Side * 4, Meshes = 3, Captures = 8, VertexBytes = 8, IndexBytes = 2 };
typedef SDL_GPUIndexedIndirectDrawCommand Command;
typedef struct { const Uint8 *vertices, *indices; Uint32 vertex_count, index_count; } Mesh;
typedef struct { SDL_GPUBuffer *vertices, *indices; Uint32 vertex_bytes, index_bytes; } Page;
typedef struct { Page *page; Command command; } Range;
typedef struct { Range ranges[Meshes]; } Scene;
typedef struct { SDL_GPUTransferBuffer *download; SDL_GPUFence *fence; } Shot;
typedef enum { Direct, Indirect } Draw;
typedef struct { SDL_GPUDevice *device; SDL_GPUGraphicsPipeline *pipeline; SDL_GPUTexture *target; } Gpu;
typedef struct { Range live; unsigned generation; } MeshSlot;

static bool resolve(const MeshSlot *slot, unsigned generation, Range *range) {
    if (slot->generation != generation) return false;
    *range = slot->live;
    return true;
}

static bool decode(const Uint8 packet[264], Mesh asset[4]) {
    if (SDL_memcmp(packet, "NGM1", 4)) return SDL_SetError("invalid mesh packet");
    const Uint8 *p = packet + 4;
    const Uint8 *end = packet + 264;
    for (unsigned i = 0; i < 4; ++i) {
        if (end - p < 2) return SDL_SetError("mesh header truncated");
        const Uint32 nv = p[0], ni = p[1];
        p += 2;
        if (!nv || !ni || ni % 3 || end - p < (int)(nv * VertexBytes + ni * IndexBytes))
            return SDL_SetError("invalid mesh counts");
        asset[i] = (Mesh){.vertices = p, .indices = p + nv * VertexBytes, .vertex_count = nv, .index_count = ni};
        for (Uint32 k = 0; k < ni; ++k) {
            const Uint8 *idx = asset[i].indices + k * IndexBytes;
            if (((Uint32)idx[0] | (Uint32)idx[1] << 8) >= nv) return SDL_SetError("index outside mesh");
        }
        p += nv * VertexBytes + ni * IndexBytes;
    }
    return p == end ? true : SDL_SetError("trailing mesh packet bytes");
}

static SDL_GPUShader *shader(Gpu gpu, const char *dir, bool metal, bool vertex) {
    char path[4096];
    if (SDL_snprintf(path, sizeof path, "%s/mesh.%s.%s", dir, vertex ? "vert" : "frag",
                     metal ? "msl" : "spv") >= (int)sizeof path) {
        SDL_SetError("mesh shader path too long");
        return NULL;
    }
    size_t size;
    void *code = SDL_LoadFile(path, &size);
    if (!code) return NULL;
    SDL_GPUShader *shader = SDL_CreateGPUShader(gpu.device, &(SDL_GPUShaderCreateInfo){
        .code = code, .code_size = size, .entrypoint = metal ? "main0" : "main",
        .format = metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV,
        .stage = vertex ? SDL_GPU_SHADERSTAGE_VERTEX : SDL_GPU_SHADERSTAGE_FRAGMENT,
    });
    SDL_free(code);
    return shader;
}

static bool init(Gpu *gpu, const char *dir, bool metal) {
    SDL_GPUShader *vert = shader(*gpu, dir, metal, true);
    if (!vert) return false;
    SDL_GPUShader *frag = shader(*gpu, dir, metal, false);
    if (frag) {
        const SDL_GPUColorTargetDescription target = {.format = SDL_GPU_TEXTUREFORMAT_R8G8B8A8_UNORM};
        const SDL_GPUVertexBufferDescription vertex = {.slot = 0, .pitch = VertexBytes};
        const SDL_GPUVertexAttribute point = {.location = 0, .buffer_slot = 0, .format = SDL_GPU_VERTEXELEMENTFORMAT_UINT2};
        gpu->pipeline = SDL_CreateGPUGraphicsPipeline(gpu->device, &(SDL_GPUGraphicsPipelineCreateInfo){
            .vertex_shader = vert, .fragment_shader = frag, .primitive_type = SDL_GPU_PRIMITIVETYPE_TRIANGLELIST,
            .vertex_input_state = {.vertex_buffer_descriptions = &vertex, .num_vertex_buffers = 1,
                                   .vertex_attributes = &point, .num_vertex_attributes = 1},
            .target_info = {.color_target_descriptions = &target, .num_color_targets = 1},
        });
        SDL_ReleaseGPUShader(gpu->device, frag);
    }
    SDL_ReleaseGPUShader(gpu->device, vert);
    if (!gpu->pipeline) return false;
    gpu->target = SDL_CreateGPUTexture(gpu->device, &(SDL_GPUTextureCreateInfo){
        .type = SDL_GPU_TEXTURETYPE_2D, .format = SDL_GPU_TEXTUREFORMAT_R8G8B8A8_UNORM,
        .width = Side, .height = Side, .layer_count_or_depth = 1, .num_levels = 1,
        .usage = SDL_GPU_TEXTUREUSAGE_COLOR_TARGET,
    });
    return gpu->target != NULL;
}

static SDL_GPUBuffer *buffer(Gpu gpu, SDL_GPUBufferUsageFlags usage, Uint32 bytes) {
    return SDL_CreateGPUBuffer(gpu.device, &(SDL_GPUBufferCreateInfo){.usage = usage, .size = bytes});
}

static bool upload(Gpu gpu, const void *data, const SDL_GPUBufferRegion *regions, unsigned count) {
    Uint32 size = 0;
    for (unsigned i = 0; i < count; ++i) size += regions[i].size;
    SDL_GPUTransferBuffer *transfer = SDL_CreateGPUTransferBuffer(gpu.device, &(SDL_GPUTransferBufferCreateInfo){
        .usage = SDL_GPU_TRANSFERBUFFERUSAGE_UPLOAD, .size = size,
    });
    if (!transfer) return false;
    void *mapped = SDL_MapGPUTransferBuffer(gpu.device, transfer, false);
    bool ok = false;
    if (mapped) {
        SDL_memcpy(mapped, data, size);
        SDL_UnmapGPUTransferBuffer(gpu.device, transfer);
        SDL_GPUCommandBuffer *cmd = SDL_AcquireGPUCommandBuffer(gpu.device);
        if (cmd) {
            SDL_GPUCopyPass *pass = SDL_BeginGPUCopyPass(cmd);
            Uint32 offset = 0;
            for (unsigned i = 0; i < count; ++i) {
                SDL_UploadToGPUBuffer(pass, &(SDL_GPUTransferBufferLocation){.transfer_buffer = transfer, .offset = offset},
                                     &regions[i], false);
                offset += regions[i].size;
            }
            SDL_EndGPUCopyPass(pass);
            ok = SDL_SubmitGPUCommandBuffer(cmd);
        }
    }
    SDL_ReleaseGPUTransferBuffer(gpu.device, transfer);
    return ok;
}

static bool pack(Gpu gpu, const Mesh *mesh, unsigned count, Page *page, Range *ranges) {
    Uint32 nv = 0, ni = 0;
    for (unsigned i = 0; i < count; ++i) {
        ranges[i] = (Range){.page = page, .command = {.num_indices = mesh[i].index_count, .num_instances = 1,
                                                      .first_index = ni, .vertex_offset = (Sint32)nv}};
        nv += mesh[i].vertex_count;
        ni += mesh[i].index_count;
    }
    const Uint32 vertex_bytes = nv * VertexBytes, index_bytes = ni * IndexBytes;
    page->vertex_bytes += vertex_bytes;
    page->index_bytes += index_bytes;
    page->vertices = buffer(gpu, SDL_GPU_BUFFERUSAGE_VERTEX, page->vertex_bytes);
    if (!page->vertices) return false;
    page->indices = buffer(gpu, SDL_GPU_BUFFERUSAGE_INDEX, page->index_bytes);
    if (!page->indices) return false;
    Uint8 *data = SDL_malloc(vertex_bytes + index_bytes);
    if (!data) return false;
    for (unsigned i = 0; i < count; ++i) {
        const Command cmd = ranges[i].command;
        SDL_memcpy(data + cmd.vertex_offset * VertexBytes, mesh[i].vertices, mesh[i].vertex_count * VertexBytes);
        SDL_memcpy(data + vertex_bytes + cmd.first_index * IndexBytes, mesh[i].indices,
                   mesh[i].index_count * IndexBytes);
    }
    const SDL_GPUBufferRegion regions[] = {{.buffer = page->vertices, .size = vertex_bytes},
                                            {.buffer = page->indices, .size = index_bytes}};
    const bool ok = upload(gpu, data, regions, SDL_arraysize(regions));
    SDL_free(data);
    return ok;
}

static void bind(SDL_GPURenderPass *pass, const Page *page) {
    SDL_BindGPUVertexBuffers(pass, 0, &(SDL_GPUBufferBinding){.buffer = page->vertices}, 1);
    SDL_BindGPUIndexBuffer(pass, &(SDL_GPUBufferBinding){.buffer = page->indices}, SDL_GPU_INDEXELEMENTSIZE_16BIT);
}

typedef struct { Page *page; unsigned start, count; } Group;
typedef struct { Group groups[Meshes]; Command commands[Meshes]; unsigned count; } Batches;

static Batches group(Scene scene) {
    Batches batches = {0};
    unsigned command = 0;
    for (unsigned i = 0; i < Meshes; ++i) {
        bool seen = false;
        for (unsigned g = 0; g < batches.count; ++g)
            if (batches.groups[g].page == scene.ranges[i].page) seen = true;
        if (seen) continue;
        Group *g = &batches.groups[batches.count++];
        *g = (Group){.page = scene.ranges[i].page, .start = command};
        for (unsigned j = i; j < Meshes; ++j)
            if (scene.ranges[j].page == g->page) {
                batches.commands[command++] = scene.ranges[j].command;
                ++g->count;
            }
    }
    return batches;
}

static bool capture(Gpu gpu, Scene scene, Draw draw, unsigned repeats, Shot *shot) {
    SDL_GPUBuffer *indirect = NULL;
    Batches batches = {0};
    if (draw == Indirect) {
        batches = group(scene);
        indirect = buffer(gpu, SDL_GPU_BUFFERUSAGE_INDIRECT, sizeof batches.commands);
        if (!indirect) return false;
        if (!upload(gpu, batches.commands, &(SDL_GPUBufferRegion){.buffer = indirect, .size = sizeof batches.commands}, 1)) {
            SDL_ReleaseGPUBuffer(gpu.device, indirect);
            return false;
        }
    }
    SDL_GPUCommandBuffer *cmd = SDL_AcquireGPUCommandBuffer(gpu.device);
    if (cmd) {
        SDL_GPURenderPass *pass = SDL_BeginGPURenderPass(cmd, &(SDL_GPUColorTargetInfo){
            .texture = gpu.target, .load_op = SDL_GPU_LOADOP_CLEAR, .store_op = SDL_GPU_STOREOP_STORE,
            .clear_color = {.04f,.05f,.07f,1},
        }, 1, NULL);
        SDL_BindGPUGraphicsPipeline(pass, gpu.pipeline);
        for (unsigned k = 0; k < repeats; ++k) {
            if (draw == Direct) {
                for (unsigned i = 0; i < Meshes; ++i) {
                    const Range range = scene.ranges[i];
                    bind(pass, range.page);
                    SDL_DrawGPUIndexedPrimitives(pass, range.command.num_indices, 1, range.command.first_index,
                                                 range.command.vertex_offset, 0);
                }
            } else {
                for (unsigned i = 0; i < batches.count; ++i) {
                    const Group g = batches.groups[i];
                    bind(pass, g.page);
                    SDL_DrawGPUIndexedPrimitivesIndirect(pass, indirect, g.start * sizeof(Command), g.count);
                }
            }
        }
        SDL_EndGPURenderPass(pass);
        SDL_GPUCopyPass *copy = SDL_BeginGPUCopyPass(cmd);
        SDL_DownloadFromGPUTexture(copy, &(SDL_GPUTextureRegion){.texture = gpu.target, .w = Side, .h = Side, .d = 1},
            &(SDL_GPUTextureTransferInfo){.transfer_buffer = shot->download});
        SDL_EndGPUCopyPass(copy);
        shot->fence = SDL_SubmitGPUCommandBufferAndAcquireFence(cmd);
    }
    if (indirect) SDL_ReleaseGPUBuffer(gpu.device, indirect);
    return shot->fence != NULL;
}

static bool poll(Gpu gpu, const Shot *shot) {
    const Uint64 until = SDL_GetTicks() + 5000;
    while (!SDL_QueryGPUFence(gpu.device, shot->fence)) {
        if (SDL_GetTicks() >= until) return SDL_SetError("capture did not complete");
        SDL_Delay(1);
    }
    return true;
}

static bool equal_images(Gpu gpu, const Shot *a, const Shot *b) {
    if (!poll(gpu, a) || !poll(gpu, b)) return false;
    const void *first = SDL_MapGPUTransferBuffer(gpu.device, a->download, false);
    if (!first) return false;
    const void *second = SDL_MapGPUTransferBuffer(gpu.device, b->download, false);
    const bool same = second && SDL_memcmp(first, second, Pixels) == 0;
    if (second) SDL_UnmapGPUTransferBuffer(gpu.device, b->download);
    SDL_UnmapGPUTransferBuffer(gpu.device, a->download);
    return same ? true : SDL_SetError("direct and indirect images differ");
}

static bool verify_pixel(Gpu gpu, const Shot *shot, unsigned x, unsigned y, const Uint8 rgb[3]) {
    if (!poll(gpu, shot)) return false;
    const Uint8 *pixels = SDL_MapGPUTransferBuffer(gpu.device, shot->download, false);
    if (!pixels) return false;
    const Uint8 *pixel = pixels + (y * Side + x) * 4;
    const bool same = SDL_memcmp(pixel, rgb, 3) == 0;
    SDL_UnmapGPUTransferBuffer(gpu.device, shot->download);
    return same ? true : SDL_SetError("expected color not found at %u,%u", x, y);
}

static Uint32 bytes(Mesh mesh) {
    return mesh.vertex_count * VertexBytes + mesh.index_count * IndexBytes;
}

static bool reserve_test(Gpu gpu, const Mesh assets[4], const Page *original, Page *reserved, Shot *shots) {
    const Mesh replacement = assets[3];
    reserved->vertex_bytes = replacement.vertex_count * VertexBytes;
    reserved->index_bytes = replacement.index_count * IndexBytes;
    Scene scene;
    if (!pack(gpu, assets, Meshes, reserved, scene.ranges) || !capture(gpu, scene, Indirect, 128, &shots[6]))
        return false;
    Uint8 data[120];
    if (bytes(replacement) != sizeof data) return SDL_SetError("wrong spare fixture size");
    const Uint32 vertex_bytes = replacement.vertex_count * VertexBytes;
    SDL_memcpy(data, replacement.vertices, vertex_bytes);
    SDL_memcpy(data + vertex_bytes, replacement.indices, sizeof data - vertex_bytes);
    const SDL_GPUBufferRegion tail[] = {
        {.buffer = reserved->vertices, .offset = original->vertex_bytes, .size = vertex_bytes},
        {.buffer = reserved->indices, .offset = original->index_bytes, .size = sizeof data - vertex_bytes},
    };
    if (!upload(gpu, data, tail, SDL_arraysize(tail))) return false;
    scene.ranges[1].command = (Command){.num_indices = replacement.index_count, .num_instances = 1,
        .first_index = original->index_bytes / IndexBytes, .vertex_offset = (Sint32)(original->vertex_bytes / VertexBytes)};
    if (!capture(gpu, scene, Indirect, 1, &shots[7]) ||
        !equal_images(gpu, &shots[6], &shots[0]) || !equal_images(gpu, &shots[7], &shots[3])) return false;
    printf("reserved: unchanged bytes recopied 0, peak geometry %u, preallocated spare %u, groups %u\n",
           reserved->vertex_bytes + reserved->index_bytes, bytes(replacement), group(scene).count);
    return true;
}

static bool verify(Gpu gpu, const Mesh assets[4], Page pages[4], Shot shots[Captures]) {
    Scene original, paged, packed;
    if (!pack(gpu, assets, Meshes, &pages[0], original.ranges)) return false;
    const Range old = original.ranges[1];
    MeshSlot middle = {.live = old, .generation = 1};
    if (!capture(gpu, original, Direct, 1, &shots[0]) ||
        !capture(gpu, original, Indirect, 512, &shots[1])) return false;
    const bool old_pending = !SDL_QueryGPUFence(gpu.device, shots[1].fence);

    paged = original;
    if (!pack(gpu, assets + 3, 1, &pages[1], &middle.live)) return false;
    ++middle.generation;
    Range stale;
    if (resolve(&middle, 1, &stale) || !resolve(&middle, 2, &paged.ranges[1]))
        return SDL_SetError("mesh generation check failed");
    const Mesh rebuilt[] = {assets[0], assets[3], assets[2]};
    if (!pack(gpu, rebuilt, Meshes, &pages[2], packed.ranges) ||
        !capture(gpu, paged, Indirect, 1, &shots[2]) ||
        !capture(gpu, packed, Direct, 1, &shots[3]) ||
        !capture(gpu, packed, Indirect, 1, &shots[4])) return false;
    const bool pending_at_publish = !SDL_QueryGPUFence(gpu.device, shots[1].fence);
    printf("old draw %s at replacement start, %s after new draws were queued\n",
           old_pending ? "pending" : "complete", pending_at_publish ? "pending" : "complete");

    // Only the old submission used B's former range. Poison it once that use ends.
    if (!poll(gpu, &shots[1])) return false;
    const Uint8 unused[44] = {0};
    const SDL_GPUBufferRegion released[] = {
        {.buffer = old.page->vertices, .offset = (Uint32)old.command.vertex_offset * VertexBytes, .size = 32},
        {.buffer = old.page->indices, .offset = old.command.first_index * IndexBytes, .size = 12},
    };
    if (bytes(assets[1]) != sizeof unused || !upload(gpu, unused, released, SDL_arraysize(released)) ||
        !capture(gpu, paged, Indirect, 1, &shots[5])) return false;

    if (!equal_images(gpu, &shots[0], &shots[1]) || !equal_images(gpu, &shots[2], &shots[3]) ||
        !equal_images(gpu, &shots[4], &shots[3]) || !equal_images(gpu, &shots[5], &shots[3])) return false;
    if (!verify_pixel(gpu, &shots[0], Side * 46 / 128, Side / 2, (const Uint8[3]){10,13,18}) ||
        !verify_pixel(gpu, &shots[2], Side * 46 / 128, Side / 2, (const Uint8[3]){240,143,54})) return false;

    const Uint32 old_bytes = pages[0].vertex_bytes + pages[0].index_bytes;
    printf("packed: unchanged bytes recopied %u, peak geometry %u, retired %u, groups %u\n",
           bytes(assets[0]) + bytes(assets[2]), old_bytes + pages[2].vertex_bytes + pages[2].index_bytes,
           old_bytes, group(packed).count);
    printf("paged: unchanged bytes recopied 0, peak geometry %u, retired range %u, groups %u\n",
           old_bytes + pages[1].vertex_bytes + pages[1].index_bytes, bytes(assets[1]), group(paged).count);
    if (!reserve_test(gpu, assets, &pages[0], &pages[3], shots)) return false;
    puts("old and new images match direct references, including after reuse; stale handle rejected");
    return true;
}

int main(int argc, char **argv) {
    if (argc != 4 || (SDL_strcmp(argv[1], "vulkan") && SDL_strcmp(argv[1], "metal"))) return 2;
    const bool metal = !SDL_strcmp(argv[1], "metal");
    if (!metal) SDL_SetHint(SDL_HINT_VIDEO_DRIVER, "offscreen");
    if (!SDL_Init(SDL_INIT_VIDEO)) { fprintf(stderr, "SDL: %s\n", SDL_GetError()); return 1; }
    Gpu gpu = {.device = SDL_CreateGPUDevice(metal ? SDL_GPU_SHADERFORMAT_MSL : SDL_GPU_SHADERFORMAT_SPIRV,
                                              true, argv[1])};
    Page pages[4] = {0};
    Shot shots[Captures] = {0};
    SDL_Process *controller = NULL;
    bool ok = false;
    if (gpu.device && init(&gpu, argv[2], metal)) {
        const char *args[] = {argv[3], NULL};
        controller = SDL_CreateProcess(args, true);
        Uint8 packet[264];
        Mesh assets[4];
        if (controller && controller_read(controller, packet, sizeof packet) && decode(packet, assets)) {
            unsigned i = 0;
            for (; i < Captures; ++i) {
                shots[i].download = SDL_CreateGPUTransferBuffer(gpu.device, &(SDL_GPUTransferBufferCreateInfo){
                    .usage = SDL_GPU_TRANSFERBUFFERUSAGE_DOWNLOAD, .size = Pixels,
                });
                if (!shots[i].download) break;
            }
            if (i == Captures) ok = verify(gpu, assets, pages, shots);
        }
    }
    if (!ok) fprintf(stderr, "mesh: %s\n", SDL_GetError());
    if (controller) {
        if (SDL_WaitProcess(controller, false, NULL)) SDL_DestroyProcess(controller);
        else controller_stop(controller);
    }
    if (gpu.device) {
        SDL_WaitForGPUIdle(gpu.device);
        for (unsigned i = 0; i < Captures; ++i) {
            if (shots[i].fence) SDL_ReleaseGPUFence(gpu.device, shots[i].fence);
            if (shots[i].download) SDL_ReleaseGPUTransferBuffer(gpu.device, shots[i].download);
        }
        for (unsigned i = 0; i < SDL_arraysize(pages); ++i) {
            if (pages[i].indices) SDL_ReleaseGPUBuffer(gpu.device, pages[i].indices);
            if (pages[i].vertices) SDL_ReleaseGPUBuffer(gpu.device, pages[i].vertices);
        }
        if (gpu.target) SDL_ReleaseGPUTexture(gpu.device, gpu.target);
        if (gpu.pipeline) SDL_ReleaseGPUGraphicsPipeline(gpu.device, gpu.pipeline);
        SDL_DestroyGPUDevice(gpu.device);
    }
    SDL_Quit();
    return ok ? 0 : 1;
}
