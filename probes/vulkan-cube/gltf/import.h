#ifndef NOGFX_GLTF_IMPORT_H
#define NOGFX_GLTF_IMPORT_H

#include <SDL3/SDL.h>
#include <math.h>
#include <stdio.h>
#include <string.h>

enum {
    MaxImages = 17, MaxMaterials = 32, MaxDraws = 64, VertexSize = 20, PackedSize = 24,
    MaterialSlots = 16, MaterialPages = (MaxMaterials + MaterialSlots - 1) / MaterialSlots,
};

typedef struct {
    Uint32 image, wrap_s, wrap_t, mag, min, sided;
    float factor[4];
    SDL_GPUSampler *sampler;
} Material;

typedef struct {
    Uint32 material, count;
    SDL_GPUBuffer *vertices, *indices;
} Batch;

typedef struct {
    float lo[4], hi[4];
    Uint32 draw[4];
} CullJob;

typedef struct {
    const Uint8 *positions, *indices;
    Uint32 vertices;
    CullJob job;
} MeshData;

typedef struct {
    SDL_GPUTexture *images[MaxImages];
    Material materials[MaxMaterials];
    Batch batches[MaxDraws];
    SDL_GPUGraphicsPipeline *pipelines[2];
    SDL_GPUTexture *target, *depth;
    SDL_GPUBuffer *vertex_pool, *index_pool, *jobs, *commands, *factors[MaterialPages];
    SDL_GPUComputePipeline *cull;
    Uint32 groups[MaterialPages][2];
    Uint32 image_count, material_count, draw_count;
    float lo[3], hi[3];
} Scene;

typedef struct { const Uint8 *bytes; size_t size; } Packet;

static const Uint8 *take(Packet *p, size_t size) {
    if (size > p->size) return NULL;
    const Uint8 *data = p->bytes;
    p->bytes += size;
    p->size -= size;
    return data;
}

static Uint32 word(const Uint8 *p) {
    return (Uint32)p[0] | (Uint32)p[1] << 8 | (Uint32)p[2] << 16 | (Uint32)p[3] << 24;
}

static float value(const Uint8 *p) {
    const Uint32 bits = word(p);
    float v;
    _Static_assert(sizeof v == sizeof bits, "the scene packet requires binary32");
    memcpy(&v, &bits, sizeof v);
    return v;
}

static SDL_GPUTransferBuffer *stage(SDL_GPUDevice *device, const Uint8 *data, Uint32 size) {
    SDL_GPUTransferBuffer *transfer = SDL_CreateGPUTransferBuffer(device, &(SDL_GPUTransferBufferCreateInfo){
        .usage = SDL_GPU_TRANSFERBUFFERUSAGE_UPLOAD, .size = size,
    });
    if (!transfer) return NULL;
    void *bytes = SDL_MapGPUTransferBuffer(device, transfer, false);
    if (!bytes) {
        SDL_ReleaseGPUTransferBuffer(device, transfer);
        return NULL;
    }
    memcpy(bytes, data, size);
    SDL_UnmapGPUTransferBuffer(device, transfer);
    return transfer;
}

static SDL_GPUTexture *image(SDL_GPUDevice *device, const Uint8 *data, Uint32 w, Uint32 h) {
    Uint32 levels = 1;
    for (Uint32 side = SDL_max(w, h); side > 1; side /= 2) ++levels;
    SDL_GPUTexture *tex = SDL_CreateGPUTexture(device, &(SDL_GPUTextureCreateInfo){
        .type = SDL_GPU_TEXTURETYPE_2D, .format = SDL_GPU_TEXTUREFORMAT_R8G8B8A8_UNORM_SRGB,
        .usage = SDL_GPU_TEXTUREUSAGE_SAMPLER | SDL_GPU_TEXTUREUSAGE_COLOR_TARGET,
        .width = w, .height = h, .num_levels = levels, .layer_count_or_depth = 1,
    });
    if (!tex) return NULL;
    SDL_GPUTransferBuffer *transfer = stage(device, data, w * h * 4);
    if (!transfer) { SDL_ReleaseGPUTexture(device, tex); return NULL; }
    SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(device);
    bool ok = false;
    if (commands) {
        SDL_GPUCopyPass *pass = SDL_BeginGPUCopyPass(commands);
        SDL_UploadToGPUTexture(pass, &(SDL_GPUTextureTransferInfo){.transfer_buffer = transfer},
            &(SDL_GPUTextureRegion){.texture = tex, .w = w, .h = h, .d = 1}, false);
        SDL_EndGPUCopyPass(pass);
        if (levels > 1) SDL_GenerateMipmapsForGPUTexture(commands, tex);
        ok = SDL_SubmitGPUCommandBuffer(commands);
    }
    SDL_ReleaseGPUTransferBuffer(device, transfer);
    if (ok) return tex;
    SDL_ReleaseGPUTexture(device, tex);
    return NULL;
}

static SDL_GPUBuffer *buffer(SDL_GPUDevice *device, const Uint8 *data, Uint32 size,
                             SDL_GPUBufferUsageFlags usage) {
    SDL_GPUBuffer *buf = SDL_CreateGPUBuffer(device, &(SDL_GPUBufferCreateInfo){.usage = usage, .size = size});
    if (!buf) return NULL;
    SDL_GPUTransferBuffer *transfer = stage(device, data, size);
    if (!transfer) { SDL_ReleaseGPUBuffer(device, buf); return NULL; }
    SDL_GPUCommandBuffer *commands = SDL_AcquireGPUCommandBuffer(device);
    bool ok = false;
    if (commands) {
        SDL_GPUCopyPass *pass = SDL_BeginGPUCopyPass(commands);
        SDL_UploadToGPUBuffer(pass, &(SDL_GPUTransferBufferLocation){.transfer_buffer = transfer},
            &(SDL_GPUBufferRegion){.buffer = buf, .size = size}, false);
        SDL_EndGPUCopyPass(pass);
        ok = SDL_SubmitGPUCommandBuffer(commands);
    }
    SDL_ReleaseGPUTransferBuffer(device, transfer);
    if (ok) return buf;
    SDL_ReleaseGPUBuffer(device, buf);
    return NULL;
}

static SDL_GPUSampler *sampler(SDL_GPUDevice *device, const Material *m) {
    const SDL_GPUSamplerAddressMode wraps[] = {SDL_GPU_SAMPLERADDRESSMODE_REPEAT,
        SDL_GPU_SAMPLERADDRESSMODE_CLAMP_TO_EDGE, SDL_GPU_SAMPLERADDRESSMODE_MIRRORED_REPEAT};
    const bool min_linear = m->min == 9729 || m->min == 9985 || m->min == 9987;
    return SDL_CreateGPUSampler(device, &(SDL_GPUSamplerCreateInfo){
        .min_filter = min_linear ? SDL_GPU_FILTER_LINEAR : SDL_GPU_FILTER_NEAREST,
        .mag_filter = m->mag == 9729 ? SDL_GPU_FILTER_LINEAR : SDL_GPU_FILTER_NEAREST,
        .mipmap_mode = m->min >= 9986 ? SDL_GPU_SAMPLERMIPMAPMODE_LINEAR : SDL_GPU_SAMPLERMIPMAPMODE_NEAREST,
        .address_mode_u = wraps[m->wrap_s], .address_mode_v = wraps[m->wrap_t],
        .address_mode_w = SDL_GPU_SAMPLERADDRESSMODE_CLAMP_TO_EDGE,
        .max_lod = m->min >= 9984 ? 16.0f : 0.0f,
    });
}

static bool load_images(Scene *scene, SDL_GPUDevice *device, Packet *packet) {
    const Uint8 white[] = {255,255,255,255};
    scene->images[0] = image(device, white, 1, 1);
    if (!scene->images[0]) return false;
    for (Uint32 i = 1; i <= scene->image_count; ++i) {
        const Uint8 *header = take(packet, 8);
        if (!header) return SDL_SetError("missing image header");
        const Uint32 w = word(header), h = word(header + 4);
        if (!w || !h || w > 1024 || h > 1024) return SDL_SetError("invalid image dimensions");
        const Uint8 *data = take(packet, w * h * 4);
        if (!data) return SDL_SetError("truncated image");
        scene->images[i] = image(device, data, w, h);
        if (!scene->images[i]) return false;
    }
    return true;
}

static bool load_materials(Scene *scene, SDL_GPUDevice *device, Packet *packet) {
    for (Uint32 i = 0; i < scene->material_count; ++i) {
        const Uint8 *p = take(packet, 40);
        if (!p) return SDL_SetError("truncated material");
        Material *m = &scene->materials[i];
        *m = (Material){
            .image = word(p), .wrap_s = word(p + 4), .wrap_t = word(p + 8),
            .mag = word(p + 12), .min = word(p + 16), .sided = word(p + 20),
            .factor = {value(p + 24), value(p + 28), value(p + 32), value(p + 36)},
        };
        if (m->image > scene->image_count || m->wrap_s > 2 || m->wrap_t > 2 || m->sided > 1)
            return SDL_SetError("invalid material binding");
        for (int j = 0; j < 4; ++j)
            if (!isfinite(m->factor[j])) return SDL_SetError("invalid base color");
        m->sampler = sampler(device, m);
        if (!m->sampler) return false;
    }
    return true;
}

static void little_word(Uint8 *bytes, Uint32 n) {
    for (unsigned i = 0; i < 4; ++i) bytes[i] = (Uint8)(n >> (i * 8));
}

static bool pack_batches(Scene *scene, SDL_GPUDevice *device, MeshData meshes[MaxDraws]) {
    size_t vertices = 0, indices = 0;
    for (Uint32 i = 0; i < scene->draw_count; ++i) {
        vertices += meshes[i].vertices;
        indices += scene->batches[i].count;
    }
    if (vertices > 1000000 || indices > 2000000) return SDL_SetError("packed mesh budget exceeded");
    Uint8 *vertex_bytes = SDL_malloc(vertices * PackedSize);
    Uint8 *index_bytes = SDL_malloc(indices * 2);
    if (!vertex_bytes || !index_bytes) {
        SDL_free(vertex_bytes);
        SDL_free(index_bytes);
        return SDL_SetError("could not allocate packed mesh storage");
    }

    CullJob jobs[MaxDraws];
    Uint32 vertex_at = 0, index_at = 0, next = 0;
    for (Uint32 page = 0; page < MaterialPages; ++page) {
        for (Uint32 sided = 0; sided < 2; ++sided) {
            for (Uint32 i = 0; i < scene->draw_count; ++i) {
                const Batch *b = &scene->batches[i];
                if (scene->materials[b->material].sided != sided || b->material / MaterialSlots != page)
                    continue;
                const MeshData *m = &meshes[i];
                for (Uint32 v = 0; v < m->vertices; ++v) {
                    Uint8 *out = vertex_bytes + (vertex_at + v) * PackedSize;
                    memcpy(out, m->positions + v * VertexSize, VertexSize);
                    little_word(out + VertexSize, b->material % MaterialSlots);
                }
                memcpy(index_bytes + index_at * 2, m->indices, b->count * 2);
                CullJob *job = &jobs[next++];
                *job = m->job;
                job->draw[0] = b->count;
                job->draw[1] = index_at;
                job->draw[2] = vertex_at;
                vertex_at += m->vertices;
                index_at += b->count;
                ++scene->groups[page][sided];
            }
        }
    }

    _Static_assert(sizeof(CullJob) == 48, "compute input layout");
    _Static_assert(sizeof(SDL_GPUIndexedIndirectDrawCommand) == 20, "compute output layout");
    scene->vertex_pool = buffer(device, vertex_bytes, vertex_at * PackedSize, SDL_GPU_BUFFERUSAGE_VERTEX);
    scene->index_pool = buffer(device, index_bytes, index_at * 2, SDL_GPU_BUFFERUSAGE_INDEX);
    SDL_free(vertex_bytes);
    SDL_free(index_bytes);
    if (!scene->vertex_pool || !scene->index_pool) return false;
    scene->jobs = buffer(device, (const Uint8 *)jobs, next * sizeof(CullJob),
                         SDL_GPU_BUFFERUSAGE_COMPUTE_STORAGE_READ);
    scene->commands = SDL_CreateGPUBuffer(device, &(SDL_GPUBufferCreateInfo){
        .usage = SDL_GPU_BUFFERUSAGE_COMPUTE_STORAGE_WRITE | SDL_GPU_BUFFERUSAGE_INDIRECT,
        .size = next * sizeof(SDL_GPUIndexedIndirectDrawCommand),
    });
    if (!scene->jobs || !scene->commands) return false;
    for (Uint32 page = 0; page < MaterialPages; ++page) {
        if (!scene->groups[page][0] && !scene->groups[page][1]) continue;
        float factors[MaterialSlots][4];
        for (unsigned i = 0; i < MaterialSlots; ++i) {
            const Uint32 id = SDL_min(page * MaterialSlots + i, scene->material_count - 1);
            memcpy(factors[i], scene->materials[id].factor, sizeof factors[i]);
        }
        scene->factors[page] = buffer(device, (const Uint8 *)factors, sizeof factors,
                                      SDL_GPU_BUFFERUSAGE_GRAPHICS_STORAGE_READ);
        if (!scene->factors[page]) return false;
    }
    return true;
}

static bool load_batches(Scene *scene, SDL_GPUDevice *device, Packet *packet, bool indirect) {
    for (int axis = 0; axis < 3; ++axis) {
        scene->lo[axis] = INFINITY;
        scene->hi[axis] = -INFINITY;
    }
    MeshData meshes[MaxDraws] = {0};
    for (Uint32 i = 0; i < scene->draw_count; ++i) {
        const Uint8 *p = take(packet, 12);
        if (!p) return SDL_SetError("missing batch");
        Batch *b = &scene->batches[i];
        b->material = word(p);
        const Uint32 vertices = word(p + 4);
        b->count = word(p + 8);
        if (b->material >= scene->material_count || !vertices || vertices > 65535 ||
            !b->count || b->count > 65535 || b->count % 3) return SDL_SetError("invalid indexed batch");
        const Uint8 *positions = take(packet, vertices * VertexSize);
        const Uint8 *indices = take(packet, b->count * 2);
        if (!positions || !indices) return SDL_SetError("truncated mesh");
        MeshData *m = &meshes[i];
        m->positions = positions;
        m->indices = indices;
        m->vertices = vertices;
        for (unsigned axis = 0; axis < 3; ++axis) {
            m->job.lo[axis] = INFINITY;
            m->job.hi[axis] = -INFINITY;
        }
        for (Uint32 v = 0; v < vertices; ++v)
            for (unsigned axis = 0; axis < 5; ++axis) {
                const float x = value(positions + v * VertexSize + axis * 4);
                if (!isfinite(x)) return SDL_SetError("invalid vertex");
                if (axis < 3) {
                    m->job.lo[axis] = SDL_min(m->job.lo[axis], x);
                    m->job.hi[axis] = SDL_max(m->job.hi[axis], x);
                    scene->lo[axis] = SDL_min(scene->lo[axis], x);
                    scene->hi[axis] = SDL_max(scene->hi[axis], x);
                }
            }
        for (Uint32 j = 0; j < b->count; ++j)
            if (indices[j * 2] + 256u * indices[j * 2 + 1] >= vertices)
                return SDL_SetError("index out of bounds");
        if (!indirect) {
            b->vertices = buffer(device, positions, vertices * VertexSize, SDL_GPU_BUFFERUSAGE_VERTEX);
            b->indices = buffer(device, indices, b->count * 2, SDL_GPU_BUFFERUSAGE_INDEX);
            if (!b->vertices || !b->indices) return false;
        }
    }
    return !indirect || pack_batches(scene, device, meshes);
}

static bool load_scene(Scene *scene, SDL_GPUDevice *device, const char *path, bool indirect) {
    size_t size;
    void *data = SDL_LoadFile(path, &size);
    if (!data) return false;
    Packet packet = {data, size};
    const Uint8 *header = take(&packet, 16);
    bool ok = false;
    if (!header || memcmp(header, "NGS1", 4)) SDL_SetError("invalid scene packet");
    else {
        scene->image_count = word(header + 4);
        scene->material_count = word(header + 8);
        scene->draw_count = word(header + 12);
        if (scene->image_count >= MaxImages || scene->material_count > MaxMaterials ||
            scene->draw_count > MaxDraws || !scene->draw_count) SDL_SetError("scene budget exceeded");
        else if (load_images(scene, device, &packet) && load_materials(scene, device, &packet) &&
                 load_batches(scene, device, &packet, indirect)) {
            ok = packet.size == 0;
            if (!ok) SDL_SetError("trailing scene packet bytes");
        }
    }
    SDL_free(data);
    if (ok) printf("%u indexed batches, %u material records, %u imported images\n",
                   scene->draw_count, scene->material_count, scene->image_count);
    return ok;
}

static void release_scene(Scene *scene, SDL_GPUDevice *device) {
    for (unsigned i = 0; i < MaxImages; ++i) SDL_ReleaseGPUTexture(device, scene->images[i]);
    for (unsigned i = 0; i < MaxMaterials; ++i) SDL_ReleaseGPUSampler(device, scene->materials[i].sampler);
    for (unsigned i = 0; i < MaxDraws; ++i) {
        SDL_ReleaseGPUBuffer(device, scene->batches[i].vertices);
        SDL_ReleaseGPUBuffer(device, scene->batches[i].indices);
    }
    for (unsigned i = 0; i < 2; ++i) SDL_ReleaseGPUGraphicsPipeline(device, scene->pipelines[i]);
    SDL_ReleaseGPUTexture(device, scene->target);
    SDL_ReleaseGPUTexture(device, scene->depth);
    SDL_ReleaseGPUBuffer(device, scene->vertex_pool);
    SDL_ReleaseGPUBuffer(device, scene->index_pool);
    SDL_ReleaseGPUBuffer(device, scene->jobs);
    SDL_ReleaseGPUBuffer(device, scene->commands);
    for (unsigned page = 0; page < MaterialPages; ++page) SDL_ReleaseGPUBuffer(device, scene->factors[page]);
    if (scene->cull) SDL_ReleaseGPUComputePipeline(device, scene->cull);
}

#endif
