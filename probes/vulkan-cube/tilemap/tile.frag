#version 450

layout(location = 0) in vec2 uv;
layout(location = 1) flat in uint page;
layout(location = 0) out vec4 pixel;

#ifdef MIXED
layout(set = 2, binding = 0) uniform sampler2D water;
layout(set = 2, binding = 1) uniform sampler2D sand;
layout(set = 2, binding = 2) uniform sampler2D grass;
layout(set = 2, binding = 3) uniform sampler2D path;
#else
layout(set = 2, binding = 0) uniform sampler2DArray pages;
#endif

void main() {
    // Sample logical texel centers: mixed-size pages are integer replications
    // of the source art and must show exactly the same picture as the array.
    vec2 sample_uv = (floor(clamp(uv, 0.0, 0.99999) * 8.0) + 0.5) / 8.0;
#ifdef MIXED
    switch (page) {
    case 0: pixel = textureLod(water, sample_uv, 0.0); break;
    case 1: pixel = textureLod(sand, sample_uv, 0.0); break;
    case 2: pixel = textureLod(grass, sample_uv, 0.0); break;
    default: pixel = textureLod(path, sample_uv, 0.0); break;
    }
#else
    pixel = textureLod(pages, vec3(sample_uv, float(page)), 0.0);
#endif
}
