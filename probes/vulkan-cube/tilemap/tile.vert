#version 450

layout(set = 0, binding = 0, std430) readonly buffer Tiles { uint words[]; } tiles;
layout(set = 1, binding = 0, std140) uniform View { uvec4 camera; } view;
layout(location = 0) out vec2 uv;
layout(location = 1) flat out uint page;

const vec2 corners[6] = vec2[6](
    vec2(0,0), vec2(1,0), vec2(1,1),
    vec2(0,0), vec2(1,1), vec2(0,1)
);

void main() {
    uvec2 cell = uvec2(uint(gl_InstanceIndex) % 25u, uint(gl_InstanceIndex) / 25u);
    uvec2 world = cell + view.camera.xy / 25u;
    uv = corners[gl_VertexIndex];
    vec2 pixel = (vec2(cell) + uv) * 25.0 - vec2(view.camera.xy % 25u);
    gl_Position = vec4(pixel.x / 300.0 - 1.0, 1.0 - pixel.y / 200.0, 0.0, 1.0);
    if (world.x >= 64u || world.y >= 48u) {
        page = 0;
    } else {
        uint index = view.camera.z * 3072u + world.y * 64u + world.x;
        page = (tiles.words[index / 4u] >> ((index % 4u) * 8u)) & 255u;
    }
}
