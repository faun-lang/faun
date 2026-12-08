#version 450

layout(set = 0, binding = 0, std430) readonly buffer Heights { uint tiles[]; } heights;
layout(set = 1, binding = 0) uniform View {
    float pane;
    float offset;
    uint chunk;
} view;
layout(location = 0) flat out vec3 tint;

const vec2 corners[6] = vec2[6](vec2(0,0), vec2(1,0), vec2(1,1),
                                vec2(0,0), vec2(1,1), vec2(0,1));

void main() {
    uint tile = gl_InstanceIndex;
    vec2 cell = vec2(tile % 32, tile / 32);
    vec2 uv = (cell + corners[gl_VertexIndex]) / 32.0;
    gl_Position = vec4(2.0 * (view.pane + uv.x - view.offset) - 1.0,
                       1.0 - uv.y * 2.0, 0.0, 1.0);
    uint height = heights.tiles[tile];
    float shade = 0.42 + float(height) / 510.0;
    vec3 biome[3] = vec3[3](vec3(0.16, 0.78, 0.35),
                            vec3(0.95, 0.62, 0.18), vec3(0.2, 0.56, 0.95));
    tint = shade * biome[view.chunk % 3];
    if (height % 44 < 4) tint *= 0.70;
}
