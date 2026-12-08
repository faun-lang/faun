#version 450

layout(set = 0, binding = 0, std430) readonly buffer Tree { uvec4 nodes[]; } tree;
layout(set = 1, binding = 0) uniform View { uint selected; } view;
layout(location = 0) flat out vec3 tint;

const vec2 corners[6] = vec2[6](vec2(0,0), vec2(1,0), vec2(1,1),
                                vec2(0,0), vec2(1,1), vec2(0,1));

void main() {
    uint id = gl_InstanceIndex;
    uvec4 box = tree.nodes[64 + id];
    vec2 p = mix(vec2(box.xy), vec2(box.zw), corners[gl_VertexIndex]) / 128.0;
    gl_Position = vec4(p.x * 2.0 - 1.0, 1.0 - p.y * 2.0, 0.0, 1.0);
    tint = id == view.selected ? vec3(1,.88,.27) :
        (id % 2 == 0 ? vec3(.21,.32,.57) : vec3(.28,.68,.77));
}
