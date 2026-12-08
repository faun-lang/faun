#version 450

layout(set = 0, binding = 0, std430) readonly buffer Visible { uint ids[]; } visible;
layout(location = 0) out vec2 uv;
layout(location = 1) flat out vec3 color;

const vec2 triangle[3] = vec2[3](vec2(-1,-1), vec2(1,-1), vec2(0,1));

void main() {
    uint id = visible.ids[gl_InstanceIndex];
    vec2 cell = vec2(id % 8u, id / 8u);
    vec2 corner = triangle[gl_VertexIndex];
    gl_Position = vec4((cell - 3.5) * 0.20 + corner * vec2(0.075, 0.095), 0.6, 1.0);
    uv = corner * 0.5 + 0.5;
    color = mix(vec3(.21,.79,.94), vec3(.97,.52,.21), float(id & 1u));
}
