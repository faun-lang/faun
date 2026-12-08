#version 450
layout(location = 0) in vec3 position;
layout(location = 1) in vec2 uv;
layout(location = 0) out vec2 texcoord;

layout(set = 1, binding = 0, std140) uniform View {
    vec4 center_scale;
    vec4 angles_aspect;
} view;

void main() {
    vec3 p = (position - view.center_scale.xyz) * view.center_scale.w;
    float yaw = view.angles_aspect.x;
    float pitch = view.angles_aspect.y;
    p.xz = mat2(cos(yaw), -sin(yaw), sin(yaw), cos(yaw)) * p.xz;
    p.yz = mat2(cos(pitch), -sin(pitch), sin(pitch), cos(pitch)) * p.yz;
    gl_Position = vec4(p.x / view.angles_aspect.z, p.y, 0.5 - p.z * 0.35, 1.0);
    texcoord = uv;
}
