#version 450
#extension GL_GOOGLE_include_directive : require
#include "camera.glsl"

layout(location = 0) in vec3 position;
layout(location = 1) in vec2 uv;
layout(location = 0) out vec2 texcoord;
#ifdef INDIRECT
layout(location = 2) in uint material;
layout(location = 1) flat out uint material_id;
#endif

layout(set = 1, binding = 0, std140) uniform View {
    vec4 center_scale;
    vec4 angles_aspect;
} view;

void main() {
    gl_Position = project(position, view.center_scale, view.angles_aspect);
    texcoord = uv;
#ifdef INDIRECT
    material_id = material;
#endif
}
