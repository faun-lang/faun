#version 450
#extension GL_GOOGLE_include_directive : require
#include "camera.glsl"

layout(location = 0) in vec3 position;
layout(location = 1) in vec2 uv;
layout(location = 0) out vec2 texcoord;
#ifdef INSTANCED
layout(location = 2) in vec4 row_x;
layout(location = 3) in vec4 row_y;
layout(location = 4) in vec4 row_z;
layout(location = 5) in vec4 tint;
layout(location = 1) flat out vec4 instance_tint;
#endif
#ifdef INDIRECT
layout(location = 2) in uint material;
layout(location = 1) flat out uint material_id;
#endif

layout(set = 1, binding = 0, std140) uniform View {
    vec4 center_scale;
    vec4 angles_aspect;
} view;

void main() {
#ifdef INSTANCED
    vec4 local = vec4(position, 1.0);
    vec3 world = vec3(dot(row_x, local), dot(row_y, local), dot(row_z, local));
    instance_tint = tint;
#else
    vec3 world = position;
#endif
    gl_Position = project(world, view.center_scale, view.angles_aspect);
    texcoord = uv;
#ifdef INDIRECT
    material_id = material;
#endif
}
