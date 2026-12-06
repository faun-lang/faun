#version 450
#extension GL_GOOGLE_include_directive : require
#include "camera.glsl"
layout(location = 0) in vec3 position;
layout(location = 0) out vec3 vertex_color;
layout(set = 1, binding = 0, std140) uniform View {
    vec4 center_scale;
    vec4 angles_aspect;
} view;
void main() {
    gl_Position = project(position, view.center_scale, view.angles_aspect);
    vertex_color = position.z > 0.0
        ? vec3(0.05, 0.90, 0.25)
        : vec3(0.94, 0.36, 0.12);
}
