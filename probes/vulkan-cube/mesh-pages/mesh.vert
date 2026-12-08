#version 450

layout(location = 0) in uvec2 point;
layout(location = 0) flat out vec3 tint;

void main() {
    gl_Position = vec4(float(point.x) / 64.0 - 1.0, 1.0 - float(point.y) / 64.0, 0, 1);
    tint = point.x < 40 ? vec3(.25,.65,.9) :
        (point.x > 90 ? vec3(.35,.8,.45) : vec3(.94,.56,.21));
}
