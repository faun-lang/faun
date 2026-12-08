#version 450

layout(location = 0) in vec2 uv;
layout(location = 1) flat in vec3 color;
layout(location = 0) out vec4 pixel;

void main() {
    ivec2 cell = ivec2(floor(uv * 8.0));
    float checker = (cell.x + cell.y) % 2 == 0 ? 1.0 : 0.62;
    float border = min(min(uv.x, 1.0 - uv.x), min(uv.y, 1.0 - uv.y));
    pixel = vec4(color * checker * smoothstep(0.0, 0.025, border), 1.0);
}
